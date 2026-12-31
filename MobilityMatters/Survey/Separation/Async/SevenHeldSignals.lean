module

public import MobilityMatters.Survey.Separation.Async.SevenLateSignals

@[expose] public section

/-!
# Seventh revision for `separation/async`: is a right signal held until the follower is on its row?  Even `n ≥ 8`

Hub task 7236, which continues 7230 (`Async/SevenLateSignals.lean`, item 3 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateRight`, `LateServiceFirst` and `SevenSeen.InsideEnds` stay OPEN, and `LateRight → LateServiceFirst` is not proved.**
Proved is, if all signals are right since one epoch (which `LateRight` would give), that the leader holds a signal until the called
follower is on its row, except in one situation (`LastOnWay`): the closest follower of the same half is still on its way down from
a last signal.  For the closest follower itself one right signal is enough, and there is no exception.

| source | Lean | status |
|---|---|---|
| ours: from `C` epochs on, every signal given while a leader is off its base column is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, services come first | `SevenLateSignals.LateServiceFirst` | **OPEN**, STATED ONLY there; not reached here |
| ours: from `C` epochs on, every such signal is right and held | `SevenHeldSignals.LateHeld` | **OPEN**, STATED ONLY |
| ours: from `C` epochs on, no signal is given in the situation `LastOnWay` | `SevenHeldSignals.LateClear` | **OPEN**, STATED ONLY |
| pp. 187-188: a right signal for the closest follower of a half is held until this follower is on its row | `SevenHeldSignals.Field.closest_held` | PROVED (CONDITIONAL: `Field`, `Gives`, no follower of the half is closer) |
| ours: what must happen when a right signal is let go | `SevenHeldSignals.Field.lets_go` | PROVED (CONDITIONAL: `Field`, `Gives`) |
| ours: a right signal is held, or `LastOnWay` | `SevenHeldSignals.Field.held_or_last` | PROVED (CONDITIONAL: `Field`, `Gives`, and all signals are right since one epoch before) |
| ours: the same for all signals from `C` epochs on | `SevenHeldSignals.held_of_late` | PROVED (CONDITIONAL: `LateRight`, which is open) |
| ours: `LateHeld` | `SevenHeldSignals.lateHeld_of` | PROVED (CONDITIONAL: `LateRight` and `LateClear`, both open) |
| pp. 187-188: while a leader is at a signal point only the called follower obeys it | `SevenHeldSignals.only_called` | PROVED, one *Look*, in numbers |
| ours: a follower rises by at most `1/2` in one *Look* | `SevenHeldSignals.rise_half` | PROVED (CONDITIONAL: no waiting view and no homecoming) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `Field`: even `n ≥ 8`, two colours, the two leaders named, both within `1/3` of their base columns and not outside, no waiting
  state and no homecoming, and every *Look* of a leader sees a service or a final phase.  `field_of` proves it from the hypotheses
  `Seen` and `Inside` of `InsideEnds`.  **Services, final phases and last signals may come in any order**, and old targets are allowed.
* `Gives`: the follower obeys at the time `t` a signal that is right in the sense of `SevenLateSignals.RightSignal`, read under `Ξ`.
* `HeldUntil`: at every time from `t` to `T` the leader is at the signal point, or one of its *Looks* since `t` found the called
  follower exactly on its row under `Ξ`.

## Why

1. **Nobody else obeys** (`only_called`).  The leader is at distance `1/3` from `(b, Ξ)`, so every signal read there is read under
   `Ξ`, and the signal points of two followers differ.  So all others only finish old moves (`stand`).
2. **How a leader leaves** (`leave_point`).  It reads some `Y ≠ Ξ`.  The circle gives `Ξ - 1/3 ≤ Y < Ξ`.  The called follower is not
   below its row under `Ξ`, so it is exactly on `Y`.  The leader is on a ray under `Y`, and this is the ray of a closer follower,
   since on the ray of a farther one the called follower would have to be on its row.
3. **The closest follower** has no closer one, so its signals are held (`closest_held`).  Nothing is asked of the others.
4. **For another follower**, all others of the half came down by `Ξ - Y` or more on moves that were pending when the signal was
   given (`lets_go`; targets more than `1` above the place are excluded by `Field.up`).  The closest one was on its row then, with a lower target.
5. **Where that target is from** (`held_or_last`).  From a signal it cannot be: that signal was right, so by 3 it was held until the
   follower was on its row, and then its target is its place.  So it is from a last signal.

A final phase seen from the base column, an exception in `SevenLateSignals.right_or_last`, is no exception here.

## The answer to the question of the task

* **A right signal can be let go, from planted states.**  The search below gives exact runs.  They start in planted states with old
  targets; that a run of the program reaches such a state is not shown, and the runs are not formalised in Lean.  All signals that
  were let go are from the first epoch.
* Later, **if all signals are right since one epoch** (which the open `LateRight` would give), the only case left is `LastOnWay`.  No run
  with it was found; it is not excluded.

## What is left for `LateRight → LateServiceFirst` (a flat list)

1. `LateClear`.  At the time of the last signal all followers are within `1/4` of their rows under one `Ξ₀`; when the later signal
   is given, all others of the half are on `Ξ` or on their rows with lower targets.  By hand, if `Ξ ≠ Ξ₀`, almost all followers
   change their heights in between; not excluded are moves of several signals that were let go before.
2. From `LateHeld` to `LateServiceFirst`: after a final phase or a last signal no service that is not a final phase is seen.
   By hand, with `LateHeld` at most one move from a late signal is pending in each half; not done is how pending moves of last signals and the
   way of a leader down to its row fit in.  `SevenServiceFirst.Hush` treats stretches without signals only.
3. `LateRight` itself (items 1 and 2 of `Async/SevenLateSignals.lean`).

## Search: evidence, not a proof

Exact arithmetic (integer vectors over a basis of a real cyclotomic field), the program of task 7230 with a record of every right
signal and a directed adversary that stops all followers on a common lower reading.  `(n, colours) = (8, 2), (8, 3), (8, 4), (10, 2)`,
about 8 CPU-minutes, starts with planted old targets and the start of task 7160 with six followers and its neighbours.  Let go: 754
right signals, all given in the first epoch.  In all of them the called follower was not the closest, and every closer one was on its
row with a lower target.  Controls: for `n = 6` the program finds the homecoming of task 7160.  Limits: sampled, not exhaustive;
after the first epoch the adversary never found a possible stop, so the zeros there are weak evidence.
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

namespace SevenHeldSignals

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy way_rest)
open SevenSeenService
open SevenLateSignals (last_look gate_both Reads Plain RightSignal LateRight LateServiceFirst)

/-! ## The leader at a signal point, in numbers -/

section numbers

variable {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h : Fin N → ℝ} {X Y p v p' v' z' : ℝ} {f g : Fin N}

/-- **While the leader stands at the signal point of `f` under `X`, only `f` can obey it**, and only under `X`. -/
theorem only_called (G : Geo H a d ρ κ) (hf : f ∈ H) (e : On (a f) (d f) X 1 p v) (O : Obeyed H a d ρ h g Y p v z') :
    g = f ∧ X - ρ f ≤ z' ∧ z' ≤ h g := by
  obtain ⟨A, D, W, hD, hn, hp, hv, -, hd, -, z1, z2⟩ := O
  obtain rfl := G.at_point hf e hD hn hp hv
  have e1 : a f = A := by rw [← hp, e.1, one_mul]
  have e2 : d f = D := by have := e.2; linarith
  obtain ⟨h1, rfl⟩ := hd f hf e1 e2
  subst h1
  exact ⟨rfl, z1, z2⟩

/-- **When a leader leaves the signal point of `f`** under `X` although `f` is not on its row: it reads some `Y` with
`X - 1/3 ≤ Y < X`, `f` is exactly on `Y`, all followers of the half are on `Y` or on their rows under `Y`, and there is a
follower closer to the base than `f`. -/
theorem leave_point (G : Geo H a d ρ κ) (hf : f ∈ H) (ha : a f ≠ 0) (V : View H a d ρ κ h Y p v p' v')
    (e : On (a f) (d f) X 1 p v) (hno : ¬ On (a f) (d f) X 1 p' v') (hl : X - ρ f ≤ h f) (hr : h f ≠ X - ρ f) :
    Y < X ∧ X ≤ Y + 1 / 3 ∧ h f = Y ∧ (∃ g ∈ H, κ g < κ f) ∧ ∀ g ∈ H, h g = Y ∨ h g = Y - ρ g := by
  obtain ⟨V1, g, hg, s, s', s0, s1, s0', s1', o1, o2, -, c2, c3⟩ := V
  have e1 : p = a f := by rw [e.1, one_mul]
  have e2 : v = X - d f := by rw [e.2, one_mul]
  obtain ⟨q1, q2, q3⟩ := G.circle hg s0 s1 o1 (G.pos f hf) (G.norm f hf) e1 e2
  have hne : X ≠ Y := by
    intro h
    obtain ⟨rfl, h1, h2⟩ := q3 h
    obtain rfl := G.inj g hg f hf h1 h2
    subst h
    rcases s1'.eq_or_lt with rfl | hlt
    · exact hno o2
    · exact hr (c2 hlt)
  have two : ∀ k ∈ H, h k = Y ∨ h k = Y - ρ k := fun k hk => by
    rcases V1 k hk with h1 | h1 | ⟨-, -, h1⟩
    · exact .inl h1
    · exact .inr h1
    · exact absurd (G.at_point hk h1 (G.pos f hf) (G.norm f hf) e1 e2) hne
  have hlt : Y < X := lt_of_le_of_ne q1 hne.symm
  have hfY : h f = Y := (two f hf).resolve_right fun h => by linarith
  have hs : 0 < s := s0.lt_of_ne fun h => ha (by rw [← e1, o1.1, ← h, zero_mul])
  refine ⟨hlt, q2, hfY, ⟨g, hg, ?_⟩, two⟩
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h1 | h1
  · obtain rfl := G.key f hf g hg h1
    have : s = 1 := by
      have h2 : (s - 1) * a f = 0 := by have := o1.1; rw [e1] at this; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact absurd h3 ha
    subst this
    have := o1.2
    rw [e2] at this
    exact hne (by linarith)
  · have := c3 (.inl hs) f hf h1
    have := G.row f hf
    linarith

end numbers

section window

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {s T : ℕ} {X : ℝ}

/-- **While the leader stands at the signal point of `f`** a follower `g` stays, place and target, in every interval that has
its place and its target; for `f` itself the interval must reach down to its row. -/
theorem stand (S : Sys r H q a d ρ κ h z p v p' v' s T) {f g : Fin w.1.n} (hf : f ∈ H) (hg : g ∈ H) {t j : ℕ} (h1 : s ≤ t)
    (h2 : t ≤ j) (h3 : j ≤ T) (hp : ∀ k, t ≤ k → k < j → On (a f) (d f) X 1 (p k) (v k)) {A B : ℝ} (hA : g = f → A ≤ X - ρ f)
    (h0 : (A ≤ h t g ∧ h t g ≤ B) ∧ A ≤ z t g ∧ z t g ≤ B) : (A ≤ h j g ∧ h j g ≤ B) ∧ A ≤ z j g ∧ z j g ≤ B := by
  induction j, h2 using Nat.le_induction with
  | base => exact h0
  | succ j h2 ih =>
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega) fun k a1 a2 => hp k a1 (by omega)
    rcases S.step j (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f', -, -, -, -, -, -, hh, hz⟩ | ⟨-, -, -, hh⟩
    · rw [(hh g hg).1, (hh g hg).2]
      exact ⟨⟨i1, i2⟩, i3, i4⟩
    · rw [(hh g hg).1]
      refine ⟨⟨i1, i2⟩, ?_⟩
      by_cases hgf : g = f'
      · subst hgf
        rcases hz with hz | ⟨Y, O⟩
        · rw [hz]; exact ⟨i1, i2⟩
        · obtain ⟨e, z1, z2⟩ := only_called S.geo hf (hp j h2 (by omega)) O
          exact ⟨(hA e).trans z1, z2.trans i2⟩
      · rw [((hh g hg).2 hgf).2]; exact ⟨i3, i4⟩
    · obtain ⟨β, b0, b1, e1, e2⟩ := hh g hg
      rw [e1, e2]
      have b1' := sub_nonneg.2 b1
      refine ⟨⟨?_, ?_⟩, i3, i4⟩
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 i3), mul_nonneg b1' (sub_nonneg.2 i1)]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 i4), mul_nonneg b1' (sub_nonneg.2 i2)]

end window

/-! ## One *Look* -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i g : Fin n} {b ρ : ℝ} {z : ℝ × ℝ}

/-- A signal point is off the base column. -/
theorem sigA_ne (h : Team x col e) (hb : Base n b) (hg : Foll n (x g).1) (ho : Own b (x g).1) : sigA col x b g ≠ 0 := by
  obtain ⟨s, a, d, hs, ha, -, -, -, h2⟩ := h.signal_form (col := col) hb hg ho
  unfold sigA
  rw [h2 0]
  simp only
  rcases hs with rfl | rfl <;> intro h <;> linarith

/-- **A follower rises by at most `1/2` in one *Look***, if no break is complete and no homecoming goes on. -/
theorem rise_half (h : Team x col e) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) : z.2 ≤ (x i).2 + 1 / 2 := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  suffices ht : t.2 ≤ 1 / 2 by
    rw [ez]; nlinarith [mul_le_mul_of_nonneg_left ht b0]
  have stay : t = ((x i).1, 0) → t.2 ≤ 1 / 2 := fun h => by rw [h]; norm_num
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact stay ht
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hn, Ξ, k, -, r1, -, rfl⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · simp only; linarith
  · exact stay ht
  · exact stay ht
  swap
  · exact stay ht
  have ho := abs_le.1 (hR.1.1.2.1 _ (Finset.mem_insert_self _ _) hi).1
  unfold off at ho
  simp only at ho
  unfold Reply at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact stay ht
  · rw [ht]; simp only; linarith [ho.1]
  · rw [ht]; simp only; linarith [ho.1]
  · exact stay ht
  · rw [ht]; simp only; linarith [ho.1]

end look

/-! ## Stretches with services, final phases and last signals in any order -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ : ℝ} {l l' f : Fin w.1.n} {s T : ℕ}

/-- **What `Seen` and `Inside` give for a stretch**, even `n ≥ 8`, with the two leaders named.  Services, final phases and last
signals may come in any order. -/
structure Field (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) ∨ SeesFinal r α c t p

/-- **The leader `l` gives the follower `f` a right signal at the time `t`**, read under `Ξ`: this is `RightSignal` with its `Ξ`
named, and the new target of `f` is not above its place. -/
structure Gives (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) (f : Fin w.1.n) (Ξ : ℝ) :
    Prop where
  look : r.Looks t f
  foll : Foll w.1.n (plc r α c t f).1
  reads : Reads w.1.col (plc r α c t) b Ξ l f (rk (palette w.1.col) (w.1.col f))
  low : rowOf w.1.col Ξ f ≤ (tgt r α c (t + 1) f).2
  le : (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2
  stay : ∀ t', t ≤ t' → (∀ k, t ≤ k → k < t' → ¬ r.Looks k l) → plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f

/-- **The signal for `f` is held until `f` is on its row**: at every time from `t` to `T` the leader is at the signal point, or one
of its *Looks* since `t` found `f` exactly on its row. -/
def HeldUntil (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (Ξ : ℝ) (t T : ℕ) : Prop :=
  ∀ t', t ≤ t' → t' ≤ T → plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f ∨
    ∃ u, t ≤ u ∧ u < t' ∧ r.Looks u l ∧ (plc r α c u f).2 = rowOf w.1.col Ξ f

/-- **The closest follower is still on its way down from a last signal** while `f` gets a signal at the time `t` under `Ξ`: `g` is
the closest follower of the half and closer than `f`; its last *Look* before `t`, at a time `u ≥ m`, obeyed a last signal; it is
on its row under `Ξ` and has a lower target.  Also every other follower of the half but `f` has a lower target. -/
def LastOnWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (m t : ℕ) (f : Fin w.1.n) (Ξ : ℝ) : Prop :=
  ∃ g u, m ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ (∀ k, u < k → k < t → ¬ r.Looks k g) ∧
    (Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1) ∧ |(plc r α c t g).1 - b| < |(plc r α c t f).1 - b| ∧
    (∀ g', Foll w.1.n (plc r α c t g').1 → Own b (plc r α c t g').1 → g' ≠ g →
      |(plc r α c t g).1 - b| < |(plc r α c t g').1 - b|) ∧
    (plc r α c t g).2 = rowOf w.1.col Ξ g ∧
    ∀ g', Foll w.1.n (plc r α c t g').1 → Own b (plc r α c t g').1 → g' ≠ f → (tgt r α c t g').2 < (plc r α c t g').2

theorem LastOnWay.mono {m m' t : ℕ} (hm : m' ≤ m) (h : LastOnWay r α c b m t f Ξ) : LastOnWay r α c b m' t f Ξ := by
  obtain ⟨g, u, h1, h2⟩ := h
  exact ⟨g, u, hm.trans h1, h2⟩

theorem field_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) :
    ∃ e b b' l l', Field r α c e b b' l l' s T := by
  obtain ⟨e, b, b', l, l', D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  exact ⟨e, b, b', l, l', D, hn, hN, hQ, hV⟩

section way

variable (D : Duo r α c e b b' l l')

include D

/-- Without a *Look* a robot keeps its target and is on the way to it. -/
theorem glide {i : Fin w.1.n} {u t : ℕ} (h : u ≤ t) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k i) :
    tgt r α c t i = tgt r α c u i ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      (plc r α c t i).2 = (plc r α c u i).2 + β * ((tgt r α c u i).2 - (plc r α c u i).2) := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨rfl, 0, le_rfl, zero_le_one, by ring⟩
  | succ t h ih =>
    obtain ⟨i1, β, b0, b1, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    obtain ⟨β', b0', b1', x1, x2⟩ := (D.one t i).resolve_right fun hx => hn t h (by omega) hx.1
    refine ⟨x2.trans i1, β + β' * (1 - β), by nlinarith, by nlinarith, ?_⟩
    rw [x1, i1]
    unfold partWay
    simp only
    rw [i2]; ring

end way

namespace Field

variable (F : Field r α c e b b' l l' s T)

include F

theorem symm : Field r α c e b' b l' l s T := ⟨F.duo.symm, F.n8, F.near, F.quiet, F.view⟩

theorem mono {s' T' : ℕ} (h1 : s ≤ s') (h2 : T' ≤ T) : Field r α c e b b' l l' s' T' :=
  ⟨F.duo, F.n8, fun t a b => F.near t (h1.trans a) (b.trans h2), fun t a b => F.quiet t (h1.trans a) (b.trans h2),
    fun t a b => F.view t (h1.trans a) (by omega)⟩

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨F.duo.n5, fun j => ?_, F.duo.two, w.2.2.2⟩
  rcases F.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (F.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

/-- While the leader `l` is off its base column the stretch is `Plain` for it. -/
theorem plain (hx : ∀ t, s ≤ t → t < T → (plc r α c t l).1 ≠ b) : Plain r α c e b b' l l' s T :=
  ⟨F.duo, F.n8, F.near, F.quiet, fun t h1 h2 hl => F.view t h1 h2 b l (F.duo.lead t) hl, fun t h1 h2 _ _ => hx t h1 h2,
    fun t h1 h2 _ _ hL => hx t h1 h2 (hL.2.2 b l (F.duo.lead t))⟩

/-- After one epoch no target of a follower is more than `1/2` above its place. -/
theorem up {s₁ t : ℕ} (E : r.Epoch s s₁) (h1 : s₁ ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c t g).1) :
    (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 / 2 := by
  have D := F.duo
  have hs := E.1
  have h := F.team (show s ≤ t by omega) h2
  refine SevenSeenOver.settle (P := fun k => (tgt r α c k g).2 ≤ (plc r α c k g).2 + 1 / 2) E g (h1.trans h2) (fun k a1 a2 hP => ?_) t h1 h2
  by_cases hl : r.Looks k g
  · obtain ⟨-, x2, hT⟩ := D.look hl
    have hk := F.team a1 a2.le
    obtain ⟨q1, q2⟩ := F.quiet k a1 a2.le
    simp only [x2]
    exact rise_half hk q1 q2 ((h.same_foll hk).2 hg) hT
  · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k g).resolve_right fun hx => hl hx.1
    have hP := hP.resolve_right hl
    simp only [x1, x2]
    unfold partWay
    simp only
    nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.2 b1)]

/-- **A right signal that is let go.**  At the time `t'` the leader is not at the signal point of `f` any more, and no *Look* of it
found `f` on its row.  Then at some *Look* before, the leader found `f` exactly on some `Y` with `Ξ - 1/3 ≤ Y < Ξ`;
some follower of the half is closer than `f`; and at the time `t` every other follower of the half had a target lower than its
place by `Ξ - Y` or more (or one more than `1` above it, which `up` excludes after an epoch). -/
theorem lets_go {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ t') (h3 : t' ≤ T) (Gv : Gives r α c b l t f Ξ)
    (hno : plc r α c t' l ≠ signalFor w.1.col (plc r α c t) b Ξ f)
    (hrow : ∀ u, t ≤ u → u < t' → r.Looks u l → (plc r α c u f).2 ≠ rowOf w.1.col Ξ f) :
    ∃ j Y, t < j ∧ j < t' ∧ r.Looks j l ∧ Y < Ξ ∧ Ξ ≤ Y + 1 / 3 ∧ (plc r α c j f).2 = Y ∧
      (∃ g, Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ |(plc r α c t g).1 - b| < |(plc r α c t f).1 - b|) ∧
      ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ f → (tgt r α c t g).2 ≤ (plc r α c t g).2 + 1 →
        (tgt r α c t g).2 ≤ (plc r α c t g).2 - (Ξ - Y) := by
  have D := F.duo
  have h := F.team h1 (h2.trans h3)
  have hfl : f ≠ l := fun e' => h.not_foll (D.lead t) (e' ▸ Gv.foll)
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = signalFor w.1.col (plc r α c t) b Ξ f := ⟨_, rfl⟩
  rw [← hS₀] at hno
  have p0 : plc r α c t l = S₀ := by rw [hS₀]; exact Gv.reads.point
  -- the *Look* at which the leader gets another target
  have key : ∀ u, t ≤ u → (∀ k, t ≤ k → k ≤ u → plc r α c k l = S₀) ∨
      ∃ j, t < j ∧ j < u ∧ r.Looks j l ∧ tgt r α c (j + 1) l ≠ S₀ ∧ ∀ k, t ≤ k → k ≤ j → plc r α c k l = S₀ := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact .inl fun k a1 a2 => by rw [le_antisymm a2 a1]; exact p0
    | succ u hu ih =>
      rcases ih with i | ⟨j, j1, j2, j3⟩
      swap
      · exact .inr ⟨j, j1, by omega, j3⟩
      by_cases hs : plc r α c (u + 1) l = S₀
      · refine .inl fun k a1 a2 => ?_
        rcases Nat.lt_or_ge u k with h4 | h4
        · rw [show k = u + 1 by omega]; exact hs
        · exact i k a1 h4
      right
      by_cases hl : r.Looks u l
      · exact absurd (by rw [(D.look hl).2.1]; exact i u hu le_rfl) hs
      obtain ⟨β, -, -, x1, -⟩ := (D.one u l).resolve_right fun hx => hl hx.1
      have ht : tgt r α c u l ≠ S₀ := fun e' => hs (by rw [x1, i u hu le_rfl, e', way_rest])
      by_cases hex : ∃ v, t ≤ v ∧ v < u ∧ r.Looks v l
      · obtain ⟨j, j1, j2, j3, j4⟩ := last_look hex
        have e1 := (glide D (show j + 1 ≤ u from j2) fun k a1 a2 => j4 k (by omega) a2).1
        have : j ≠ t := fun e' => hfl (looks_same Gv.look (e' ▸ j3))
        exact ⟨j, by omega, by omega, j3, by rwa [← e1], fun k a1 a2 => i k a1 (by omega)⟩
      · push Not at hex
        refine absurd ?_ hs
        rw [hS₀]
        refine Gv.stay (u + 1) (by omega) fun k a1 a2 => ?_
        rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
        · exact hl
        · exact hex k a1 a2
  rcases key t' h2 with i | ⟨j, j1, j2, j3, j4, j5⟩
  · exact absurd (i t' h2 le_rfl) hno
  -- the window as numbers
  have hfo := Gv.reads.own
  have hfH : f ∈ halfOf (plc r α c t) b := mem_half.2 ⟨Gv.foll, hfo⟩
  have on : ∀ y : ℝ × ℝ, On (sigA w.1.col (plc r α c t) b f) (sigD w.1.col (plc r α c t) b f) Ξ 1 (y.1 - b) y.2 ↔ y = S₀ :=
    fun y => by rw [on_iff, onWay_one, hS₀]
  have ha := sigA_ne h (D.lead t).1 Gv.foll hfo
  have hx := (D.look Gv.look).2.1
  have B := (F.mono (show s ≤ t + 1 by omega) (show j + 1 ≤ T by omega)).plain fun k a1 a2 hb => ha (by
    have := ((on _).2 (j5 k (by omega) (by omega))).1
    rw [hb, one_mul] at this; linarith)
  have S := B.sys (show t + 1 ≤ j + 1 by omega)
  rw [hx] at S
  have G := S.geo
  obtain ⟨Y, V⟩ := S.view_ex (show t + 1 ≤ j by omega) (Nat.lt_succ_self j) j3
  have std := fun {g : Fin w.1.n} (hg : g ∈ halfOf (plc r α c t) b) {A B : ℝ} => stand S (X := Ξ) (A := A) (B := B) hfH hg le_rfl
    (show t + 1 ≤ j by omega) (Nat.le_succ j) fun k a1 a2 => (on (plc r α c k l)).2 (j5 k (by omega) (by omega))
  have ff := std hfH (A := Ξ - below w.1.col f) (B := (plc r α c t f).2) (fun _ => le_rfl)
    ⟨⟨by simp only [hx]; exact Gv.low.trans Gv.le, by simp only [hx]; exact le_rfl⟩, Gv.low, Gv.le⟩
  obtain ⟨y1, y2, y3, ⟨g₀, g1, g2⟩, y5⟩ := leave_point G hfH ha V ((on (plc r α c j l)).2 (j5 j (by omega) le_rfl))
    (fun h => j4 ((on (tgt r α c (j + 1) l)).1 h)) ff.1.1 (hrow j (by omega) j2 j3)
  refine ⟨j, Y, j1, j2, j3, y1, y2, y3, ⟨g₀, (mem_half.1 g1).1, (mem_half.1 g1).2, g2⟩, fun g a1 a2 a3 a4 => ?_⟩
  have hg := mem_half.2 ⟨a1, a2⟩
  have tg : tgt r α c (t + 1) g = tgt r α c t g := by
    rcases D.one t g with ⟨β, -, -, -, h4⟩ | h4
    · exact h4
    · exact absurd (looks_same h4.1 Gv.look) a3
  obtain ⟨A, hA⟩ : ∃ A, A = min (plc r α c t g).2 (tgt r α c t g).2 := ⟨_, rfl⟩
  have k1 := std hg (A := A) (B := (plc r α c t g).2 + 1) (fun e' => absurd e' a3)
    ⟨⟨by simp only [hx, hA]; exact min_le_left _ _, by simp only [hx]; linarith⟩,
      by simp only [tg, hA]; exact min_le_right _ _, by simp only [tg]; exact a4⟩
  obtain ⟨⟨k2, k3⟩, -⟩ := k1
  have hρ := G.row g hg
  by_contra hcon
  have k4 : (plc r α c t g).2 - (Ξ - Y) < A := by rw [hA]; exact lt_min (by linarith) (not_le.1 hcon)
  have k5 := Gv.reads.half g a1 a2 a3
  rw [row_at] at k5
  have k6 := y5 g hg
  rcases k5 with k5 | k5 <;> rcases k6 with k6 | k6 <;> linarith

/-- **A right signal for the closest follower of a half is always held** until this follower is on its row, whatever the leader
sees and whatever the other followers do. -/
theorem closest_held {t : ℕ} (h1 : s ≤ t) (Gv : Gives r α c b l t f Ξ)
    (hc : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 →
      |(plc r α c t f).1 - b| ≤ |(plc r α c t g).1 - b|) : HeldUntil r α c b l f Ξ t T := by
  intro t' a1 a2
  by_contra hcon
  push Not at hcon
  obtain ⟨j, Y, -, -, -, -, -, -, ⟨g, g1, g2, g3⟩, -⟩ := F.lets_go h1 a1 a2 Gv hcon.1 hcon.2
  exact absurd g3 (not_lt.2 (hc g g1 g2))

/-- `RightSignal` with its `Ξ` named. -/
theorem gives_of {t : ℕ} {b₁ : ℝ} {l₁ : Fin w.1.n} (h1 : s ≤ t) (h2 : t < T) (hf : Foll w.1.n (plc r α c t f).1)
    (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β)
    (R : RightSignal r α c b₁ l₁ t f) : ∃ Ξ, Gives r α c b₁ l₁ t f Ξ := by
  obtain ⟨Ξ, -, -, -, -, -, R1, R2, R3⟩ := R
  have := F.n8
  obtain ⟨q1, q2⟩ := F.quiet t h1 h2.le
  obtain ⟨-, -, -, -, -, -, z2⟩ := gate_both (F.team h1 h2.le) (by omega) F.duo.even q1 q2 hf (F.duo.look hM.1).2.2 hM.2 hoff
  exact ⟨Ξ, hM.1, hf, R1, R2, z2, R3⟩

/-- **A right signal is held until the follower is on its row, or the closest follower of the half is still on its way down from
a last signal**, if all signals are right since one epoch before (`hR`, from the time `m` on). -/
theorem held_or_last {m m₁ t : ℕ} (h1 : s ≤ m) (E : r.Epoch m m₁) (h2 : m₁ ≤ t) (h3 : t < T)
    (hR : ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f)
    (Gv : Gives r α c b l t f Ξ) : HeldUntil r α c b l f Ξ t T ∨ LastOnWay r α c b m t f Ξ := by
  by_cases hH : HeldUntil r α c b l f Ξ t T
  · exact .inl hH
  right
  have D := F.duo
  have hn := F.n8
  have mm := E.1
  unfold HeldUntil at hH
  push Not at hH
  obtain ⟨t', a1, a2, a3, a4⟩ := hH
  obtain ⟨j, Y, -, -, -, y1, -, -, ⟨g₀, q1, q2, q3⟩, low⟩ := F.lets_go (by omega) a1 a2 Gv a3 a4
  have h := F.team (show s ≤ t by omega) h3.le
  have G := geo_of h D.even (by omega) (D.lead t).1
  obtain ⟨g, hg, first⟩ := G.first
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  have gf : |(plc r α c t g).1 - b| < |(plc r α c t f).1 - b| := by
    by_cases e' : g₀ = g
    · subst e'; exact q3
    · exact lt_trans (first g₀ (mem_half.2 ⟨q1, q2⟩) e') q3
  have hgf : g ≠ f := fun e' => by subst e'; exact lt_irrefl _ gf
  have low' : ∀ g', Foll w.1.n (plc r α c t g').1 → Own b (plc r α c t g').1 → g' ≠ f →
      (tgt r α c t g').2 < (plc r α c t g').2 := fun g' b1 b2 b3 => by
    have := (F.mono h1 le_rfl).up E h2 h3.le b1
    have := low g' b1 b2 b3 (by linarith)
    linarith
  have lg := low' g g1 g2 hgf
  -- the last *Look* of the closest follower
  obtain ⟨u₀, u1, u2, u3⟩ := Sys.look_in E g
  obtain ⟨u, v1, v2, v3, v4⟩ := last_look (k := t) ⟨u₀, u1, by omega, u3⟩
  obtain ⟨t1, β, b0, b1, t2⟩ := glide D (show u + 1 ≤ t from v2) fun k c1 c2 => v4 k (by omega) c2
  have hx := (D.look v3).2.1
  rw [hx] at t2
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  have gu : Foll w.1.n (plc r α c u g).1 := (h.same_foll hu).2 g1
  have go : Own b (plc r α c u g).1 := by rw [h.same_abs hu g1]; exact g2
  have hM : Moves r α c u g := ⟨v3, fun e' => by
    rw [e'] at t2
    have e3 : (tgt r α c t g).2 = (plc r α c u g).2 := by rw [t1, e']
    rw [e3, t2] at lg
    linarith⟩
  refine ⟨g, u, v1, v2, ⟨gu, hM, ?_⟩, v4, ⟨g1, g2⟩, gf, fun g' b1 b2 b3 => first g' (mem_half.2 ⟨b1, b2⟩) b3,
    Gv.reads.clear g g1 g2 gf, low'⟩
  by_contra hoff
  push Not at hoff
  -- else it obeyed a signal, which is right and so is held
  obtain ⟨b₁, l₁, hl₁, ho₁, R⟩ := hR u g v1 (by omega) gu hM hoff
  obtain rfl := own_unique (D.lead u).1 hl₁.1 (hu.onCol gu) go ho₁
  obtain rfl := hu.lead_one (D.lead u) hl₁
  obtain ⟨Ξ₀, Gu⟩ := F.gives_of (by omega) (by omega) gu hM hoff R
  have hc := F.closest_held (by omega) Gu fun g' b1 b2 => by
    have b1' := (hu.same_foll h).2 b1
    rw [← hu.same_abs h gu, ← hu.same_abs h b1]
    by_cases e' : g' = g
    · rw [e']
    · exact (first g' (mem_half.2 ⟨b1', by rw [hu.same_abs h b1]; exact b2⟩) e').le
  rcases hc t v2.le h3.le with h4 | ⟨v, w1, w2, w3, w4⟩
  · -- two signal points at once
    have o1 : On (sigA w.1.col (plc r α c t) b g) (sigD w.1.col (plc r α c t) b g) Ξ₀ 1 ((plc r α c t l).1 - b)
        (plc r α c t l).2 := by
      rw [on_iff, onWay_one, hu.same_signal h gu]; exact h4
    have o2 : On (sigA w.1.col (plc r α c t) b f) (sigD w.1.col (plc r α c t) b f) Ξ 1 ((plc r α c t l).1 - b)
        (plc r α c t l).2 := by
      rw [on_iff, onWay_one]; exact Gv.reads.point
    have hfH := mem_half.2 ⟨Gv.foll, Gv.reads.own⟩
    have e1 := G.at_point hg o1 (G.pos f hfH) (G.norm f hfH) (by rw [o2.1, one_mul]) (by rw [o2.2, one_mul])
    subst e1
    exact hgf (G.inj g hg f hfH (by linarith [o1.1, o2.1]) (by linarith [o1.2, o2.2]))
  · -- it was on its row, so its target is its place
    have hvu : v ≠ u := fun e' => hu.not_foll (D.lead u) (looks_same (e' ▸ w3) v3 ▸ gu)
    obtain ⟨s1, β₁, c0, c1, s2⟩ := glide D (show u + 1 ≤ v by omega) fun k d1 d2 => v4 k (by omega) (by omega)
    obtain ⟨s3, β₂, c0', c1', s4⟩ := glide D w2.le fun k d1 d2 => v4 k (by omega) d2
    rw [hx, w4] at s2
    have z1 := Gu.low
    have z2 := Gu.le
    have z3 : (tgt r α c (u + 1) g).2 = rowOf w.1.col Ξ₀ g := by
      refine le_antisymm ?_ z1
      rw [s2]
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 z2)]
    rw [s1, z3, w4] at s4
    have z4 : (tgt r α c t g).2 = rowOf w.1.col Ξ₀ g := by rw [t1]; exact z3
    rw [z4, s4] at lg
    linarith

end Field

/-! ## The consequences of `LateRight` -/

/-- **Under the open `LateRight`, late signals are held, up to one event**, even `n ≥ 8`.  There is a number `C` such that in every
stretch from `s` to `T` with the hypotheses `Seen` and `Inside` of `SevenSeen.InsideEnds`, a signal that moves a follower `f` at
least `C` epochs after `s`, while some leader is off its base column, is right, and it is held until `f` is on its row, or at that
moment the closest follower of the half is still on its way down from a last signal. -/
theorem held_of_late (hL : LateRight) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧
        (HeldUntil r α c b l f Ξ t T ∨ LastOnWay r α c b s t f Ξ) := by
  obtain ⟨C, hL⟩ := hL
  refine ⟨C + 1, fun δ hδ w hn ho h2 r hr α c hF s m T hE hmT hyp t f h1 h3 hf hM hoff => ?_⟩
  obtain ⟨m₀, E₁, E₂⟩ := epochs_add C hE
  obtain ⟨m₁, E, -, hm⟩ := Sys.split_epoch E₂
  have sm := epochs_le E₁
  have mm := E.1
  have hR := hL δ hδ w hn ho h2 r hr α c hF s m₀ T E₁ (by omega) hyp
  obtain ⟨b₁, l₁, hl₁, ho₁, R⟩ := hR t f (by omega) h3 hf hM hoff
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have main : ∀ {b b' l l'}, Field r α c e b b' l l' s T → Own b (plc r α c t f).1 →
      ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧
        (HeldUntil r α c b l f Ξ t T ∨ LastOnWay r α c b s t f Ξ) := by
    intro b b' l l' F hfo
    have h := F.team (show s ≤ t by omega) h3.le
    obtain rfl := own_unique (F.duo.lead t).1 hl₁.1 (h.onCol hf) hfo ho₁
    obtain rfl := h.lead_one (F.duo.lead t) hl₁
    obtain ⟨Ξ, Gv⟩ := F.gives_of (by omega) h3 hf hM hoff R
    exact ⟨b, l, Ξ, hl₁, ho₁, Gv, (F.held_or_last sm E (by omega) h3 hR Gv).imp_right (LastOnWay.mono sm)⟩
  by_cases hfo : Own b (plc r α c t f).1
  · exact main F hfo
  · refine main F.symm ?_
    by_contra hfo'
    exact F.duo.ne (not_own_one (F.duo.lead t).1 (F.duo.lead' t).1 hfo hfo')

/-- **Late signals are right and held**, even `n ≥ 8`: STATED, OPEN.  From `C` epochs on every signal that moves a follower while a
leader is off its base column is right, and its leader stays at the signal point until it sees the follower on its row. -/
def LateHeld : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    ∃ b l Ξ, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T

/-- **No late signal while a last signal is on its way**, even `n ≥ 8`: STATED, OPEN.  From `C` epochs on, no follower gets a right
signal while the closest follower of its half is on its row with a lower target from a last signal, and all others of the half
have lower targets too (`LastOnWay`). -/
def LateClear : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t f b l Ξ, m ≤ t → t < T → Gives r α c b l t f Ξ → ¬ LastOnWay r α c b s t f Ξ

/-- **`LateRight` and `LateClear` give `LateHeld`.** -/
theorem lateHeld_of (hL : LateRight) (hC : LateClear) : LateHeld := by
  obtain ⟨C, h1⟩ := held_of_late hL
  obtain ⟨C', h2⟩ := hC
  refine ⟨C + C', fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨m₁, E₁, E₁'⟩ := epochs_add C hE
  obtain ⟨m₂, E₂, E₂'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s m by rwa [Nat.add_comm])
  have := epochs_le E₁'
  have := epochs_le E₂'
  obtain ⟨b, l, Ξ, q1, q2, q3, q4⟩ :=
    h1 δ hδ w hn ho hc r hr α c hF s m₁ T E₁ (by omega) hyp t f (by omega) a2 hf hM hoff
  exact ⟨b, l, Ξ, q1, q2, q3,
    q4.resolve_right (h2 δ hδ w hn ho hc r hr α c hF s m₂ T E₂ (by omega) hyp t f b l Ξ (by omega) a2 q3)⟩

end runs

end SevenHeldSignals

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
