module

public import MobilityMatters.Survey.Separation.Async.SevenSeenService

@[expose] public section

/-!
# Seventh revision for `separation/async`: services after a final phase when no signal is obeyed, even `n ≥ 8`

Hub task 7222, which continues 7209 (`Async/SevenSeenService.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase
are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113),
never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN, also for even `n ≥ 8`, and `ServiceFirst` is neither proved nor refuted here.**  Proved is
the conclusion of `InsideEnds` for even `n ≥ 8` and stretches of `102 · size` epochs in which no signal is obeyed (`NoSignal`);
there the hypothesis `ServiceFirst` of task 7209 is not needed.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: `ServiceFirst` from a multiple of `size` epochs on | `SevenSeenService.ServiceFirst` | **OPEN** (a hypothesis of task 7209, not used here) |
| ours: signals pause, or the start is over, even `n ≥ 8` | `SevenServiceFirst.SignalsPause` | **OPEN**, STATED ONLY |
| ours: the conclusion of `InsideEnds` without signals | `SevenServiceFirst.over_of_noSignal` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, two colours, `NoSignal`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: the conclusion of `InsideEnds` for even `n ≥ 8` | `SevenServiceFirst.over_of_pause` | PROVED (CONDITIONAL: the open `SignalsPause`, which is equivalent to this conclusion) |
| p. 188: one final view or last signal fixes the followers | `SevenServiceFirst.Hush.flat` | PROVED (CONDITIONAL: `Hush`, three epochs before) |
| pp. 187-188: a leader in a service with nobody on a row goes out | `SevenServiceFirst.goes_out` | PROVED, one *Look* |
| pp. 187-188: a leader in a service with nobody on `Ξ` does not go out | `SevenServiceFirst.goes_in` | PROVED, one *Look* |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `SevenSeenInside.NoSignal`: whenever a *Look* moves a follower, both leaders are exactly on their base columns.  So last
  signals are allowed, and services and final phases may come in any order.

`Hush` puts these together with the names of the two leaders; `Flat` is what one final view or one last signal gives.  Both
are used only inside this file.  In a service that goes on, signals are obeyed all the time, so `NoSignal` is a real restriction.

## Why

1. **Three followers rest** after two epochs (`Hush.core`, from `SevenSeenInside.same_all`), whatever the leaders see.  So all
   final phases and all last signals have one `Ξ = X`.
2. **Flat** (`Hush.flat`).  After one final view or last signal every follower stays within `1/4` of the row of one colour under
   `X`, its own or, for at most one follower, another one; three are exactly on their rows.
3. **Two kinds of a service** (`Hush.kinds`).  A later service under `Y` has `Y = X`, or `Y ≤ X - 3/2`.  In the low kind some
   follower waits on `Y` and nobody is on its row: rows are half-integers below `Ξ`, so the sum of two is not one (`no_sum`).
4. **A low service** (`Hush.low_busy`): the leader that sees it goes out and never comes back.  It is then too low for a final
   phase and off its base column, so there is no last signal: only services are left, and `Busy.clean` ends the start.
5. **Only `Y = X`** (`Hush.same_xi`): leaders do not go out any more (`Hush.inward`).  If a view is still no final phase, a
   follower is off its row and its leader is on the signal point; it was off its base column for two epochs, so the
   follower rests, and the leader holds the signal for ever (`Hush.hold_busy`): again only services are left.
6. Else every view is a final phase, and `SevenSeenService.over_of_final` ends the start.

## What is left for `InsideEnds`, even `n ≥ 8` (a flat list)

1. `SignalsPause`.  By hand it needs the next two items, of which only parts are clear.
2. After a fixed number of epochs no signal is decoded with a wrong rank or a wrong `Ξ`.  Clear without last signals: all
   followers but two would change their heights within one leg of the leader.  Not closed: moves of last signals in between.
3. After a fixed number of epochs a follower on its way from a signal is held by its leader until it arrives.
4. The gate for both halves: `SevenSeenService.foll_look` states what a follower that obeys knows about its own half; the
   program gives the same for the other half (all followers fit one `Ξ`), which items 2 and 3 need.

## Search for a counterexample to `ServiceFirst`: evidence, not used by the proof

Own C++ program with the rules of the seventh revision, **exact arithmetic** (heights and offsets of leaders as integer vectors
over a basis of the real subfield of a cyclotomic field; equality without tolerance), about 6.5 CPU-minutes, about `10⁸` *Looks* tried;
`(n, κ) = (8,2), (8,3), (8,4), (10,2), (10,3)`.  Starts: random planted places with old targets for leaders and followers, which a
run need not reach.  Stops are sampled, so the search is not exhaustive, and it does not say how many states it reached in each
epoch.  Services that are no final phase after a final view or a last signal: only in the first epoch, only for
`(8,2)`, and only while a move from a signal was pending.  Signals for a wrong rank: only in the first epoch.  Signal moves not
held by the leader: only in the first two epochs.  Control: from the start of `SevenPhi.bad_run` (`n = 6`) the same program finds
the transient homecoming of task 7160.  Neighbours of `bad_run` for `n ≥ 8` were not used as starts.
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

namespace SevenServiceFirst

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves ReadAt Key)
open SevenSeenInside (seenBy lev NoSignal)
open SevenSeenService (SeesFinal LastSignal Busy ServiceFirst)

/-! ## One view of a service -/

section one

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {p f g : Fin n} {a : Fin m} {b Ξ ρ : ℝ}
  {z : ℝ × ℝ}

/-- A point of a ray to a signal point is off the base column, but for the base itself. -/
theorem ray_off (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ} (s0 : s ≠ 0) :
    (onWay b Ξ (signalFor col x b Ξ f) s).1 ≠ b := by
  obtain ⟨σ, c, d, hσ, hc, -, -, -, hs⟩ := h.signal_form (col := col) hb hf ho
  rw [hs Ξ]
  unfold onWay
  simp only
  intro h'
  have : s * (σ * c) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact s0 h1
  · rcases hσ with rfl | rfl <;> linarith

/-- The heights of a ray. -/
theorem ray_band (h : Team x col e) (hb : Base n b) (hf : Foll n (x f).1) (ho : Own b (x f).1) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    (onWay b Ξ (signalFor col x b Ξ f) s).2 ≤ Ξ ∧ Ξ - 1 / 3 < (onWay b Ξ (signalFor col x b Ξ f) s).2 := by
  obtain ⟨-, -, h1, h2, -⟩ := h.way_facts (Ξ := Ξ) (col := col) hb hf ho s0 s1
  exact ⟨h1, h2⟩

/-- `z` is between the base `b` and `y`, counted in abscissae. -/
def Inward (b y z : ℝ) : Prop := 0 ≤ (z - b) * ((y - b) - (z - b))

theorem Inward.base {y z : ℝ} (h : Inward b y z) (hy : y = b) : z = b := by
  unfold Inward at h
  subst hy
  have : (z - y) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  linarith

theorem Inward.move {y z β : ℝ} (h : Inward b y z) (b1 : β ≤ 1) : Inward b (y + β * (z - y)) z := by
  unfold Inward at h ⊢
  have : (z - b) * (y + β * (z - y) - b - (z - b)) = (1 - β) * ((z - b) * ((y - b) - (z - b))) := by ring
  rw [this]
  exact mul_nonneg (sub_nonneg.2 b1) h

/-- **All followers on their rows of a service**: the view is a final phase as well. -/
theorem final_of_rows (h : Team x col e) (hp : Leads x b p) (hI : InService n (palette col) (seenBy col x p a) Ξ)
    (hr : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f) : InFinal n (palette col) (seenBy col x p a) Ξ := by
  have rows : ∀ q ∈ seenBy col x p a, Foll n q.1.1 → Right (palette col) Ξ q := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj : j ≠ p := fun e' => h.not_foll hp (e' ▸ hf)
    unfold Right
    simp only [hj, ite_false]
    exact hr j hf
  refine ⟨fun q hq hf => ?_, fun b hb l hl hw => .inr (.inr (.inr ⟨rows, .inl (hI.2.2 b hb l hl hw)⟩))⟩
  have : off (palette col) Ξ q = 0 := by unfold off; exact sub_eq_zero.2 (rows q hq hf)
  rw [this]
  exact ⟨by norm_num, fun h => absurd rfl h⟩

/-- **A leader that sees a service in which nobody is on its row goes out**: its new target is on a ray, off the base column. -/
theorem goes_out (h : Team x col e) (hρ : 0 < ρ) (hl : Leads x b p) (hT : SevenMixed.Turn col x p ρ z)
    (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H) (S : Serve col x x Ξ) (O : Ord col x x Ξ)
    (none : ∀ f, Foll n (x f).1 → (x f).2 ≠ rowOf col Ξ f) : ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ 0 < s' ∧ s' ≤ 1 ∧ x p = onWay b Ξ (signalFor col x b Ξ f) s ∧
        z = onWay b Ξ (signalFor col x b Ξ f) s' := by
  have hC : Service.InOrder col x x Ξ := ⟨.inl ⟨S, O⟩, SevenSeenService.serve_notLow h S⟩
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x p).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb' hl.1 hw' hl.2
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨col p, mem_palette col p, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    refine Length.sound_down _ ?_
    have := Service.inOrder_sound h hC
    have e1 : (Finset.univ.image fun j => (x j, if j = p then col p else col j)) = Finset.univ.image fun j => (x j, col j) := by
      refine Finset.image_congr fun j _ => ?_
      by_cases hj : j = p
      · simp [hj]
      · simp [hj]
    rwa [e1]
  have h' : Team (lower (x p).2 x) col e := Service.team_shift h _
  have S' : Serve col (lower (x p).2 x) (lower (x p).2 x) (Ξ - (x p).2) := serve_shift _ S
  have non' : ∀ f, Foll n (x f).1 → Service.OffRow col (lower (x p).2 x) (Ξ - (x p).2) f := fun f hf => ⟨hf, fun h1 => none f hf (by
    rw [rowOf_shift] at h1
    have h1 : (x f).2 - (x p).2 = _ := h1
    linarith)⟩
  obtain ⟨r, hrf, hro, -⟩ := h.served_ne hl.1 p
  have up : ∀ {f s}, lower (x p).2 x p = onWay b' (Ξ - (x p).2) (signalFor col (lower (x p).2 x) b' (Ξ - (x p).2) f) s →
      x p = onWay b' Ξ (signalFor col x b' Ξ f) s := fun h1 => by
    rw [Service.way_lower] at h1
    exact Service.lower_inj h1
  rcases Service.leader_look (i := p) h' S' hQ (sub_self _) ⟨r, non' r hrf⟩ hl ht with
    ⟨ht, ⟨g, hg⟩ | hno⟩ | ⟨f, hf, ho, s, s0, s1, ex, ⟨ht, -, -⟩ | ⟨-, -, hr⟩⟩
  · have ex := up (s := 1) (by rw [onWay_one]; exact hg.2.2.2.2)
    refine ⟨g, hg.1, hg.2.1, 1, 1, zero_le_one, le_rfl, one_pos, le_rfl, ex, ?_⟩
    rw [← ex, hz, ht]
    unfold partWay lower
    exact Prod.ext (by simp) (by simp)
  · exact absurd hro (hno r (non' r hrf))
  · have ex := up ex
    have et : ((t.1, t.2 + (x p).2) : ℝ × ℝ) = onWay b' Ξ (signalFor col x b' Ξ f) 1 := by
      rw [ht, onWay_one, Service.signal_shift]
      exact Prod.ext rfl (sub_add_cancel _ _)
    have ez : z = onWay b' Ξ (signalFor col x b' Ξ f) (s + β * (1 - s)) := by
      rw [hz, et]
      conv_lhs => rw [ex]
      exact mix_onWay _ _ _ _ _ _
    refine ⟨f, hf, ho, s, s + β * (1 - s), s0, s1, ?_, by nlinarith, ex, ez⟩
    have h0 : 0 ≤ s + β * (1 - s) := by nlinarith
    refine lt_of_le_of_ne h0 fun h1 => ?_
    have hs0 : s = 0 := by nlinarith
    rcases hd with rfl | hd
    · linarith
    · have : z = x p := by rw [ez, ← h1, ← hs0]; exact ex.symm
      rw [this] at hd
      unfold Service.sqDist at hd
      nlinarith
  · exact absurd hr (non' f hf).2

/-- **A leader that sees a service in which no follower waits on `Ξ`** does not go out.  If a follower of its half is off its
row, the leader holds its signal. -/
theorem goes_in (h : Team x col e) (hl : Leads x b p) (S : Serve col x (Function.update x p z) Ξ)
    (none : ∀ f, Foll n (x f).1 → (x f).2 ≠ Ξ) : Inward b (x p).1 z.1 ∧
      ∀ i, Foll n (x i).1 → Own b (x i).1 → (x i).2 ≠ rowOf col Ξ i → x p = signalFor col x b Ξ i ∧ z = x p := by
  have held : ∀ i, Foll n (x i).1 → Own b (x i).1 → (x i).2 ≠ rowOf col Ξ i → x p = signalFor col x b Ξ i := by
    intro i hi ho hr
    rcases (S.foll i hi).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, b₁, l₁, hl₁, ho₁, h1, -⟩
    · exact absurd h1 (none i hi)
    · exact absurd h1 hr
    · obtain rfl := own_unique hl.1 hl₁.1 (h.onCol hi) ho ho₁
      obtain rfl := h.lead_one hl hl₁
      exact h1
  obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, c1, c2⟩ := S.lead b p hl
  rw [Function.update_self] at e2
  have le : s' ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 := held f hf ho (c1 hlt)
    have := (h.signal_inj hl.1 hf ho hf ho s0 s1 (e1.symm.trans h1)).1
    linarith
  refine ⟨?_, fun i hi hoi hr => ⟨held i hi hoi hr, ?_⟩⟩
  · unfold Inward
    rw [e2]
    conv_rhs => rw [e1]
    unfold onWay
    simp only
    have : (b + s' * ((signalFor col x b Ξ f).1 - b) - b) * ((b + s * ((signalFor col x b Ξ f).1 - b) - b) -
        (b + s' * ((signalFor col x b Ξ f).1 - b) - b)) = s' * (s - s') * ((signalFor col x b Ξ f).1 - b) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg s0' (sub_nonneg.2 le)) (sq_nonneg _)
  · obtain ⟨rfl, rfl⟩ := h.signal_inj hl.1 hf ho hi hoi s0 s1 (e1.symm.trans (held i hi hoi hr))
    have : s' = 1 := by
      by_contra hne
      exact hr (c2 (lt_of_le_of_ne s1' hne))
    rw [e2, this, ← e1]

/-- **Among three followers of a service**, one waits on `Ξ` or is on its row. -/
theorem one_good (h : Team x col e) (ho : ¬ Odd n) (S : Serve col x x Ξ) {E : Finset (Fin n)} (hE : 3 ≤ E.card)
    (hf : ∀ g ∈ E, Foll n (x g).1) : ∃ g ∈ E, (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g := by
  by_contra hno
  push Not at hno
  have sg : ∀ g ∈ E, ∃ b l, Leads x b l ∧ Own b (x g).1 ∧ x l = signalFor col x b Ξ g := fun g hg => by
    rcases (S.foll g (hf g hg)).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, b₁, l₁, hl₁, ho₁, h1, -⟩
    · exact absurd h1 (hno g hg).1
    · exact absurd h1 (hno g hg).2
    · exact ⟨b₁, l₁, hl₁, ho₁, h1⟩
  have same : ∀ {b l l' g g'}, g ∈ E → g' ∈ E → Leads x b l → Leads x b l' → Own b (x g).1 → Own b (x g').1 →
      x l = signalFor col x b Ξ g → x l' = signalFor col x b Ξ g' → g = g' := by
    intro b l l' g g' hg hg' hl hl' o o' e1 e2
    obtain rfl := h.lead_one hl hl'
    exact (h.signal_inj hl.1 (hf g hg) o (hf g' hg') o' zero_le_one le_rfl (by rw [onWay_one, ← e1, e2])).2
  obtain ⟨g₁, h1⟩ : E.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨g₂, h2, g₃, h3, h23⟩ := Finset.one_lt_card.1 (show 1 < (E.erase g₁).card by
    have := Finset.pred_card_le_card_erase (s := E) (a := g₁); omega)
  rw [Finset.mem_erase] at h2 h3
  obtain ⟨b₁, l₁, a1, o1, e1⟩ := sg g₁ h1
  obtain ⟨b₂, l₂, a2, o2, e2⟩ := sg g₂ h2.2
  obtain ⟨b₃, l₃, a3, o3, e3⟩ := sg g₃ h3.2
  have two : b₁ = b₂ ∨ b₂ = b₃ ∨ b₁ = b₃ := by
    rcases (base_even ho).1 a1.1 with r1 | r1 <;> rcases (base_even ho).1 a2.1 with r2 | r2 <;>
      rcases (base_even ho).1 a3.1 with r3 | r3 <;> rw [r1, r2, r3] <;> simp
  rcases two with rfl | rfl | rfl
  · exact h2.1 (same h1 h2.2 a1 a2 o1 o2 e1 e2).symm
  · exact h23 (same h2.2 h3.2 a2 a3 o2 o3 e2 e3)
  · exact h3.1 (same h1 h3.2 a1 a3 o1 o3 e1 e3).symm

end one

/-! ## A stretch in which no signal is obeyed -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **A stretch in which no signal is obeyed**, with the two leaders named: every leader that looks sees a service or a final
phase, in any order.  Last signals are allowed. -/
structure Hush (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) ∨ SeesFinal r α c t p
  hush : NoSignal r α c s T

/-- **The followers are flat** from time `t₀` to `T`: each is within `1/4` of the row of the colour `a` under one `X`, and three
or more followers, none of them the caller of a leader, are exactly on the rows of their true colours. -/
structure Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ)
    (a : Fin w.1.n → Fin w.1.m) (E : Finset (Fin w.1.n)) (t₀ T : ℕ) : Prop where
  near : ∀ t, t₀ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c 0 g).1 →
    |(plc r α c t g).2 + rk (palette w.1.col) (a g) + 1 / 2 - X| ≤ 1 / 4
  pal : ∀ g, a g ∈ palette w.1.col
  card : 3 ≤ E.card
  mem : ∀ g ∈ E, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g
  exact : ∀ t, t₀ ≤ t → t ≤ T → ∀ g ∈ E, lev w.1.col (plc r α c t) g = X
  hue : (∀ g, a g = w.1.col g) ∨ ∃ i, Inner w.1.n (plc r α c 0 i).1 ∧ a i ≠ w.1.col i

namespace Hush

variable (B : Hush r α c e b b' l l' s T)

include B

theorem mono {s' T' : ℕ} (h1 : s ≤ s') (h2 : T' ≤ T) : Hush r α c e b b' l l' s' T' :=
  ⟨B.duo, B.n8, fun t a1 a2 => B.near t (h1.trans a1) (a2.trans h2), fun t a1 a2 => B.quiet t (h1.trans a1) (a2.trans h2),
    fun t a1 a2 => B.view t (h1.trans a1) (by omega), fun u a1 a2 => B.hush u (h1.trans a1) (by omega)⟩

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨B.duo.n5, fun j => ?_, B.duo.two, w.2.2.2⟩
  rcases B.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (B.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

theorem inn {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c t g).1) :
    Inner w.1.n (plc r α c 0 g).1 :=
  B.duo.inner 0 (t := t) fun _ hb hw => (B.team h1 h2).not_foll ⟨hb, hw⟩ hg

/-- A leader is a leader at all times. -/
theorem lead {t : ℕ} (t' : ℕ) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) : Leads (plc r α c t') β p := by
  rcases B.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact B.duo.lead t'
  · exact B.duo.lead' t'

theorem signal {t : ℕ} (t' : ℕ) {β Ξ : ℝ} {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1) :
    signalFor w.1.col (plc r α c t) β Ξ g = signalFor w.1.col (plc r α c t') β Ξ g := by
  unfold signalFor
  rw [B.duo.column t hg, B.duo.column t' hg]

/-- **What no signal gives after two epochs**: three followers that are not extreme do not move any more, and all final
phases and all *Looks* that move a follower have one `Ξ`. -/
theorem core {s₁ s₂ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (hT : s₂ ≤ T) :
    ∃ (N M : Finset (Fin w.1.n)) (Fix : ℝ → Prop), w.1.n ≤ N.card + 4 ∧
      (∀ g ∈ N, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g) ∧ (∀ g ∈ M, g ∈ N) ∧ 3 ≤ M.card ∧
      (∀ g ∈ M, ∀ t, s₂ ≤ t → t ≤ T → plc r α c t g = plc r α c s₂ g) ∧ (∀ Ξ Ξ', Fix Ξ → Fix Ξ' → Ξ = Ξ') ∧
      (∀ t, s₂ ≤ t → t ≤ T → ∀ β p a Ξ, Leads (plc r α c t) β p →
        InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ → Fix Ξ) ∧
      ∀ t, s₂ ≤ t → t < T → ∀ g a Ξ, Inner w.1.n (plc r α c 0 g).1 → Moves r α c t g → ReadAt r α c b b' l l' t g Ξ a →
        Fix Ξ ∧ ∀ g' ∈ M, g' ≠ g ∧ lev w.1.col (plc r α c t) g' = Ξ := by
  have D := B.duo
  have hn := B.n8
  have hB := B.hush
  have e1 := E₁.1
  have e2 := E₂.1
  obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
  have hK : ∀ g ∈ N, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g := fun g hg => (hNK g).1 hg
  obtain ⟨f, hf⟩ : ∃ f, ∀ u g, s₁ ≤ u → u < T → g ∈ N → Moves r α c u g → g = f := by
    by_cases h : ∃ u g, s₁ ≤ u ∧ u < T ∧ g ∈ N ∧ Moves r α c u g
    · obtain ⟨u, f, h1, h2, h3, h4⟩ := h
      refine ⟨f, fun v g k1 k2 k3 k4 => ?_⟩
      rcases Nat.le_total u v with h5 | h5
      · exact (SevenSeenInside.same_all D hB E₁ (by omega) hK (v - u) u h1 (by omega) f h3 g k3 h4
          (by rwa [show u + (v - u) = v by omega])).symm
      · exact SevenSeenInside.same_all D hB E₁ (by omega) hK (u - v) v k1 (by omega) g k3 f h3 k4
          (by rwa [show v + (u - v) = u by omega])
    · exact ⟨l, fun u g h1 h2 h3 h4 => absurd ⟨u, g, h1, h2, h3, h4⟩ h⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N.erase f := ⟨_, rfl⟩
  have hM3 : 3 ≤ M.card := by
    have := Finset.pred_card_le_card_erase (s := N) (a := f)
    rw [hM]; omega
  have mM : ∀ {g}, g ∈ M → g ∈ N ∧ g ≠ f := fun hg => by
    rw [hM, Finset.mem_erase] at hg; exact hg.symm
  have no : ∀ {g}, g ∈ M → ∀ u, s₁ ≤ u → u < T → ¬ Moves r α c u g := fun hg u h6 h7 h8 =>
    (mM hg).2 (hf u _ h6 h7 (mM hg).1 h8)
  have frozen : ∀ g ∈ M, ∀ t, s₂ ≤ t → t ≤ T → plc r α c t g = plc r α c s₂ g := by
    intro g hg t h1 h2
    obtain ⟨a, d, h3, h4, h5, hl, -⟩ := E₂.2 g
    rw [(SevenSeenInside.stuck D hl (by omega : a < t) fun u h6 h7 => no hg u (by omega) (by omega)).1,
      (SevenSeenInside.stuck D hl (by omega : a < s₂) fun u h6 h7 => no hg u (by omega) (by omega)).1]
  obtain ⟨g₁, hg₁⟩ : M.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨g₂, hg₂, g₃, hg₃, h23⟩ := Finset.one_lt_card.1 (show 1 < (M.erase g₁).card by
    have := Finset.pred_card_le_card_erase (s := M) (a := g₁); omega)
  rw [Finset.mem_erase] at hg₂ hg₃
  obtain ⟨h12, hg₂⟩ := hg₂
  obtain ⟨h13, hg₃⟩ := hg₃
  have same : ∀ {g}, g ∈ M → ∀ t, s₂ ≤ t → t ≤ T → lev w.1.col (plc r α c t) g = lev w.1.col (plc r α c s₂) g :=
    fun hg t h1 h2 => by unfold lev; rw [frozen _ hg t h1 h2]
  refine ⟨N, M, fun Ξ => ∀ g ∈ M, ∀ g' ∈ M, g ≠ g' → lev w.1.col (plc r α c s₂) g = Ξ ∨ lev w.1.col (plc r α c s₂) g' = Ξ,
    hN, hK, fun g hg => (mM hg).1, hM3, frozen, fun Ξ Ξ' h h' => ?_, fun t h1 h2 β p a Ξ' hp h g hg g' hg' hne => ?_,
    fun t h1 h2 g₀ a Ξ' h0 hm R => ?_⟩
  · rcases h g₂ hg₂ g₁ hg₁ h12 with a1 | a1 <;> rcases h g₃ hg₃ g₁ hg₁ h13 with a2 | a2 <;>
      rcases h g₂ hg₂ g₃ hg₃ h23 with a3 | a3 <;> rcases h' g₂ hg₂ g₁ hg₁ h12 with b1 | b1 <;>
      rcases h' g₃ hg₃ g₁ hg₁ h13 with b2 | b2 <;> rcases h' g₂ hg₂ g₃ hg₃ h23 with b3 | b3 <;> linarith
  · have := SevenSeenInside.one_off D hp h (hK g (mM hg).1).1 (hK g' (mM hg').1).1 (hK g (mM hg).1).2 (hK g' (mM hg').1).2 hne
    rwa [same hg t h1 h2, same hg' t h1 h2] at this
  · have ex : ∀ g ∈ M, g ≠ g₀ ∧ lev w.1.col (plc r α c t) g = Ξ' := fun g hg => by
      have hne : g ≠ g₀ := fun h => no hg t (by omega) h2 (h ▸ hm)
      exact ⟨hne, R.exact (hK g (mM hg).1).1 hne (SevenSeenInside.ne_lead D h0).1 (SevenSeenInside.ne_lead D h0).2
        (hK g (mM hg).1).2⟩
    refine ⟨fun g hg g' _ _ => .inl ?_, ex⟩
    rw [← same hg t h1 h2.le]; exact (ex g hg).2

/-- **One window for ever**: if all *Looks* that move a follower read `X`, a follower that is within `1/4` of the row of a colour,
its own or not, stays there. -/
theorem window {s₂ s₃ t₀ : ℕ} {X : ℝ} (E₃ : r.Epoch s₂ s₃) (h₀ : s₃ ≤ t₀)
    (rd : ∀ u, s₂ ≤ u → u < T → ∀ g, Inner w.1.n (plc r α c 0 g).1 → Moves r α c u g → ∃ a, ReadAt r α c b b' l l' u g X a)
    {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1) {k : ℕ} (n₀ : |(plc r α c t₀ g).2 + k + 1 / 2 - X| ≤ 1 / 4) :
    ∀ t, t₀ ≤ t → t ≤ T → |(plc r α c t g).2 + k + 1 / 2 - X| ≤ 1 / 4 ∧ |(tgt r α c t g).2 + k + 1 / 2 - X| ≤ 1 / 4 := by
  have D := B.duo
  have e3 := E₃.1
  have win : ∀ {j : ℕ} {y z : ℝ}, |y + k + 1 / 2 - X| ≤ 1 / 4 → |y + j + 1 / 2 - X| ≤ 1 / 4 → |z + j + 1 / 2 - X| ≤ 1 / 4 →
      |z + k + 1 / 2 - X| ≤ 1 / 4 := fun h h' h'' => by
    rwa [SevenSeenInside.same_row h h']
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hT
    refine ⟨n₀, ?_⟩
    rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s₂ ≤ t₀ by omega) with h | ⟨u, h5, h6, h7, h8⟩
    · obtain ⟨a, d', k1, k2, k3, hk, -⟩ := E₃.2 g
      obtain ⟨j1, j2⟩ := SevenSeenInside.stuck D hk (by omega : a < t₀) fun u h5 h6 => h u (by omega) h6
      rw [j2, ← j1]; exact n₀
    · obtain ⟨a, R⟩ := rd u h5 (by omega) g hg h7
      obtain ⟨j1, j2⟩ := SevenNoSink.after D h7 h6 h8
      exact win n₀ (R.way hg j1) (R.way hg j2)
  | succ t ht ih =>
    intro hT'
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | hk
    · refine ⟨?_, by rw [x2]; exact i2⟩
      have x3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [x1]; rfl
      rw [x3]
      obtain ⟨i1, i1'⟩ := abs_le.1 i1
      obtain ⟨i2, i2'⟩ := abs_le.1 i2
      rw [abs_le]
      constructor <;> nlinarith
    · have hk : r.Looks t g := hk.1
      have y1 : plc r α c (t + 1) = plc r α c t := (D.look hk).2.1
      rw [y1]
      refine ⟨i1, ?_⟩
      by_cases hm : Moves r α c t g
      · obtain ⟨a, R⟩ := rd t (by omega) (by omega) g hg hm
        exact win i1 (R.way hg Set.left_mem_uIcc) (R.way hg Set.right_mem_uIcc)
      · have : tgt r α c (t + 1) g = plc r α c t g := by
          by_contra h'; exact hm ⟨hk, h'⟩
        rw [this]; exact i1

/-- **A final view or a last signal makes the followers flat** for the rest of the stretch, if it comes after three epochs. -/
theorem flat {s₁ s₂ s₃ t₀ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (h₀ : s₃ ≤ t₀) (hT : t₀ < T)
    (hf : (∃ β p, Leads (plc r α c t₀) β p ∧ SeesFinal r α c t₀ p) ∨ ∃ g, LastSignal r α c t₀ g) :
    ∃ X a E, Flat r α c b b' l l' X a E t₀ T := by
  have D := B.duo
  have hn := B.n8
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  obtain ⟨N, M, Fix, hN, hK, hMN, hM, frozen, uniq, view, read⟩ := B.core E₁ E₂ (by omega)
  have rd : ∀ {X}, Fix X → ∀ u, s₂ ≤ u → u < T → ∀ g, Inner w.1.n (plc r α c 0 g).1 → Moves r α c u g →
      ∃ a, ReadAt r α c b b' l l' u g X a := by
    intro X hX u h1 h2 g hg hm
    obtain ⟨Ξ, a, R⟩ := SevenSeenInside.read_any D B.hush (by omega) h2 hg hm
    obtain rfl := uniq _ _ (read u h1 h2 g a Ξ hg hm R).1 hX
    exact ⟨a, R⟩
  rcases hf with ⟨β, p, hp, a₀, -, X, hF⟩ | ⟨i, hfi, hm, -⟩
  · -- a final view
    have hX := view t₀ (by omega) hT.le β p a₀ X hp hF
    have ne : ∀ {g}, Inner w.1.n (plc r α c 0 g).1 → g ≠ p := fun hg e' => D.inner t₀ hg β hp.1 (e' ▸ hp.2)
    have near₀ : ∀ g, Inner w.1.n (plc r α c 0 g).1 →
        |(plc r α c t₀ g).2 + rk (palette w.1.col) (w.1.col g) + 1 / 2 - X| ≤ 1 / 4 := fun g hg =>
      SevenSeenInside.final_near hF (D.inner t₀ hg) (ne hg)
    have inv := fun {g} (hg : Inner w.1.n (plc r α c 0 g).1) => B.window E₃ h₀ (rd hX) hg (near₀ g hg)
    have wrong : ∀ {g a y}, ¬ Key r α c b b' l l' g → ∀ u, ReadAt r α c b b' l l' u g X a →
        |y + rk (palette w.1.col) (w.1.col g) + 1 / 2 - X| ≤ 1 / 4 → |y + rk (palette w.1.col) a + 1 / 2 - X| ≤ 1 / 4 → False := by
      intro g a y hk u R h h'
      have := R.false_colour hk
      rw [SevenSeenInside.same_row h h', sub_self, abs_zero] at this
      linarith
    have rest : ∀ g ∈ N, ∀ u, s₂ ≤ u → u < T → ¬ Moves r α c u g := by
      intro g hg u h5 h6 h7
      have hi := (hK g hg).1
      rcases Nat.lt_or_ge u t₀ with h8 | h8
      · rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s₂ ≤ t₀ by omega) with h | ⟨v, k1, k2, k3, k4⟩
        · exact h u h5 h8 h7
        · obtain ⟨a, R⟩ := rd hX v k1 (by omega) g hi k3
          exact wrong (hK g hg).2 v R (near₀ g hi) (R.way hi (SevenNoSink.after D k3 k2 k4).1)
      · obtain ⟨a, R⟩ := rd hX u h5 h6 g hi h7
        exact wrong (hK g hg).2 u R (inv hi u h8 h6.le).1 (R.way hi Set.left_mem_uIcc)
    refine ⟨X, w.1.col, N.filter fun g => lev w.1.col (plc r α c t₀) g = X, fun t h1 h2 g hg => (inv hg t h1 h2).1,
      mem_palette _, ?_, fun g hg => hK g (Finset.mem_filter.1 hg).1, fun t h1 h2 g hg => ?_, .inl fun _ => rfl⟩
    · have one : (N.filter fun g => ¬ lev w.1.col (plc r α c t₀) g = X).card ≤ 1 := by
        refine Finset.card_le_one.2 fun g hg g' hg' => ?_
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hg
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hg'
        by_contra hne
        exact (SevenSeenInside.one_off D hp hF (hK g a1).1 (hK g' b1).1 (hK g a1).2 (hK g' b1).2 hne).elim a2 b2
      have := Finset.card_filter_add_card_filter_not (s := N) fun g => lev w.1.col (plc r α c t₀) g = X
      omega
    · obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
      obtain ⟨a, d', k1, k2, k3, hk, -⟩ := E₃.2 g
      have st := fun t (h7 : a < t) (h8 : t ≤ T) => (SevenSeenInside.stuck D hk h7 fun u h9 h10 => rest g hg u (by omega) (by omega)).1
      unfold lev at hl ⊢
      rw [st t (by omega) h2, ← st t₀ (by omega) hT.le]; exact hl
  · -- a last signal
    have hi := B.inn (by omega) hT.le hfi
    obtain ⟨X, a₀, R⟩ := SevenSeenInside.read_any D B.hush (by omega) hT hi hm
    obtain ⟨hX, ex⟩ := read t₀ (by omega) hT i a₀ X hi hm R
    refine ⟨X, Function.update w.1.col i a₀, M, fun t h1 h2 g hg => (B.window E₃ h₀ (rd hX) hg (R.near g hg) t h1 h2).1,
      fun g => ?_, hM, fun g hg => hK g (hMN g hg), fun t h1 h2 g hg => ?_, ?_⟩
    · by_cases h : g = i
      · subst h; rw [Function.update_self]; exact R.mem
      · rw [Function.update_of_ne h]; exact mem_palette _ g
    · rw [← (ex g hg).2]
      unfold lev
      rw [frozen g hg t (by omega) h2, frozen g hg t₀ (by omega) hT.le]
    · by_cases h : a₀ = w.1.col i
      · refine .inl fun g => ?_
        rw [h, Function.update_eq_self]
      · exact .inr ⟨i, hi, by rwa [Function.update_self]⟩

variable {X : ℝ} {a : Fin w.1.n → Fin w.1.m} {E : Finset (Fin w.1.n)} {t₀ : ℕ}

omit B in
/-- A row is a half-integer below `X`, so nobody is near the sum of two rows. -/
theorem no_sum {i j k : ℕ} {Y y : ℝ} (h : |y + i + 1 / 2 - X| ≤ 1 / 4) (h1 : y = Y - (j + 1 / 2)) (h2 : Y + k + 1 / 2 = X) : False := by
  have e1 : y + i + 1 / 2 - X = ((i : ℤ) - j - k : ℤ) - 1 / 2 := by push_cast; linarith
  rw [e1] at h
  obtain ⟨a1, a2⟩ := abs_le.1 h
  rcases le_or_gt ((i : ℤ) - j - k) 0 with h3 | h3
  · have : (((i : ℤ) - j - k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h3
    linarith
  · have : (1 : ℝ) ≤ (((i : ℤ) - j - k : ℤ) : ℝ) := by exact_mod_cast h3
    linarith

variable (F : Flat r α c b b' l l' X a E t₀ T) (hs : s ≤ t₀)

include F

/-- Every final phase that a leader sees has the `Ξ` of the flat state. -/
theorem final_xi {t : ℕ} (h1 : t₀ ≤ t) (h2 : t ≤ T) {β Ξ : ℝ} {p : Fin w.1.n} {a' : Fin w.1.m} (hp : Leads (plc r α c t) β p)
    (h : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Ξ) : Ξ = X := by
  have := F.card
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < E.card by omega)
  have e1 := F.exact t h1 h2 g hg
  have e2 := F.exact t h1 h2 g' hg'
  rcases SevenSeenInside.one_off B.duo hp h (F.mem g hg).1 (F.mem g' hg').1 (F.mem g hg).2 (F.mem g' hg').2 hne with h | h
  · exact h.symm.trans e1
  · exact h.symm.trans e2

include hs

/-- In a final phase with a leader `q` off its base column all followers are on their rows, and `q` is near `X`. -/
theorem final_off {t : ℕ} (h1 : t₀ ≤ t) (h2 : t ≤ T) {β γ : ℝ} {p q : Fin w.1.n} (hp : Leads (plc r α c t) β p)
    (h : SeesFinal r α c t p) (hq : Leads (plc r α c t) γ q) (hx : (plc r α c t q).1 ≠ γ) :
    (∀ g, Inner w.1.n (plc r α c 0 g).1 → lev w.1.col (plc r α c t) g = X) ∧ X - 1 / 3 < (plc r α c t q).2 := by
  obtain ⟨a', -, Ξ, hI⟩ := h
  have ht := B.team (hs.trans h1) h2
  obtain rfl := B.final_xi F h1 h2 hp hI
  obtain ⟨h3, f, hf, ho, σ, s0, s1, e1⟩ := SevenSeenOver.off_ray hI (fun f hf e' => ht.not_foll hp (e' ▸ hf)) hq hx
  refine ⟨fun g hg => ?_, ?_⟩
  · have := h3 g (B.duo.inner t hg).foll
    rw [← SevenSeenOver.lev_gap] at this
    linarith
  · rw [e1]; exact (ray_band ht hq.1 hf ho s0 s1).2

omit F hs in
/-- A *Look* of a leader that sees no final phase. -/
theorem service {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hno : ¬ SeesFinal r α c t p) : ∃ a' Y, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Y ∧
      Serve w.1.col (plc r α c t) (plc r α c t) Y ∧ Ord w.1.col (plc r α c t) (plc r α c t) Y ∧
      Serve w.1.col (plc r α c t) (Function.update (plc r α c t) p (tgt r α c (t + 1) p)) Y := by
  obtain ⟨a', Y, hI⟩ := (B.view t h1 h2 β p hp hl).resolve_right hno
  have ht := B.team h1 h2.le
  obtain ⟨S, O⟩ := SevenSeenService.serve_of ht hp hI
  exact ⟨a', Y, hI, S, O, (SevenSeenService.lead_look ht hp (B.duo.look hl).2.2 hI hno).1⟩

omit B F hs in
theorem serve_le {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {Y : ℝ} (S : Serve col x y Y) {f : Fin n}
    (hf : Foll n (x f).1) : (x f).2 ≤ Y := by
  rcases (S.foll f hf).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
  · exact h.le
  · have := rowOf_le col Y f
    linarith
  · exact h

/-- **The two kinds of a service** after a flat state: under `X` itself, or low, and then nobody is on its row. -/
theorem kinds {t : ℕ} (h1 : t₀ ≤ t) (h2 : t ≤ T) {Y : ℝ} (S : Serve w.1.col (plc r α c t) (plc r α c t) Y) :
    Y = X ∨ (Y + 3 / 2 ≤ X ∧ (∃ g ∈ E, (plc r α c t g).2 = Y) ∧
      ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≠ rowOf w.1.col Y f) := by
  have ht := B.team (hs.trans h1) h2
  obtain ⟨g, hg, h | h⟩ := one_good ht B.duo.even S F.card fun g hg => (B.duo.inner t (F.mem g hg).1).foll
  · right
    have e1 := F.exact t h1 h2 g hg
    unfold lev at e1
    have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    refine ⟨by linarith, ⟨g, hg, h⟩, fun f hf hr => ?_⟩
    exact no_sum (F.near t h1 h2 f (B.inn (hs.trans h1) h2 hf)) hr (by rw [← h]; exact e1)
  · left
    have e1 := F.exact t h1 h2 g hg
    unfold lev at e1
    unfold rowOf row at h
    linarith

omit hs B in
/-- Nobody waits on `X`. -/
theorem no_top {t : ℕ} (h1 : t₀ ≤ t) (h2 : t ≤ T) {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1) :
    (plc r α c t f).2 ≠ X := fun h => by
  have := (abs_le.1 (F.near t h1 h2 f hf)).2
  have k1 : (1 : ℝ) ≤ rk (palette w.1.col) (a f) := by exact_mod_cast rk_pos (F.pal f)
  linarith

/-- **When only services are left**: a leader is off its base column, and low or beside a follower that is off its row. -/
theorem busy_of {v : ℕ} (hv : t₀ ≤ v) {γ : ℝ} {q : Fin w.1.n} (hq : Leads (plc r α c t₀) γ q)
    (h : ∀ u, v ≤ u → u ≤ T → (plc r α c u q).1 ≠ γ ∧ ((plc r α c u q).2 ≤ X - 1 / 3 ∨
      ∃ i, Inner w.1.n (plc r α c 0 i).1 ∧ lev w.1.col (plc r α c u) i ≠ X)) : Busy r α c e b b' l l' v T := by
  refine ⟨B.duo, by have := B.n8; omega, fun t h1 h2 => B.near t (by omega) h2, fun t h1 h2 => B.quiet t (by omega) h2, fun t h1 h2 β p hp hl => ?_,
    fun t h1 h2 g hg => (h t h1 h2.le).1 (hg.2.2 γ q (B.lead t hq))⟩
  have hno : ¬ SeesFinal r α c t p := fun hF => by
    obtain ⟨k1, k2⟩ := h t h1 h2.le
    obtain ⟨k3, k4⟩ := B.final_off F hs (hv.trans h1) h2.le hp hF (B.lead t hq) k1
    rcases k2 with k2 | ⟨i, hi, k2⟩
    · linarith
    · exact k2 (k3 i hi)
  exact ⟨(B.view t (by omega) h2 β p hp hl).resolve_right hno, hno⟩

/-- **A low service**: the leader goes out, and one epoch later only services are left. -/
theorem low_busy {t m v : ℕ} (h1 : t₀ ≤ t) (h2 : t < m) (hE : r.Epoch m v) (hv : v ≤ T) {β Y : ℝ} {p : Fin w.1.n}
    {a' : Fin w.1.m} (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Y) (hY : Y ≠ X) :
    Busy r α c e b b' l l' v T := by
  have D := B.duo
  have mv := hE.1
  have low : ∀ u, t₀ ≤ u → u ≤ T → ∀ Y', Serve w.1.col (plc r α c u) (plc r α c u) Y' → Y' ≠ X → Y' + 3 / 2 ≤ X ∧
      (∃ g ∈ E, (plc r α c u g).2 = Y') ∧ ∀ f, Foll w.1.n (plc r α c u f).1 → (plc r α c u f).2 ≠ rowOf w.1.col Y' f :=
    fun u k1 k2 Y' S h => (B.kinds F hs k1 k2 S).resolve_left h
  have flat : ∀ {u g}, t₀ ≤ u → u ≤ T → g ∈ E → (plc r α c u g).2 = (plc r α c t g).2 := fun {u g} k1 k2 hg => by
    have := (F.exact u k1 k2 g hg).trans (F.exact t h1 (by omega) g hg).symm
    unfold lev at this
    linarith
  have ht := B.team (hs.trans h1) (show t ≤ T by omega)
  obtain ⟨S, O⟩ := SevenSeenService.serve_of ht hp hI
  obtain ⟨hYX, ⟨g, hg, eg⟩, none⟩ := low t h1 (by omega) Y S hY
  -- one *Look* that sees a low service
  have out : ∀ u, t₀ ≤ u → u < T → r.Looks u p → Serve w.1.col (plc r α c u) (plc r α c u) Y →
      Ord w.1.col (plc r α c u) (plc r α c u) Y → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ Own β (plc r α c 0 f).1 ∧ ∃ σ σ' : ℝ,
        0 ≤ σ ∧ σ ≤ 1 ∧ 0 < σ' ∧ σ' ≤ 1 ∧ plc r α c (u + 1) p = onWay β Y (signalFor w.1.col (plc r α c 0) β Y f) σ ∧
          tgt r α c (u + 1) p = onWay β Y (signalFor w.1.col (plc r α c 0) β Y f) σ' := by
    intro u k1 k2 hl S O
    obtain ⟨q1, q2⟩ := B.quiet u (hs.trans k1) k2.le
    obtain ⟨-, x2, hT⟩ := D.look hl
    obtain ⟨f, hf, ho, σ, σ', s0, s1, s0', s1', e1, e2⟩ := goes_out (B.team (hs.trans k1) k2.le) D.step_pos (B.lead u hp) hT q1 q2 S O
      (low u k1 k2.le Y S hY).2.2
    have hi := B.inn (hs.trans k1) k2.le hf
    rw [B.signal 0 hi] at e1 e2
    exact ⟨f, hi, by rwa [D.column u hi] at ho, σ, σ', s0, s1, s0', s1', by rw [x2]; exact e1, e2⟩
  have J : ∀ u, t + 1 ≤ u → u ≤ T → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ Own β (plc r α c 0 f).1 ∧ ∃ σ σ' : ℝ,
      0 ≤ σ ∧ σ ≤ 1 ∧ 0 < σ' ∧ σ' ≤ 1 ∧ plc r α c u p = onWay β Y (signalFor w.1.col (plc r α c 0) β Y f) σ ∧
        tgt r α c u p = onWay β Y (signalFor w.1.col (plc r α c 0) β Y f) σ' := by
    refine SevenSeenService.Sys.run (out t h1 (by omega) hl S O) fun u k1 k2 ⟨f, hi, ho, σ, σ', s0, s1, s0', s1', e1, e2⟩ => ?_
    have k0 : t₀ ≤ u := by omega
    have hu := B.team (hs.trans k0) k2.le
    have hif := D.inner u hi
    rcases D.one u p with ⟨θ, b0, b1, x1, x2⟩ | ⟨hl', x1, x2, -⟩
    · refine ⟨f, hi, ho, σ + θ * (σ' - σ), σ', by nlinarith, by nlinarith, s0', s1', ?_, by rw [x2, e2]⟩
      rw [x1, e1, e2]; exact mix_onWay _ _ _ _ _ _
    -- the leader looks at a point of the low ray
    have ho' : Own β (plc r α c u f).1 := by rwa [D.column u hi]
    have band : ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 → (onWay β Y (signalFor w.1.col (plc r α c 0) β Y f) σ).2 ≤ Y := fun s0 s1 => by
      rw [B.signal (t := 0) u hi]; exact (ray_band hu hp.1 hif.foll ho' s0 s1).1
    have ep := x1.symm.trans e2
    have hx : (plc r α c u p).1 ≠ β := by
      rw [ep, B.signal (t := 0) u hi]
      exact ray_off hu hp.1 hif.foll ho' s0'.ne'
    have hh : (plc r α c u p).2 ≤ Y := by rw [ep]; exact band s0'.le s1'
    have hno' : ¬ SeesFinal r α c u p := fun hF => by
      have := (B.final_off F hs k0 k2.le (B.lead u hp) hF (B.lead u hp) hx).2
      linarith
    obtain ⟨a₂, Y', hI', S', O', -⟩ := B.service (hs.trans k0) k2 (B.lead u hp) hl' hno'
    have hY' : Y' ≠ X := by
      rintro rfl
      obtain ⟨f', hf', ho'', σ₁, -, t0, t1, -, -, e3, -⟩ := S'.lead β p (B.lead u hp)
      have := (ray_band (Ξ := Y') hu hp.1 hf' ho'' t0 t1).2
      rw [← e3] at this
      linarith
    obtain ⟨-, ⟨g', hg', eg'⟩, -⟩ := low u k0 k2.le Y' S' hY'
    obtain rfl : Y' = Y := by
      refine le_antisymm ?_ ?_
      · rw [← eg', flat k0 k2.le hg']
        exact serve_le S (D.inner t (F.mem g' hg').1).foll
      · rw [← eg, ← flat k0 k2.le hg]
        exact serve_le S' (D.inner u (F.mem g hg).1).foll
    exact out u k0 k2 hl' S' O'
  -- one epoch later the leader is off its base column
  have off : ∀ u, v ≤ u → u ≤ T → (plc r α c u p).1 ≠ β := by
    refine SevenSeenOver.settle (P := fun u => (plc r α c u p).1 ≠ β) hE p hv fun u k1 k2 hP => ?_
    obtain ⟨f, hi, ho, σ, σ', s0, s1, s0', s1', e1, e2⟩ := J u (by omega) k2.le
    have hu := B.team (show s ≤ u by omega) k2.le
    have hif := D.inner u hi
    have ho' : Own β (plc r α c u f).1 := by rwa [D.column u hi]
    show (plc r α c (u + 1) p).1 ≠ β
    by_cases hl' : r.Looks u p
    · obtain ⟨x1, x2, -⟩ := D.look hl'
      rw [x2, ← x1, e2, B.signal (t := 0) u hi]
      exact ray_off hu hp.1 hif.foll ho' s0'.ne'
    · obtain ⟨θ, b0, b1, x1, x2⟩ := (D.one u p).resolve_right fun h => hl' h.1
      have hP := hP.resolve_right hl'
      have hσ : 0 < σ := lt_of_le_of_ne s0 fun h0 => hP (by rw [e1, ← h0, onWay_zero])
      have hσ' : 0 < σ + θ * (σ' - σ) := by
        rcases b1.eq_or_lt with rfl | b1
        · linarith
        · nlinarith [mul_nonneg b0 s0'.le, mul_pos (sub_pos.2 b1) hσ]
      rw [x1, e1, e2, mix_onWay, B.signal (t := 0) u hi]
      exact ray_off hu hp.1 hif.foll ho' hσ'.ne'
  refine B.busy_of F hs (by omega) (B.lead t₀ hp) fun u k1 k2 => ⟨off u k1 k2, .inl ?_⟩
  obtain ⟨f, hi, ho, σ, σ', s0, s1, s0', s1', e1, e2⟩ := J u (by omega) k2
  have hu := B.team (show s ≤ u by omega) k2
  have := (ray_band (Ξ := Y) hu hp.1 (D.inner u hi).foll (by rwa [D.column u hi]) s0 s1).1
  rw [e1, B.signal (t := 0) u hi]
  linarith

/-- **Without low services no leader goes out**: one epoch later the target of each leader is between its base column and its
place. -/
theorem inward {t₁ : ℕ} (E₁ : r.Epoch t₀ t₁) (hT : t₁ ≤ T)
    (hX : ∀ t, t₀ ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → ¬ SeesFinal r α c t p → ∀ a' Y,
      InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Y → Y = X) {β : ℝ} {q : Fin w.1.n}
    (hq : Leads (plc r α c t₀) β q) :
    ∀ u, t₁ ≤ u → u ≤ T → Inward β (plc r α c u q).1 (tgt r α c u q).1 := by
  have D := B.duo
  refine SevenSeenOver.settle (P := fun u => Inward β (plc r α c u q).1 (tgt r α c u q).1) E₁ q hT fun t k1 k2 hP => ?_
  have hqt := B.lead t hq
  have ht := B.team (hs.trans k1) k2.le
  show Inward β (plc r α c (t + 1) q).1 (tgt r α c (t + 1) q).1
  by_cases hl : r.Looks t q
  · obtain ⟨-, x2, hT'⟩ := D.look hl
    rw [x2]
    by_cases hF : SeesFinal r α c t q
    · obtain ⟨a', ha', Ξ, hI⟩ := hF
      obtain rfl := B.final_xi F k1 k2.le hqt hI
      obtain ⟨q1, q2⟩ := B.quiet t (hs.trans k1) k2.le
      have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
        obtain ⟨g, hg⟩ : E.Nonempty := by rw [← Finset.card_pos]; have := F.card; omega
        exact ⟨g, (D.inner t (F.mem g hg).1).foll, by rw [← SevenSeenOver.lev_gap, F.exact t k1 k2.le g hg, sub_self]⟩
      obtain ⟨zt, θ, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go ht D.even hqt hT' q2 q1
        (fun β p hp => (B.near t (hs.trans k1) k2.le β p hp).2) ha' hI hex
      have base : zt.1 = β := by
        rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      have e1 : (tgt r α c (t + 1) q).1 - β = (1 - θ) * ((plc r α c t q).1 - β) := by
        rw [hz]; unfold partWay; simp only; rw [base]; ring
      unfold Inward
      rw [e1]
      have : (1 - θ) * ((plc r α c t q).1 - β) * ((plc r α c t q).1 - β - (1 - θ) * ((plc r α c t q).1 - β)) =
          (1 - θ) * θ * ((plc r α c t q).1 - β) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 b1) b0) (sq_nonneg _)
    · obtain ⟨a', Y, hI, -, -, S⟩ := B.service (hs.trans k1) k2 hqt hl hF
      obtain rfl := hX t k1 k2 β q hqt hl hF a' Y hI
      exact (goes_in ht hqt S fun f hf => no_top F k1 k2.le (B.inn (hs.trans k1) k2.le hf)).1
  · obtain ⟨θ, b0, b1, x1, x2⟩ := (D.one t q).resolve_right fun h => hl h.1
    rw [x1, x2]
    exact (hP.resolve_right hl).move b1

/-- **A held signal**: the leader `q` looks, sees no final phase, and a follower `i` of its half is off its row, and stays off
it as long as `q` is off its base column.  Then `q` holds the signal for `i` for ever, and only services are left. -/
theorem hold_busy {u₀ : ℕ} (h1 : t₀ ≤ u₀) (h2 : u₀ < T)
    (hX : ∀ t, t₀ ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → ¬ SeesFinal r α c t p → ∀ a' Y,
      InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Y → Y = X) {β : ℝ} {q i : Fin w.1.n}
    (hq : Leads (plc r α c t₀) β q) (hl : r.Looks u₀ q) (hno : ¬ SeesFinal r α c u₀ q) (hi : Inner w.1.n (plc r α c 0 i).1)
    (ho : Own β (plc r α c 0 i).1)
    (hoff : ∀ u, u₀ ≤ u → u ≤ T → (∀ v, u₀ < v → v < u → (plc r α c v q).1 ≠ β) → lev w.1.col (plc r α c u) i ≠ X) :
    Busy r α c e b b' l l' (u₀ + 1) T := by
  have D := B.duo
  -- one *Look* that sees a service
  have look : ∀ u, t₀ ≤ u → u < T → r.Looks u q → ¬ SeesFinal r α c u q → lev w.1.col (plc r α c u) i ≠ X →
      plc r α c u q = signalFor w.1.col (plc r α c 0) β X i ∧ tgt r α c (u + 1) q = plc r α c u q := by
    intro u k1 k2 hl hno hlev
    have hqu := B.lead u hq
    have ht := B.team (hs.trans k1) k2.le
    obtain ⟨a', Y, hI, -, -, S⟩ := B.service (hs.trans k1) k2 hqu hl hno
    obtain rfl := hX u k1 k2 β q hqu hl hno a' Y hI
    rw [B.signal (t := 0) u hi]
    refine (goes_in ht hqu S fun f hf => no_top F k1 k2.le (B.inn (hs.trans k1) k2.le hf)).2 i (D.inner u hi).foll
      (by rwa [D.column u hi]) fun hr => hlev ?_
    unfold lev
    unfold rowOf row at hr
    linarith
  have off : (signalFor w.1.col (plc r α c 0) β X i).1 ≠ β := by
    have ht := B.team hs (h1.trans h2.le)
    rw [B.signal (t := 0) t₀ hi, ← onWay_one β X (signalFor w.1.col (plc r α c t₀) β X i)]
    exact ray_off ht hq.1 (D.inner t₀ hi).foll (by rwa [D.column t₀ hi]) one_ne_zero
  have P : ∀ u, u₀ + 1 ≤ u → u ≤ T → (∀ v, u₀ < v → v ≤ u → plc r α c v q = signalFor w.1.col (plc r α c 0) β X i) ∧
      tgt r α c u q = signalFor w.1.col (plc r α c 0) β X i := by
    refine SevenSeenService.Sys.run ?_ fun u k1 k2 ⟨hP, hP'⟩ => ?_
    · obtain ⟨e1, e2⟩ := look u₀ h1 h2 hl hno (hoff u₀ le_rfl h2.le fun v a1 a2 => absurd a1 (by omega))
      refine ⟨fun v a1 a2 => ?_, e2.trans e1⟩
      obtain rfl : v = u₀ + 1 := by omega
      rw [(D.look hl).2.1]; exact e1
    · have hpu := hP u (by omega) le_rfl
      have next : plc r α c (u + 1) q = signalFor w.1.col (plc r α c 0) β X i ∧
          tgt r α c (u + 1) q = signalFor w.1.col (plc r α c 0) β X i := by
        by_cases hl' : r.Looks u q
        · have hlev := hoff u (by omega) k2.le fun v a1 a2 => by rw [hP v a1 a2.le]; exact off
          have hno' : ¬ SeesFinal r α c u q := fun hF =>
            hlev ((B.final_off F hs (by omega) k2.le (B.lead u hq) hF (B.lead u hq) (by rw [hpu]; exact off)).1 i hi)
          obtain ⟨e1, e2⟩ := look u (by omega) k2 hl' hno' hlev
          exact ⟨by rw [(D.look hl').2.1]; exact e1, e2.trans e1⟩
        · obtain ⟨θ, -, -, x1, x2⟩ := (D.one u q).resolve_right fun h => hl' h.1
          exact ⟨by rw [x1, hpu, hP']; exact mix_self _ _, by rw [x2, hP']⟩
      refine ⟨fun v a1 a2 => ?_, next.2⟩
      rcases a2.lt_or_eq with a2 | rfl
      · exact hP v a1 (by omega)
      · exact next.1
  refine B.busy_of F hs (by omega) hq fun u k1 k2 => ?_
  obtain ⟨hP, -⟩ := P u k1 k2
  exact ⟨by rw [hP u (by omega) le_rfl]; exact off, .inr ⟨i, hi, hoff u (by omega) k2 fun v a1 a2 => by
    rw [hP v a1 a2.le]; exact off⟩⟩

/-- **After a flat state, without low services**: three epochs later only services are left, or only final phases. -/
theorem same_xi {t₁ t₂ t₃ : ℕ} (E₁ : r.Epoch t₀ t₁) (E₂ : r.Epoch t₁ t₂) (E₃ : r.Epoch t₂ t₃) (hT : t₃ ≤ T)
    (hX : ∀ t, t₀ ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → ¬ SeesFinal r α c t p → ∀ a' Y,
      InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Y → Y = X) :
    (∃ v ≤ t₃, Busy r α c e b b' l l' v T) ∨
      ∀ t, t₃ ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → SeesFinal r α c t p := by
  have D := B.duo
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  rcases F.hue with hue | ⟨i, hi, hne⟩
  swap
  · -- a follower beside the row of another colour: no view is final
    left
    have hrk : rk (palette w.1.col) (a i) ≠ rk (palette w.1.col) (w.1.col i) := fun h =>
      hne (rk_eq_of_mem (F.pal i) (mem_palette _ i) h)
    have hlev : ∀ u, t₀ ≤ u → u ≤ T → ¬ |lev w.1.col (plc r α c u) i - X| ≤ 1 / 4 := fun u k1 k2 h =>
      hrk (SevenSeenInside.same_row (F.near u k1 k2 i hi) h)
    obtain ⟨β, q, hq, ho⟩ : ∃ β q, Leads (plc r α c t₀) β q ∧ Own β (plc r α c 0 i).1 := by
      by_cases ho : Own b (plc r α c 0 i).1
      · exact ⟨b, l, D.lead t₀, ho⟩
      · refine ⟨b', l', D.lead' t₀, ?_⟩
        by_contra ho'
        exact D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 ho ho')
    obtain ⟨u₀, k1, k2, hl⟩ := SevenSeenService.Sys.look_in E₁ q
    refine ⟨u₀ + 1, by omega, B.hold_busy F hs k1 (by omega) hX hq hl (fun hF => ?_) hi ho fun u a1 a2 _ h => ?_⟩
    · obtain ⟨a', -, Ξ, hI⟩ := hF
      obtain rfl := B.final_xi F k1 (by omega) (B.lead u₀ hq) hI
      exact hlev u₀ k1 (by omega) (SevenSeenInside.final_near hI (D.inner u₀ hi) fun e' =>
        D.inner u₀ hi β hq.1 (e' ▸ (B.lead u₀ hq).2))
    · exact hlev u (by omega) a2 (by rw [h, sub_self, abs_zero]; norm_num)
  by_cases hx : ∃ t, t₃ ≤ t ∧ t < T ∧ ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ SeesFinal r α c t p
  swap
  · push Not at hx
    exact .inr hx
  left
  obtain ⟨t, k1, k2, γ, p, hp, hl, hno⟩ := hx
  have k0 : t₀ ≤ t := by omega
  have ht := B.team (hs.trans k0) k2.le
  obtain ⟨a', Y, hI, S, O, -⟩ := B.service (hs.trans k0) k2 hp hl hno
  obtain rfl := hX t k0 k2 γ p hp hl hno a' Y hI
  -- a follower is off its row, and its leader is on the signal point
  obtain ⟨i, hf, hr⟩ : ∃ i, Foll w.1.n (plc r α c t i).1 ∧ (plc r α c t i).2 ≠ rowOf w.1.col Y i := by
    by_contra h
    push Not at h
    refine hno ⟨w.1.col p, mem_palette _ p, Y, ?_⟩
    refine final_of_rows ht hp ?_ h
    have e1 : seenBy w.1.col (plc r α c t) p (w.1.col p) = Finset.univ.image fun j => (plc r α c t j, w.1.col j) := by
      refine Finset.image_congr fun j _ => ?_
      by_cases hj : j = p
      · simp [hj]
      · simp [hj]
    rw [e1]
    exact orderly_inService S O
  have hi := B.inn (hs.trans k0) k2.le hf
  obtain ⟨β, q, hqt, hot, hsig⟩ : ∃ β q, Leads (plc r α c t) β q ∧ Own β (plc r α c t i).1 ∧
      plc r α c t q = signalFor w.1.col (plc r α c t) β Y i := by
    rcases (S.foll i hf).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, q, h3, h4, h5, -⟩
    · exact absurd h (no_top F k0 k2.le hi)
    · exact absurd h hr
    · exact ⟨β, q, h3, h4, h5⟩
  have hq := B.lead t₀ hqt
  have ho : Own β (plc r α c 0 i).1 := by rwa [D.column t hi] at hot
  have hoff : (plc r α c t q).1 ≠ β := by
    rw [hsig, ← onWay_one β Y (signalFor w.1.col (plc r α c t) β Y i)]
    exact ray_off ht hqt.1 hf hot one_ne_zero
  have inw := B.inward F hs E₁ (by omega) hX hq
  -- so `q` was off its base column since `t₁`
  have away : ∀ u, t₁ ≤ u → u ≤ t → (plc r α c u q).1 ≠ β := by
    intro u a1 a2 h0
    refine hoff (SevenSeenService.Sys.run (P := fun v => (plc r α c v q).1 = β) h0 (fun v c1 c2 hv => ?_) t a2 le_rfl)
    show (plc r α c (v + 1) q).1 = β
    have hz := (inw v (by omega) (by omega)).base hv
    rcases D.one v q with ⟨θ, -, -, x1, -⟩ | ⟨-, -, x2, -⟩
    · rw [x1]; unfold partWay; simp only; rw [hz, hv]; ring
    · rw [x2]; exact hv
  have still : ∀ u, t₁ ≤ u → u < T → (plc r α c u q).1 ≠ β → ¬ Moves r α c u i := fun u a1 a2 h hm =>
    h (B.hush u (by omega) a2 i (D.inner u hi) hm β q (B.lead u hq))
  obtain ⟨d, d1, d2, hd⟩ := SevenSeenService.Sys.look_in E₂ i
  have rest : ∀ u, d < u → u ≤ T → (∀ v, d ≤ v → v < u → (plc r α c v q).1 ≠ β) → plc r α c u i = plc r α c d i :=
    fun u a1 a2 h => (SevenSeenInside.stuck D hd a1 fun v c1 c2 => still v (by omega) (by omega) (h v c1 c2)).1
  have hlev : lev w.1.col (plc r α c d) i ≠ Y := fun h => hr (by
    have := rest t (by omega) k2.le fun v c1 c2 => away v (by omega) c2.le
    unfold lev at h
    rw [this]
    unfold rowOf row
    linarith)
  obtain ⟨u₀, c1, c2, hl₀⟩ := SevenSeenService.Sys.look_in E₃ q
  have lv : ∀ u, d < u → u ≤ T → (∀ v, d ≤ v → v < u → (plc r α c v q).1 ≠ β) → lev w.1.col (plc r α c u) i ≠ Y :=
    fun u a1 a2 h => by
      have := rest u a1 a2 h
      unfold lev at hlev ⊢
      rwa [this]
  refine ⟨u₀ + 1, by omega, B.hold_busy F hs (by omega) (by omega) hX hq hl₀ (fun hF => ?_) hi ho fun u a1 a2 h =>
    lv u (by omega) a2 fun v m1 m2 => ?_⟩
  · exact lv u₀ (by omega) (by omega) (fun v m1 m2 => away v (by omega) (by omega))
      ((B.final_off F hs (by omega) (by omega) (B.lead u₀ hq) hF (B.lead u₀ hq) (away u₀ (by omega) (by omega))).1 i hi)
  · rcases Nat.lt_or_ge u₀ v with h3 | h3
    · exact h v h3 m2
    · exact away v (by omega) (by omega)

omit F hs in
/-- **One stretch without signals** (`4 + 25 + 3 + K + 26` epochs): it holds a clean state, or every leader that looks in the part
of `K` epochs sees a final phase. -/
theorem ends {m₀ m₁ m₂ m₃ : ℕ} {K : ℕ} (E₀ : r.EpochsBetween 4 s m₀) (E₁ : r.EpochsBetween 25 m₀ m₁)
    (E₂ : r.EpochsBetween 3 m₁ m₂) (E₃ : r.EpochsBetween K m₂ m₃) (hK : 25 ≤ K) (E₄ : r.EpochsBetween 26 m₃ T) :
    (∃ t ≤ T, Clean α c (r.posAt t) (aimAt r t) w.1.col) ∨
      ∀ t, m₂ ≤ t → t < m₃ → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → SeesFinal r α c t p := by
  have a0 := epochs_le E₀
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  have a3 := epochs_le E₃
  have a4 := epochs_le E₄
  by_cases hf : ∃ t, m₀ ≤ t ∧ t < m₁ ∧ ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ SeesFinal r α c t p) ∨
      ∃ g, LastSignal r α c t g)
  swap
  · -- nothing but services in the first part
    push Not at hf
    have H : Busy r α c e b b' l l' m₀ m₁ := by
      refine ⟨B.duo, by have := B.n8; omega, fun t h1 h2 => B.near t (by omega) (by omega),
        fun t h1 h2 => B.quiet t (by omega) (by omega), fun t h1 h2 β p hp hl => ?_, fun t h1 h2 => (hf t h1 h2).2⟩
      have hno := (hf t h1 h2).1 β p hp hl
      exact ⟨(B.view t (by omega) (by omega) β p hp hl).resolve_right hno, hno⟩
    obtain ⟨t, h1, h2⟩ := H.clean le_rfl E₁
    exact .inl ⟨t, by omega, h2⟩
  obtain ⟨t₀, h1, h2, hf⟩ := hf
  obtain ⟨u₁, G₁, E₀, -⟩ := SevenSeenService.Sys.split_epoch E₀
  obtain ⟨u₂, G₂, E₀, -⟩ := SevenSeenService.Sys.split_epoch E₀
  obtain ⟨u₃, G₃, E₀, l3⟩ := SevenSeenService.Sys.split_epoch E₀
  obtain ⟨X, a, E, F₀⟩ := B.flat G₁ G₂ G₃ (l3.trans h1) (by omega)
    (hf.imp (fun ⟨β, p, h1, _, h3⟩ => ⟨β, p, h1, h3⟩) id)
  have F : Flat r α c b b' l l' X a E m₁ T := ⟨fun t k1 k2 => F₀.near t (by omega) k2, F₀.pal, F₀.card, F₀.mem,
    fun t k1 k2 => F₀.exact t (by omega) k2, F₀.hue⟩
  have hs : s ≤ m₁ := by omega
  obtain ⟨v, V₁, V₂, l4⟩ := SevenSeenService.Sys.split_epoch E₄
  by_cases hX : ∀ t, m₁ ≤ t → t < m₃ → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → ¬ SeesFinal r α c t p → ∀ a' Y,
      InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Y → Y = X
  swap
  · push Not at hX
    obtain ⟨t, k1, k2, β, p, hp, hl, -, a', Y, hI, hY⟩ := hX
    obtain ⟨u, h3, h4⟩ := (B.low_busy F hs k1 k2 V₁ l4 hp hl hI hY).clean le_rfl V₂
    exact .inl ⟨u, h3, h4⟩
  obtain ⟨v₁, W₁, W, -⟩ := SevenSeenService.Sys.split_epoch E₂
  obtain ⟨v₂, W₂, W, -⟩ := SevenSeenService.Sys.split_epoch W
  obtain ⟨v₃, W₃, W, l5⟩ := SevenSeenService.Sys.split_epoch W
  have F' : Flat r α c b b' l l' X a E m₁ m₃ := ⟨fun t k1 k2 => F.near t k1 (by omega), F.pal, F.card, F.mem,
    fun t k1 k2 => F.exact t k1 (by omega), F.hue⟩
  rcases (B.mono le_rfl a4).same_xi F' hs W₁ W₂ W₃ (by omega) hX with ⟨v, hv, H⟩ | h
  · have H' : Busy r α c e b b' l l' m₂ m₃ := ⟨H.duo, H.n6, fun t k1 k2 => H.near t (by omega) k2,
      fun t k1 k2 => H.quiet t (by omega) k2, fun t k1 k2 => H.view t (by omega) k2, fun t k1 k2 => H.sign t (by omega) k2⟩
    obtain ⟨u, h3, h4⟩ := H'.clean le_rfl (epochs_fewer E₃ hK)
    exact .inl ⟨u, h3.trans a4, h4⟩
  · exact .inr fun t k1 k2 => h t (by omega) k2

end Hush

end runs

/-- **`SevenSeen.InsideEnds` for even `n ≥ 8` and stretches in which no signal is obeyed**: if the stretch has `102 · size` epochs, the start is
over at some time up to its end.  Services, final phases and last signals may come in any order. -/
theorem over_of_noSignal {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hE : r.EpochsBetween (102 * SevenStartEnds.size δ w.1) s T) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hN : NoSignal r α c s T) : ∃ u ≤ T, Over r α c u := by
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨e, b, b', l, l', D, h3, h4, h5⟩ := SevenSeenService.stretch hδ hr (by omega) ho h2 hF hS hI
  have B : Hush r α c e b b' l l' s T := ⟨D, hn, h3, h4, h5, hN⟩
  obtain ⟨m₀, E₀, hE⟩ := epochs_add 4 (b := 25 + (3 + (43 * SevenStartEnds.size δ w.1 + 26))) (epochs_fewer hE (by omega))
  obtain ⟨m₁, E₁, hE⟩ := epochs_add 25 hE
  obtain ⟨m₂, E₂, hE⟩ := epochs_add 3 hE
  obtain ⟨m₃, E₃, E₄⟩ := epochs_add (43 * SevenStartEnds.size δ w.1) hE
  have a0 := epochs_le E₀
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  have a4 := epochs_le E₄
  rcases B.ends E₀ E₁ E₂ E₃ (by omega) E₄ with ⟨t, h, hC⟩ | hV
  · exact ⟨t, h, .inl hC⟩
  · obtain ⟨u, h, hO⟩ := SevenSeenService.over_of_final hδ hn ho h2 hr hF E₃ (fun l t h1 h3 => hS l t (by omega) (by omega))
      (fun t h1 h3 => hI t (by omega) (by omega)) hV
    exact ⟨u, h.trans a4, hO⟩

/-- **What is left for even `n ≥ 8`** (OPEN, not proved here): a long stretch with the hypotheses of `SevenSeen.InsideEnds` has a
time at which the start is over, or a part of `102 · size` epochs in which no signal is obeyed. -/
def SignalsPause : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    (∃ u ≤ T, Over r α c u) ∨ ∃ s' T', s ≤ s' ∧ T' ≤ T ∧ r.EpochsBetween (102 * SevenStartEnds.size δ w.1) s' T' ∧
      NoSignal r α c s' T'

/-- **`SevenSeen.InsideEnds` for even `n ≥ 8`, if signals pause.**  The hypothesis `SignalsPause` is open; it is equivalent to
the conclusion, which is its first alternative, so this theorem only says what is left and is no progress by itself. -/
theorem over_of_pause (hP : SignalsPause) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∃ u ≤ T, Over r α c u := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, fun δ hδ w hn ho h2 r hr α c hF s T hE hSI => ?_⟩
  rcases hC δ hδ w hn ho h2 r hr α c hF s T hE hSI with h | ⟨s', T', h1, h3, hE', hN⟩
  · exact h
  · obtain ⟨u, hu, hO⟩ := over_of_noSignal hδ hn ho h2 hr hF hE' (fun l t a1 a2 => hSI.1 l t (h1.trans a1) (by omega))
      (fun t a1 a2 => hSI.2 t (h1.trans a1) (a2.trans h3)) hN
    exact ⟨u, hu.trans h3, hO⟩

end SevenServiceFirst

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
