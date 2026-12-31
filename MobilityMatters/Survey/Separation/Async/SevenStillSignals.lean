module

public import MobilityMatters.Survey.Separation.Async.SevenApartTwo
public import MobilityMatters.Survey.Separation.Async.SevenLateClear

@[expose] public section

/-!
# Seventh revision for `separation/async`: after a last signal no signal is obeyed, if signals are held and
ranks are read rightly.  Even `n ≥ 8`

Hub task 7260, which continues 7247 (`Async/SevenHeldService.lean`, item 1 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

**`LateStill` is neither proved nor refuted; it stays OPEN.**  Item (1) of the task is proved: if every signal of the stretch is held and
every last signal is read under the own rank of its reader, then, from three epochs on, no leader leaves its base column after a last
signal, so every later signal is a last signal too (`Still.stays`).  Items (2) and (3), without the hypothesis on the ranks, are left.

| source | Lean | status |
|---|---|---|
| ours: from `C` epochs on, every signal given while a leader is off its base column is right | `SevenLateSignals.LateRight` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, every right signal is held until the follower is on its row | `SevenHeldSignals.LateHeld` | **OPEN**, STATED ONLY there; a hypothesis here |
| ours: from `C` epochs on, every last signal is read under the own rank of its reader | `SevenStillSignals.LateOwn` | **OPEN**, STATED ONLY; a hypothesis here |
| ours: the same for the closest follower of a half only | `SevenLateClear.LateRank` | **OPEN**, STATED ONLY there; follows from `LateOwn` (`lateRank_of_own`) |
| p. 188, LAST SIGNAL: at a last signal all levels differ by at most `1/2`, those of two colours by at most `1/4` | `SevenStillSignals.Still.two_close` | PROVED (CONDITIONAL: `Still`) |
| ours: two followers that obey only last signals after a last signal stay `Near` | `SevenStillSignals.Still.pair_from` | PROVED (CONDITIONAL: `Still`) |
| ours: no leader leaves for a service that it saw before the last signal | `SevenStillSignals.EarlyLeg.no_early` | PROVED (CONDITIONAL: `Still`, a field of `EarlyLeg`) |
| ours: item (1), after a last signal both leaders stay on their base columns | `SevenStillSignals.Still.stays` | PROVED (CONDITIONAL: `Still`; three epochs after the start) |
| ours: late in a stretch, a leader off its base column after a last signal needs an earlier last signal read under a foreign rank | `SevenStillSignals.foreign_before` | PROVED (CONDITIONAL: `LateHeld`, open) |
| ours: `SevenHeldService.LateStill` | `SevenStillSignals.lateStill_of` | PROVED (CONDITIONAL: `LateHeld` and `LateOwn`, both open) |
| ours: `SevenHeldService.LateStill` | `SevenStillSignals.lateStill_of_right` | PROVED (CONDITIONAL: `LateRight` and `LateOwn`, both open) |
| ours: the conclusion of `SevenSeen.InsideEnds`, even `n ≥ 8` | `SevenStillSignals.over_of_own` | PROVED (CONDITIONAL: `LateRight` and `LateOwn`, both open) |

The hypothesis `Still` is about the stretch from `s` to `T`; it is not proved to hold in a run:

* `SevenHeldSignals.Field`: even `n ≥ 8`, two colours, both leaders near their bases and not outside, no waiting state and no homecoming,
  every view of a leader a service or a final phase;
* `SevenHeldService.AllHeld`: every signal that moves a follower while a leader is off its base column is right, and it is held;
* `SevenLateClear.OwnRank` for every last signal of the stretch.

## Why

The **level** of a follower is `lv g = height + below g`: it is `Ξ` if `g` is on its row under `Ξ`, and at least `Ξ + 3/2` if `g` is on `Ξ`.

1. **Pairs.**  At a last signal all levels are close (`two_close`).  Followers that wait, or are on their way from last signals, move by at
   most `1/2`.  So on a stretch with a last signal and no other signal two levels differ by at most `1`, and by at most `3/4` if the
   colours differ (`Near`).  Hence, if one follower is on `Y`, no other is on its row under `Y`, and none of another colour is on `Y`
   (`near_top`).
2. Let `t` be the last signal, `l` the first leader that leaves its base column after `t`, and `v` its last *Look* before; it saw a service
   under `Y` (`leaves`).  **If `v ≥ t`**, both leaders are on their base columns at the time `v`, so every follower is on `Y` or on its row;
   by 1 all are on `Y` with one colour, but `l` saw two colours.
3. **If `v < t`**, let `t₀` be the first last signal from `v` on (`EarlyLeg`).  The half of `l` only waits until `t₀`, so it is on `Y` with one
   colour and its levels are at least `Y + 1` (`flat`).
4. **Nothing moves between `v` and `t₀`** (`no_moves`).  A signal to the other half is read under `Y` or under some `Ξ ≥ Y + 1` (`kinds`).
   One under `Y`, or one that is pending at the time `v`, is held, so its follower ends with a level of at most `Y + 1/3`, too low
   at `t₀` (`no_low`).  One under `Ξ ≥ Y + 1` needs the other leader `l'` near the height `Ξ`; but while `l'` is off its base column it is
   at most at the height `Y + 1/2`, like all followers of its half.
5. So at the time `v` one follower of a second colour is between `Y` and its row, with `l'` at its signal point.  Until `t₀` it does not get to
   its row, so `l'` does not turn home (`no_early`); but at `t₀`, a last signal, `l'` is on its base column.  A contradiction.

## What is left (a flat list)

1. `LateOwn`: item (2) of the task.  By `foreign_before` nothing else is missing for `LateStill` under `LateHeld`: the first signal
   after a late last signal comes after a last signal read under a foreign rank.  `LateRank` (task 7261) is the part of it about the
   closest followers; the proof above uses the ranks of all readers.
2. `LateRight`.  With `LateOwn` it gives the conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8`.
3. `LateStill` itself, without hypotheses: item (3) of the task.

## Search: evidence, not a proof

Run before the proof: the program of task 7254 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with counters for the
rank read in each last signal and for legs and signals after a last signal.  Two rounds, about 18 CPU-minutes in all.

* **Starts from idle robots**, leaders on or beside their bases, `(n, colours) = (8, 2), (8, 3)`, and the start of task 7160 with its
  neighbours, `(8, 2)`; **planted starts** with old targets of leaders, `(8, 2), (8, 3), (10, 3)`.  45 CPU-seconds each.
* Last signals of the epochs from the second on: 164725 from idle starts, 177927 from planted ones.  After them no leg, no signal, and
  none of them read under a foreign rank.  **In the first epoch** early targets of leaders and foreign ranks do occur, some of them
  from idle starts, after an unsound view; so `LateOwn` needs its lateness, and the zeros after it are evidence only.
* **In the first epoch the statement fails from planted states**: a last signal obeyed while a leader has a planted target off its
  base column is followed by signals, up to five epochs later.  In the runs that were traced no *Look* gave that target.  So "after any
  last signal" is false for such states, and only the lateness of the last signal helps.  This does not refute `LateStill`.
* Control: the program finds the homecoming of task 7160 for `n = 6`, 51 times.  **Limits**: random, not exhaustive; it is not shown
  that a run from a frame reaches the planted states.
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

namespace SevenStillSignals

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (last_look LeadReads LateRight half_three)
open SevenLastThenSignal (last_such)
open SevenHeldSignals (Field Gives HeldUntil LateHeld field_of sigA_ne)
open SevenHeldService (over_of_right AllHeld OnSignal LateStill way_on foll_at abs_at signal_of rest_or column_clear event_clear look_view below_ge
  one_point point_off half_or tgt_col)
open SevenApartTwo (Takes takes_of drift one_way Old start_view)
open SevenLateClear (LastReads OwnRank LateRank lateHeld_of_rank)

/-! ## One *Look*: the rank that the reader of a last signal takes for its own -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ β : ℝ} {z : ℝ × ℝ}

/-- Three numbers that are not `0`: two have the same sign. -/
theorem three_signs {φ : Fin n → ℝ} {E : Finset (Fin n)} (hE : 3 ≤ E.card) (ne : ∀ g ∈ E, φ g ≠ 0)
    (side : ∀ g ∈ E, ∀ g' ∈ E, g ≠ g' → ¬ ((0 < φ g ∧ 0 < φ g') ∨ (φ g < 0 ∧ φ g' < 0))) : False := by
  obtain ⟨g₁, g₂, g₃, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 (show 2 < E.card by omega)
  have s12 := side _ h1 _ h2 h12
  have s13 := side _ h1 _ h3 h13
  have s23 := side _ h2 _ h3 h23
  rcases lt_or_gt_of_ne (ne _ h1) with a | a <;> rcases lt_or_gt_of_ne (ne _ h2) with b | b
  · exact s12 (.inr ⟨a, b⟩)
  · rcases lt_or_gt_of_ne (ne _ h3) with c | c
    · exact s13 (.inr ⟨a, c⟩)
    · exact s23 (.inl ⟨b, c⟩)
  · rcases lt_or_gt_of_ne (ne _ h3) with c | c
    · exact s23 (.inr ⟨b, c⟩)
    · exact s13 (.inl ⟨a, c⟩)
  · exact s12 (.inl ⟨a, b⟩)

/-- **Every last signal is of the kind `Takes`, and among three other followers of one half one is exactly on its row** under the same
`Ξ`: only the closest follower of the calling colour on each side is off its row. -/
theorem takes_right (h : Team x col e) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β)
    (ho : ¬ Odd n) (hβ : Base n β) {E : Finset (Fin n)} (hE : 3 ≤ E.card)
    (hEf : ∀ g ∈ E, Foll n (x g).1 ∧ Own β (x g).1 ∧ g ≠ i) :
    ∃ Ξ k, Takes col x i z Ξ k ∧ ∃ g, Foll n (x g).1 ∧ g ≠ i ∧ (x g).2 = Ξ - below col g := by
  obtain ⟨Q, σ, β', t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β')
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho, -, -⟩, -, -, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have e1 := hon b l ⟨hb, wide_of_near hn⟩
    obtain ⟨s, a, d, hs, ha, -, -, -, F⟩ := sig_form hb (h.onCol hi) ho hi k1 k2
    have e2 : (x l).1 = b + s * a := congrArg Prod.fst (hs1.trans (F Ξ))
    rcases hs with rfl | rfl <;> linarith
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have mi : (((x i).1, (0 : ℝ)), k) ∈ insert (((x i).1, (0 : ℝ)), k) Q := Finset.mem_insert_self _ _
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert (((x i).1, (0 : ℝ)), k) Q := fun {g} hg =>
    Finset.mem_insert_of_mem (hQ.mem hg)
  obtain ⟨R, hRd⟩ : ∃ R, R = row Ξ (rk (palette col) k) := ⟨_, rfl⟩
  have hR' : R = Ξ - (rk (palette col) k + 1 / 2) := hRd
  have oi : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) = 0 - R := by rw [hRd]; rfl
  have og : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = (x g).2 - (Ξ + (x i).2 - below col g) := fun g => by
    unfold off row below; simp only; ring
  have ex : ∃ g, Foll n (x g).1 ∧ g ≠ i ∧ (x g).2 = Ξ + (x i).2 - below col g := by
    by_contra hno
    push Not at hno
    refine three_signs (φ := fun g => (x g).2 - (Ξ + (x i).2 - below col g)) hE (fun g hg => ?_) fun g hg g' hg' hne h1 => ?_
    · obtain ⟨a1, -, a3⟩ := hEf g hg
      exact sub_ne_zero.2 (hno g a1 a3)
    · obtain ⟨a1, a2, a3⟩ := hEf g hg
      obtain ⟨c1, c2, c3⟩ := hEf g' hg'
      refine hne (h.foll_inj a1 c1 (SevenLiftedSignals.same_side ho hβ hR.1 (mem a3) (mem c3) a1 c1 (h.onCol a1) (h.onCol c1) a2 c2 ?_))
      rw [og, og]; exact h1
  have ho := (hR.1.1.2.1 _ mi hi).1
  rw [oi, abs_le] at ho
  have ez : z.2 = (x i).2 + β' * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have goal : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → t.2 = R + θ → (∀ g, Foll n (x g).1 → g ≠ i → col g ≠ k →
      off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0) →
      ∃ Ξ k, Takes col x i z Ξ k ∧ ∃ g, Foll n (x g).1 ∧ g ≠ i ∧ (x g).2 = Ξ - below col g := by
    intro θ t1 t2 ht hex
    have b1' := sub_nonneg.2 b1
    refine ⟨Ξ + (x i).2, rk (palette col) k, ⟨rk_pos hk, rk_le _ _, fun g hg hgi => ?_, fun g hg hgi hne => ?_, ?_, ?_⟩, ex⟩
    · rw [← og]; exact (hR.1.1.2.1 _ (mem hgi) hg).1
    · have := hex g hg hgi fun e' => hne (by rw [e'])
      rw [og] at this; linarith
    · rw [abs_le]; constructor <;> linarith [ho.1, ho.2]
    · rw [ez, ht, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
        mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
  unfold Reply at hRep
  rw [← hRd] at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ht stay
  · refine goal (-(1 / 4)) le_rfl (by norm_num) (by rw [ht]; ring) fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne)
  · exact goal (1 / 4) (by norm_num) le_rfl (by rw [ht]) fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne)
  · exact absurd ht stay
  · refine goal 0 (by norm_num) (by norm_num) (by rw [ht, add_zero]) fun g hg hgi hne => ?_
    by_contra hx
    refine hne (hR.1.2 _ (mem hgi) _ mi hg hi hx fun h0 => stay ?_)
    rw [oi] at h0
    rw [ht, show R = 0 by linarith]

/-- **The two readings agree**: if one other follower is exactly on its row in the reading of `Takes`, and `LastReads` holds with the
own rank of `i`, then `Takes` holds with the own rank. -/
theorem takes_own {Ξ Ξ' : ℝ} {k : ℕ} (K : Takes col x i z Ξ k) (hg : ∃ g, Foll n (x g).1 ∧ g ≠ i ∧ (x g).2 = Ξ - below col g)
    (L : LastReads col x i z Ξ' (rk (palette col) (col i))) : Takes col x i z Ξ (rk (palette col) (col i)) := by
  obtain ⟨g, g1, g2, g3⟩ := hg
  have h1 := L.near g g1 g2
  rw [row_at, g3] at h1
  have h2 := L.own
  have h3 := K.own
  unfold row at h2
  have : rk (palette col) (col i) = k := by
    rw [abs_le] at h1 h2 h3
    have a1 : (rk (palette col) (col i) : ℝ) < k + 1 := by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have a2 : (k : ℝ) < rk (palette col) (col i) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have a1 : rk (palette col) (col i) < k + 1 := by exact_mod_cast a1
    have a2 : k < rk (palette col) (col i) + 1 := by exact_mod_cast a2
    omega
  rw [this]; exact K

end look

/-! ## Two followers with moves from last signals only -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **The level of the follower `g`** at the time `k`: `g` is on its row under this level. -/
def lv (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k : ℕ) (g : Fin w.1.n) : ℝ := (plc r α c k g).2 + below w.1.col g

/-- **The levels of two followers are near**: at most `1` apart, and at most `3/4` if the colours differ. -/
def Near (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k : ℕ) (x y : Fin w.1.n) : Prop :=
  |lv r α c k x - lv r α c k y| ≤ 1 ∧ (w.1.col x ≠ w.1.col y → |lv r α c k x - lv r α c k y| ≤ 3 / 4)

theorem Near.symm {k : ℕ} {x y : Fin w.1.n} (h : Near r α c k x y) : Near r α c k y x :=
  ⟨by rw [abs_sub_comm]; exact h.1, fun hc => by rw [abs_sub_comm]; exact h.2 hc.symm⟩

/-- **A stretch in which every last signal is read under the own rank** (`OwnRank`), and every signal is right and held. -/
structure Still (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  field : Field r α c e b b' l l' s T
  held : AllHeld r α c s T
  rank : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g

namespace Still

variable (S : Still r α c e b b' l l' s T)

include S

theorem symm : Still r α c e b' b l' l s T := ⟨S.field.symm, S.held, S.rank⟩

/-- What the reader of a last signal takes, with its own rank. -/
theorem takes {u : ℕ} {g : Fin w.1.n} (h1 : s ≤ u) (h2 : u < T) (L : LastSignal r α c u g) :
    ∃ Ξ, Takes w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ (rk (palette w.1.col) (w.1.col g)) := by
  have F := S.field
  have h := F.team h1 h2.le
  obtain ⟨-, -, hT⟩ := F.duo.look L.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2.le
  -- the half in which the reader is not
  have ex : ∃ β, Base w.1.n β ∧ ¬ Own β (plc r α c u g).1 := by
    by_contra hno
    push Not at hno
    exact F.duo.ne (own_unique (F.duo.lead u).1 (F.duo.lead' u).1 (h.onCol L.1) (hno b (F.duo.lead u).1) (hno b' (F.duo.lead' u).1))
  obtain ⟨β, hβ, hn⟩ := ex
  obtain ⟨Ξ, k, K, hg⟩ := takes_right h q1 q2 L.1 hT L.2.1.2 L.2.2 F.duo.even hβ (half_three h F.duo.even F.n8 hβ) fun g' hg' => by
    obtain ⟨a1, a2⟩ := mem_half.1 hg'
    exact ⟨a1, a2, fun e' => hn (e' ▸ a2)⟩
  obtain ⟨Ξ', L'⟩ := S.rank u g h1 h2 L
  exact ⟨Ξ, takes_own K hg L'⟩

/-- **At a last signal** all levels are within `1/4` of one level, and followers of another colour than the reader are exactly on it. -/
theorem close {u : ℕ} {i : Fin w.1.n} (h1 : s ≤ u) (h2 : u < T) (L : LastSignal r α c u i) :
    ∃ Ξ, (∀ g, Foll w.1.n (plc r α c u g).1 → |lv r α c u g - Ξ| ≤ 1 / 4) ∧
      ∀ g, Foll w.1.n (plc r α c u g).1 → w.1.col g ≠ w.1.col i → lv r α c u g = Ξ := by
  obtain ⟨Ξ, K⟩ := S.takes h1 h2 L
  refine ⟨Ξ, fun g hg => ?_, fun g hg hc => ?_⟩
  · by_cases hi : g = i
    · subst hi
      have := K.own
      unfold lv below
      convert this using 2; ring
    · have := K.near g hg hi
      unfold lv
      convert this using 2; ring
  · have := K.exact' g hg (fun e' => hc (by rw [e'])) fun e' => hc (rk_inj (mem_palette _ _) (mem_palette _ _) e')
    unfold lv; linarith

/-- Two followers at a last signal. -/
theorem two_close {u : ℕ} {i x y : Fin w.1.n} (h1 : s ≤ u) (h2 : u < T) (L : LastSignal r α c u i)
    (hx : Foll w.1.n (plc r α c u x).1) (hy : Foll w.1.n (plc r α c u y).1) :
    |lv r α c u x - lv r α c u y| ≤ 1 / 2 ∧ (w.1.col x ≠ w.1.col y → |lv r α c u x - lv r α c u y| ≤ 1 / 4) := by
  obtain ⟨Ξ, a, ex⟩ := S.close h1 h2 L
  have p := abs_le.1 (a x hx)
  have q := abs_le.1 (a y hy)
  refine ⟨abs_le.2 ⟨by linarith [p.1, q.2], by linarith [p.2, q.1]⟩, fun hc => ?_⟩
  by_cases hi : w.1.col x = w.1.col i
  · rw [ex y hy fun e' => hc (hi.trans e'.symm)]; exact a x hx
  · rw [ex x hx hi, abs_sub_comm]; exact a y hy

/-- From an old target a follower moves by `1/2` at most, between any two times. -/
theorem span {a j j' k : ℕ} {g : Fin w.1.n} (O : Old r α c s a g) (h1 : a ≤ j) (h1' : a ≤ j') (h2 : j ≤ k) (h2' : j' ≤ k)
    (h3 : k ≤ T) (hn : ∀ i, a ≤ i → i < k → ¬ Moves r α c i g) : |lv r α c j g - lv r α c j' g| ≤ 1 / 2 := by
  have F := S.field
  rcases O with h | ⟨u, u1, u2, hL, u4⟩
  · obtain ⟨⟨β, -, -, i1⟩, -⟩ := drift F.duo h1 fun i a1 a2 => hn i a1 (by omega)
    obtain ⟨⟨β', -, -, i2⟩, -⟩ := drift F.duo h1' fun i a1 a2 => hn i a1 (by omega)
    unfold lv
    rw [i1, i2, h]; norm_num
  · obtain ⟨Ξ, K⟩ := S.takes u1 (by omega) hL
    have no : ∀ i, u < i → i < k → ¬ Moves r α c i g := fun i a1 a2 hM => by
      rcases Nat.lt_or_ge i a with h | h
      · exact u4 i a1 h hM.1
      · exact hn i h a2 hM
    have q1 := abs_le.1 (SevenApartTwo.band F hL.2.1.1 K (show u < j by omega) fun i a1 a2 => no i a1 (by omega))
    have q2 := abs_le.1 (SevenApartTwo.band F hL.2.1.1 K (show u < j' by omega) fun i a1 a2 => no i a1 (by omega))
    unfold lv
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]

/-- **After a last signal of `x`**, if `y` had an old target then and neither got a new one since. -/
theorem pair_after {u k : ℕ} {x y : Fin w.1.n} (h1 : s ≤ u) (h2 : u < k) (h3 : k ≤ T) (hxy : x ≠ y) (L : LastSignal r α c u x)
    (hy : Foll w.1.n (plc r α c u y).1) (Oy : Old r α c s u y) (nx : ∀ j, u < j → j < k → ¬ Moves r α c j x)
    (ny : ∀ j, u ≤ j → j < k → ¬ Moves r α c j y) : Near r α c k x y := by
  obtain ⟨Ξ, K⟩ := S.takes h1 (by omega) L
  have q1 := abs_le.1 (SevenApartTwo.band S.field L.2.1.1 K h2 nx)
  have q2 := abs_le.1 (S.span Oy le_rfl h2.le h2.le le_rfl h3 ny)
  have q3 := abs_le.1 (K.near y hy hxy.symm)
  have e1 : below w.1.col x = rk (palette w.1.col) (w.1.col x) + 1 / 2 := rfl
  unfold lv at q2
  unfold Near lv
  refine ⟨abs_le.2 ⟨by linarith [q1.1, q2.1, q3.2], by linarith [q1.2, q2.2, q3.1]⟩, fun hc => ?_⟩
  have := K.exact' y hy hxy.symm fun e' => hc (rk_inj (mem_palette _ _) (mem_palette _ _) e'.symm)
  exact abs_le.2 ⟨by linarith [q1.1, q2.1], by linarith [q1.2, q2.2]⟩

/-- **Two followers with old targets** that get no new ones on a stretch with a last signal: their levels are near all the time. -/
theorem pair_glide {a t k d : ℕ} {i x y : Fin w.1.n} (hxy : x ≠ y) (h0 : s ≤ a) (h1 : a ≤ t) (h2 : t ≤ d) (h1' : a ≤ k) (h2' : k ≤ d)
    (h3 : d ≤ T) (ht : t < T) (L : LastSignal r α c t i) (hx : Foll w.1.n (plc r α c t x).1) (hy : Foll w.1.n (plc r α c t y).1)
    (Ox : Old r α c s a x) (Oy : Old r α c s a y) (nx : ∀ j, a ≤ j → j < d → ¬ Moves r α c j x)
    (ny : ∀ j, a ≤ j → j < d → ¬ Moves r α c j y) : Near r α c k x y := by
  have F := S.field
  have rest : ∀ {g}, tgt r α c a g = plc r α c a g → (∀ j, a ≤ j → j < d → ¬ Moves r α c j g) → lv r α c k g = lv r α c t g := by
    intro g h hn
    obtain ⟨⟨β, -, -, i1⟩, -⟩ := drift F.duo h1' fun i a1 a2 => hn i a1 (by omega)
    obtain ⟨⟨β', -, -, i2⟩, -⟩ := drift F.duo h1 fun i a1 a2 => hn i a1 (by omega)
    unfold lv
    rw [i1, i2, h]; ring
  have one : ∀ {x y}, Foll w.1.n (plc r α c t x).1 → Foll w.1.n (plc r α c t y).1 → tgt r α c a x = plc r α c a x →
      Old r α c s a y → (∀ j, a ≤ j → j < d → ¬ Moves r α c j x) → (∀ j, a ≤ j → j < d → ¬ Moves r α c j y) →
      Near r α c k x y := by
    intro x y hx hy h Oy nx ny
    have q1 := rest h nx
    have q2 := abs_le.1 (S.span Oy h1' h1 h2' h2 h3 ny)
    obtain ⟨q3, q4⟩ := S.two_close (h0.trans h1) ht L hx hy
    unfold Near
    rw [q1]
    refine ⟨?_, fun hc => ?_⟩
    · have := abs_le.1 q3
      exact abs_le.2 ⟨by linarith [q2.2, this.1], by linarith [q2.1, this.2]⟩
    · have := abs_le.1 (q4 hc)
      exact abs_le.2 ⟨by linarith [q2.2, this.1], by linarith [q2.1, this.2]⟩
  have two : ∀ {x y}, x ≠ y → Foll w.1.n (plc r α c t y).1 → (∀ j, a ≤ j → j < d → ¬ Moves r α c j x) →
      (∀ j, a ≤ j → j < d → ¬ Moves r α c j y) → ∀ {u v}, s ≤ u → u < v → v < a → LastSignal r α c u y → LastSignal r α c v x →
      (∀ j, u < j → j < a → ¬ r.Looks j y) → (∀ j, v < j → j < a → ¬ r.Looks j x) → Near r α c k x y := by
    intro x y hxy hy nx ny u v u1 uv va Ly Lx uy vx
    refine S.pair_after (u1.trans uv.le) (by omega) (h2'.trans h3) hxy Lx (foll_at F (by omega) (by omega) (by omega) (by omega) hy)
      (.inr ⟨u, u1, uv, Ly, fun j a1 a2 => uy j a1 (by omega)⟩) (fun j a1 a2 hM => ?_) fun j a1 a2 hM => ?_
    · rcases Nat.lt_or_ge j a with h | h
      · exact vx j a1 h hM.1
      · exact nx j h (by omega) hM
    · rcases Nat.lt_or_ge j a with h | h
      · exact uy j (by omega) h hM.1
      · exact ny j h (by omega) hM
  rcases Ox with h | ⟨u, u1, u2, u3, u4⟩
  · exact one hx hy h Oy nx ny
  rcases Oy with h | ⟨v, v1, v2, v3, v4⟩
  · exact (one hy hx h (.inr ⟨u, u1, u2, u3, u4⟩) ny nx).symm
  rcases Nat.lt_trichotomy u v with h | h | h
  · exact (two hxy.symm hx ny nx u1 h v2 u3 v3 u4 v4).symm
  · subst h; exact absurd (looks_same u3.2.1.1 v3.2.1.1) hxy
  · exact two hxy hy nx ny v1 h u2 v3 u3 v4 u4

/-- Old targets stay old as long as only last signals are obeyed. -/
theorem old_on {t u : ℕ} {g : Fin w.1.n} (h1 : s ≤ t) (h2 : t ≤ u) (O : Old r α c s t g)
    (hn : ∀ j, t ≤ j → j < u → Moves r α c j g → LastSignal r α c j g) : Old r α c s u g := by
  have D := S.field.duo
  induction u, h2 using Nat.le_induction with
  | base => exact O
  | succ u h2 ih =>
    have O' := ih fun j a1 a2 => hn j a1 (by omega)
    by_cases hl : r.Looks u g
    · by_cases hM : Moves r α c u g
      · exact .inr ⟨u, by omega, Nat.lt_succ_self u, hn u h2 (Nat.lt_succ_self u) hM, fun j a1 a2 => by omega⟩
      · left
        rw [(D.look hl).2.1]
        by_contra hx
        exact hM ⟨hl, hx⟩
    · rcases O' with h | ⟨v, v1, v2, v3, v4⟩
      · obtain ⟨β, -, -, x1, x2⟩ := (D.one u g).resolve_right fun hx => hl hx.1
        left
        rw [x1, x2, h, SevenSeenInside.way_rest]
      · refine .inr ⟨v, v1, by omega, v3, fun j a1 a2 => ?_⟩
        rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
        · exact hl
        · exact v4 j a1 a2

/-- **From a last signal on, as long as only last signals are obeyed**, the levels of two followers are near. -/
theorem pair_from {t k : ℕ} {i x y : Fin w.1.n} (hxy : x ≠ y) (h1 : s ≤ t) (h2 : t ≤ k) (h3 : k < T) (L : LastSignal r α c t i)
    (hx : Foll w.1.n (plc r α c t x).1) (hy : Foll w.1.n (plc r α c t y).1) (Ox : Old r α c s t x) (Oy : Old r α c s t y)
    (hn : ∀ j, t ≤ j → j < k → ∀ g, Foll w.1.n (plc r α c j g).1 → Moves r α c j g → LastSignal r α c j g) :
    Near r α c k x y := by
  have F := S.field
  have fo : ∀ {g j}, t ≤ j → j < k → Foll w.1.n (plc r α c t g).1 → Foll w.1.n (plc r α c j g).1 := fun a1 a2 hg =>
    foll_at F h1 (by omega) (by omega) (by omega) hg
  by_cases hex : ∃ u, t ≤ u ∧ u < k ∧ (Moves r α c u x ∨ Moves r α c u y)
  · obtain ⟨u, u1, u2, u3, u4⟩ := last_such hex
    have main : ∀ {x y}, x ≠ y → Foll w.1.n (plc r α c t x).1 → Foll w.1.n (plc r α c t y).1 → Old r α c s t y → Moves r α c u x →
        (∀ j, u < j → j < k → ¬ Moves r α c j x) → (∀ j, u < j → j < k → ¬ Moves r α c j y) → Near r α c k x y := by
      intro x y hxy hx hy Oy hM nx ny
      refine S.pair_after (by omega) u2 h3.le hxy (hn u u1 u2 x (fo u1 u2 hx) hM) (fo u1 u2 hy)
        (S.old_on h1 u1 Oy fun j a1 a2 => hn j a1 (by omega) y (fo a1 (by omega) hy)) nx fun j a1 a2 hM' => ?_
      rcases a1.eq_or_lt with rfl | a1
      · exact hxy (looks_same hM.1 hM'.1)
      · exact ny j a1 a2 hM'
    rcases u3 with hM | hM
    · exact main hxy hx hy Oy hM (fun j a1 a2 h => u4 j a1 a2 (.inl h)) fun j a1 a2 h => u4 j a1 a2 (.inr h)
    · exact (main hxy.symm hy hx Ox hM (fun j a1 a2 h => u4 j a1 a2 (.inr h)) fun j a1 a2 h => u4 j a1 a2 (.inl h)).symm
  · push Not at hex
    exact S.pair_glide hxy h1 le_rfl h2 h2 le_rfl h3.le (by omega) L hx hy Ox Oy (fun j a1 a2 => (hex j a1 a2).1) fun j a1 a2 =>
      (hex j a1 a2).2

end Still

/-! ## How a leader leaves its base column, and what a signal does -/

theorem halves {x x₀ : Fin w.1.n → ℝ × ℝ} (h₀ : Team x₀ w.1.col e) (h : Team x w.1.col e) : halfOf x₀ b = halfOf x b := by
  ext g
  rw [same_half h₀ h, mem_half]

/-- All signal points of a half are on one side of its base column. -/
theorem side_pos {x : Fin w.1.n → ℝ × ℝ} (h : Team x w.1.col e) (hb : Base w.1.n b) (h0 : b ≠ 0) {g : Fin w.1.n}
    (hg : g ∈ halfOf x b) : 0 < -(Real.sign b) * sigA w.1.col x b g := by
  obtain ⟨hf, ho⟩ := mem_half.1 hg
  obtain ⟨s, a, d, hs, ha, -, -, h1, h2⟩ := h.signal_form (col := w.1.col) hb hf ho
  unfold sigA
  rw [h2 0, h1 h0]
  simp only
  rcases hs with rfl | rfl <;> linarith

/-- **Near levels**: if `x` is on `Y` and `y` is on `Y` or on its row under `Y`, then `y` is on `Y` too and has the colour of `x`. -/
theorem near_top {k : ℕ} {x y : Fin w.1.n} {Y : ℝ} (N : Near r α c k x y) (h1 : (plc r α c k x).2 = Y)
    (h2 : (plc r α c k y).2 = Y ∨ (plc r α c k y).2 = Y - below w.1.col y) : (plc r α c k y).2 = Y ∧ w.1.col x = w.1.col y := by
  obtain ⟨n1, n2⟩ := N
  unfold lv at n1 n2
  have p := abs_le.1 n1
  have q := below_ge w.1.col x
  rcases h2 with h2 | h2
  swap
  · exfalso; rw [h1, h2] at p; linarith [p.2]
  refine ⟨h2, ?_⟩
  by_contra hc
  have p := abs_le.1 (n2 hc)
  rw [h1, h2] at p
  unfold below at p
  refine hc (rk_inj (mem_palette _ x) (mem_palette _ y) ?_)
  have a1 : (rk (palette w.1.col) (w.1.col x) : ℝ) < rk (palette w.1.col) (w.1.col y) + 1 := by linarith [p.2]
  have a2 : (rk (palette w.1.col) (w.1.col y) : ℝ) < rk (palette w.1.col) (w.1.col x) + 1 := by linarith [p.1]
  have a1 : rk (palette w.1.col) (w.1.col x) < rk (palette w.1.col) (w.1.col y) + 1 := by exact_mod_cast a1
  have a2 : rk (palette w.1.col) (w.1.col y) < rk (palette w.1.col) (w.1.col x) + 1 := by exact_mod_cast a2
  omega

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- **How a leader leaves its base column**: at its last *Look* before, at the time `v`, it was at `(b, Y)`, saw a service under `Y` in
which a follower of its half was on `Y`, and it did not move until it left. -/
theorem leaves {m₀ m₁ k₁ : ℕ} (E : r.Epoch m₀ m₁) (h0 : s ≤ m₀) (h1 : m₁ ≤ k₁) (h2 : k₁ < T) (a3 : (plc r α c k₁ l).1 = b)
    (n1 : (plc r α c (k₁ + 1) l).1 ≠ b) : ∃ v Y, m₀ ≤ v ∧ v < k₁ ∧ r.Looks v l ∧
      (∀ k, v ≤ k → k ≤ k₁ → plc r α c k l = (b, Y)) ∧
      Serve w.1.col (plc r α c v) (plc r α c v) Y ∧
      ∃ g, Foll w.1.n (plc r α c v g).1 ∧ Own b (plc r α c v g).1 ∧ (plc r α c v g).2 = Y := by
  have D := F.duo
  have e1 := E.1
  obtain ⟨β₀, -, -, x1, -⟩ := (D.one k₁ l).resolve_right fun hx => n1 (by rw [hx.2.2.1]; exact a3)
  have d1 : (tgt r α c k₁ l).1 ≠ b := fun h => n1 (by rw [x1]; unfold partWay; simp only; rw [a3, h]; ring)
  obtain ⟨v₀, v1, v2, v3⟩ := Sys.look_in E l
  obtain ⟨v, u1, u2, u3, u4⟩ := last_look (k := k₁) ⟨v₀, v1, by omega, v3⟩
  obtain ⟨y1, β₁, b0, b1, y2⟩ := way_on D (i := l) (show v + 1 ≤ k₁ from u2) fun k c1 c2 => u4 k (by omega) c2
  have hv := F.team (show s ≤ v by omega) (by omega)
  obtain ⟨Y, hR, V1, g₁, hg₁, σ, σ', s0, s1, s0', s1', o1, o2, c1, -⟩ :=
    (look_view F (show s ≤ v by omega) (by omega) u3).resolve_right fun h => d1 (by rw [y1]; exact sub_eq_zero.1 h.2)
  obtain ⟨g1, g2⟩ := mem_half.1 hg₁
  have ha := sigA_ne (col := w.1.col) hv (D.lead v).1 g1 g2
  obtain ⟨A, hA⟩ : ∃ A, A = sigA w.1.col (plc r α c v) b g₁ := ⟨_, rfl⟩
  rw [← hA] at o1 o2 ha
  have p2 : (tgt r α c (v + 1) l).1 = b + σ' * A := by linarith [o2.1]
  have hσ' : 0 < σ' := lt_of_le_of_ne s0' fun h => d1 (by rw [y1, p2, ← h]; ring)
  rw [(D.look u3).2.1] at y2
  have p3 : (plc r α c k₁ l).1 = (plc r α c v l).1 + β₁ * ((tgt r α c (v + 1) l).1 - (plc r α c v l).1) := by rw [y2]; rfl
  have p1 : (plc r α c v l).1 = b + σ * A := by linarith [o1.1]
  have p4 : (σ + β₁ * (σ' - σ)) * A = 0 := by rw [a3, p2, p1] at p3; linarith
  have p5 := (mul_eq_zero.1 p4).resolve_right ha
  have p6 : β₁ * σ' = 0 := by nlinarith [mul_nonneg b0 s0', mul_nonneg (sub_nonneg.2 b1) s0]
  have p7 : β₁ = 0 := (mul_eq_zero.1 p6).resolve_right hσ'.ne'
  have p8 : σ = 0 := by rw [p7] at p5; linarith
  have colv : (plc r α c v l).1 = b := by rw [p1, p8]; ring
  have top : plc r α c v l = (b, Y) := Prod.ext colv (by have := o1.2; rw [p8] at this; simp only; linarith)
  have stay : ∀ k, v ≤ k → k ≤ k₁ → plc r α c k l = (b, Y) := by
    intro k c1 c2
    rcases c1.eq_or_lt with rfl | c1
    · exact top
    obtain ⟨z1, β₂, t0, t1, z2⟩ := way_on D (i := l) (show v + 1 ≤ k from c1) fun j j1 j2 => u4 j (by omega) (by omega)
    obtain ⟨-, β₃, t0', t1', z3⟩ := way_on D (i := l) c2 fun j j1 j2 => u4 j (by omega) j2
    rw [(D.look u3).2.1] at z2
    have z4 : (plc r α c k l).1 = b + β₂ * (σ' * A) := by rw [z2]; unfold partWay; simp only; rw [p2, colv]; ring
    have z5 : (plc r α c k₁ l).1 = b + β₂ * (σ' * A) + β₃ * (σ' * A - β₂ * (σ' * A)) := by
      rw [z3]; unfold partWay; simp only; rw [z1, p2, z4]; ring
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

/-- A signal that is not a last signal does not lift. -/
theorem signal_le (H : AllHeld r α c s T) {j : ℕ} {g : Fin w.1.n} (h1 : s ≤ j) (h2 : j < T) (hg : Foll w.1.n (plc r α c j g).1)
    (hM : Moves r α c j g) (hno : ¬ LastSignal r α c j g) : (tgt r α c (j + 1) g).2 ≤ (plc r α c j g).2 := by
  rcases half_or F (t := j) (plc r α c j g).1 with ho | ho
  · obtain ⟨Ξ, Gv, -⟩ := signal_of F H h1 h2 hg ho hM hno; exact Gv.le
  · obtain ⟨Ξ, Gv, -⟩ := signal_of F.symm H h1 h2 hg ho hM hno; exact Gv.le

/-- **Without last signals** a follower stays below any bound on its place and its target. -/
theorem cap (H : AllHeld r α c s T) {a k : ℕ} {g : Fin w.1.n} {U : ℝ} (h0 : s ≤ a) (h1 : a ≤ k) (h2 : k ≤ T)
    (hg : Foll w.1.n (plc r α c a g).1) (hn : ∀ j, a ≤ j → j < k → ¬ LastSignal r α c j g) (p : (plc r α c a g).2 ≤ U)
    (q : (tgt r α c a g).2 ≤ U) : (plc r α c k g).2 ≤ U ∧ (tgt r α c k g).2 ≤ U := by
  have D := F.duo
  induction k, h1 using Nat.le_induction with
  | base => exact ⟨p, q⟩
  | succ k h1 ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun j a1 a2 => hn j a1 (by omega)
    rcases D.one k g with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x1, -⟩
    · rw [x2]
      have : (plc r α c (k + 1) g).2 = (plc r α c k g).2 + β * ((tgt r α c k g).2 - (plc r α c k g).2) := by rw [x1]; rfl
      exact ⟨by rw [this]; nlinarith [mul_nonneg b0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)], i2⟩
    · rw [x1]
      refine ⟨i1, ?_⟩
      by_cases hM : Moves r α c k g
      · exact (signal_le F H (by omega) (by omega) (foll_at F h0 (by omega) (by omega) (by omega) hg) hM
          (hn k h1 (Nat.lt_succ_self k))).trans i1
      · have : tgt r α c (k + 1) g = plc r α c k g := by
          by_contra hx
          exact hM ⟨hl, hx⟩
        rw [this]; exact i1

/-- **Without last signals** a follower whose target is not above it only falls. -/
theorem falls (H : AllHeld r α c s T) {a k : ℕ} {g : Fin w.1.n} (h0 : s ≤ a) (h1 : a ≤ k) (h2 : k ≤ T)
    (hg : Foll w.1.n (plc r α c a g).1) (hn : ∀ j, a ≤ j → j < k → ¬ LastSignal r α c j g)
    (q : (tgt r α c a g).2 ≤ (plc r α c a g).2) : (tgt r α c k g).2 ≤ (plc r α c k g).2 := by
  have D := F.duo
  induction k, h1 using Nat.le_induction with
  | base => exact q
  | succ k h1 ih =>
    have i1 := ih (by omega) fun j a1 a2 => hn j a1 (by omega)
    rcases D.one k g with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x1, -⟩
    · rw [x2]
      have : (plc r α c (k + 1) g).2 = (plc r α c k g).2 + β * ((tgt r α c k g).2 - (plc r α c k g).2) := by rw [x1]; rfl
      rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]
    · rw [x1]
      by_cases hM : Moves r α c k g
      · exact signal_le F H (by omega) (by omega) (foll_at F h0 (by omega) (by omega) (by omega) hg) hM (hn k h1 (Nat.lt_succ_self k))
      · have : tgt r α c (k + 1) g = plc r α c k g := by
          by_contra hx
          exact hM ⟨hl, hx⟩
        rw [this]

/-- **Where a held signal ends**: when the leader is on its base column again and the follower obeyed no last signal since, the level of
the follower is at most the `Ξ` of the signal. -/
theorem low_end (H : AllHeld r α c s T) {j k : ℕ} {f : Fin w.1.n} {Ξ : ℝ} (Gv : Gives r α c b l j f Ξ)
    (K : HeldUntil r α c b l f Ξ j T) (h1 : s ≤ j) (h2 : j < k) (h3 : k ≤ T) (hb : (plc r α c k l).1 = b)
    (hn : ∀ i, j < i → i < k → ¬ LastSignal r α c i f) : lv r α c k f ≤ Ξ := by
  have D := F.duo
  have h := F.team h1 (by omega)
  rcases K k h2.le h3 with h4 | ⟨v, v1, v2, v3, v4⟩
  · exact absurd (by rw [← h4]; exact hb) (point_off (Ξ := Ξ) h (D.lead j).1 Gv.foll Gv.reads.own)
  have vj : v ≠ j := fun e' => h.not_foll (D.lead j) (looks_same (e' ▸ v3) Gv.look ▸ Gv.foll)
  have q1 := falls F H (show s ≤ j + 1 by omega) (show j + 1 ≤ v by omega) (by omega)
    (foll_at F h1 (by omega) (by omega) (by omega) Gv.foll) (fun i a1 a2 => hn i (by omega) (by omega))
    (by rw [(D.look Gv.look).2.1]; exact Gv.le)
  have q2 := (cap F H (show s ≤ v by omega) v2.le h3 (foll_at F h1 (by omega) (by omega) (by omega) Gv.foll)
    (fun i a1 a2 => hn i (by omega) a2) le_rfl q1).1
  rw [v4, row_at] at q2
  unfold lv; linarith

/-- **The last *Look* of a leader** and its way since then: place and target are on one ray, or both are on the base column. -/
theorem prior {m₀ m₁ v : ℕ} (E : r.Epoch m₀ m₁) (h0 : s ≤ m₀) (h1 : m₁ ≤ v) (h2 : v < T) :
    ∃ u, m₀ ≤ u ∧ u < v ∧ r.Looks u l ∧ (∀ j, u < j → j < v → ¬ r.Looks j l) ∧
      (((plc r α c v l).1 = b ∧ (tgt r α c v l).1 = b) ∨ ∃ Ξ, ∃ g ∈ halfOf (plc r α c v) b, ∃ σ σ' β : ℝ,
        0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ σ' ∧ σ' ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
        On (sigA w.1.col (plc r α c v) b g) (sigD w.1.col (plc r α c v) b g) Ξ σ' ((tgt r α c v l).1 - b) (tgt r α c v l).2 ∧
        On (sigA w.1.col (plc r α c v) b g) (sigD w.1.col (plc r α c v) b g) Ξ (σ + β * (σ' - σ)) ((plc r α c v l).1 - b)
          (plc r α c v l).2 ∧ (σ' < σ → (plc r α c u g).2 = Ξ - below w.1.col g)) := by
  have D := F.duo
  have e1 := E.1
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := v) ⟨u₀, v1, by omega, v3⟩
  refine ⟨u, u1, u2, u3, u4, ?_⟩
  obtain ⟨y1, β, b0, b1, y2⟩ := way_on D (i := l) (show u + 1 ≤ v from u2) fun k c1 c2 => u4 k (by omega) c2
  rw [(D.look u3).2.1] at y2
  have hu := F.team (show s ≤ u by omega) (by omega)
  have hv := F.team (show s ≤ v by omega) (by omega)
  rcases look_view F (show s ≤ u by omega) (by omega) u3 with ⟨Ξ, -, -, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ | ⟨c1, c2⟩
  · right
    have ea : sigA w.1.col (plc r α c v) b g = sigA w.1.col (plc r α c u) b g := by
      unfold sigA; rw [hu.same_signal hv (mem_half.1 hg).1]
    have ed : sigD w.1.col (plc r α c v) b g = sigD w.1.col (plc r α c u) b g := by
      unfold sigD; rw [hu.same_signal hv (mem_half.1 hg).1]
    refine ⟨Ξ, g, by rw [halves hv hu]; exact hg, σ, σ', β, s0, s1, s0', s1', b0, b1, ?_, ?_, c2⟩
    · rw [ea, ed, y1]; exact o2
    · rw [ea, ed, y2]; exact SevenLateClear.mix_on o1 o2
  · left
    refine ⟨?_, by rw [y1]; exact sub_eq_zero.1 c2⟩
    rw [y2]; unfold partWay; simp only
    rw [sub_eq_zero.1 c1, sub_eq_zero.1 c2]; ring

end field

/-! ## A leader whose next leg is older than the last signal -/

/-- **An early leg**: the leader `l` looked at the time `v` from `(b, Y)`, saw a service under `Y` in which its follower `g₁` was on `Y`, and
is still there at the time `t`, when `i` obeys the first last signal since `v`.  `no_early` excludes this. -/
structure EarlyLeg (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s m₀ m₁ v t T : ℕ) (Y : ℝ) (g₁ i : Fin w.1.n) : Prop where
  still : Still r α c e b b' l l' s T
  e₁ : r.Epoch s m₀
  e₂ : r.Epoch m₀ m₁
  h1 : m₁ ≤ v
  h2 : v < t
  h3 : t < T
  base : ∀ k, v ≤ k → k ≤ t → plc r α c k l = (b, Y)
  serve : Serve w.1.col (plc r α c v) (plc r α c v) Y
  f₁ : Foll w.1.n (plc r α c v g₁).1
  o₁ : Own b (plc r α c v g₁).1
  y₁ : (plc r α c v g₁).2 = Y
  last : LastSignal r α c t i
  first : ∀ j, v ≤ j → j < t → ∀ g, ¬ LastSignal r α c j g

namespace EarlyLeg

variable {m₀ m₁ v t : ℕ} {Y : ℝ} {g₁ i : Fin w.1.n} (P : EarlyLeg r α c e b b' l l' s m₀ m₁ v t T Y g₁ i)

include P

theorem le₀ : s ≤ m₀ ∧ m₀ ≤ m₁ := ⟨P.e₁.1, P.e₂.1⟩

theorem mv {k : ℕ} (h1 : v ≤ k) (h2 : k ≤ t) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c v g).1) :
    Foll w.1.n (plc r α c k g).1 ∧ (plc r α c k g).1 = (plc r α c v g).1 := by
  have := P.le₀; have := P.h1; have := P.h3
  exact ⟨foll_at P.still.field (by omega) (by omega) (by omega) (by omega) hg,
    abs_at P.still.field (by omega) (by omega) (by omega) (by omega) hg⟩

theorem back {k : ℕ} (h1 : v ≤ k) (h2 : k ≤ t) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c k g).1) :
    Foll w.1.n (plc r α c v g).1 := by
  have := P.le₀; have := P.h1; have := P.h3
  exact foll_at P.still.field (by omega) (by omega) (by omega) (by omega) hg

/-- The half of `l` has old targets at the time `v` and gets no new ones. -/
theorem half {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c v g).1) (ho : Own b (plc r α c v g).1) :
    Old r α c s v g ∧ ∀ j, v ≤ j → j < t → ¬ Moves r α c j g := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  constructor
  · rcases rest_or F P.e₁ (show m₀ ≤ v by omega) g with h | h | h
    · exact .inl h
    · exact absurd h (column_clear F P.still.held (by omega) (by omega) (by rw [P.base v le_rfl (by omega)]) hg ho)
    · exact .inr h
  · intro j j1 j2 hM
    obtain ⟨q1, q2⟩ := P.mv j1 j2.le hg
    obtain ⟨Ξ, Gv, -⟩ := signal_of F P.still.held (by omega) (by omega) q1 (by rw [q2]; exact ho) hM (P.first j j1 j2 g)
    exact point_off (Ξ := Ξ) (F.team (by omega) (by omega)) (F.duo.lead j).1 q1 (by rw [q2]; exact ho)
      ((congrArg Prod.fst Gv.reads.point).symm.trans (by rw [P.base j j1 j2.le]))

theorem near {x y : Fin w.1.n} (hxy : x ≠ y) (hx : Foll w.1.n (plc r α c v x).1) (hy : Foll w.1.n (plc r α c v y).1)
    (Ox : Old r α c s v x) (Oy : Old r α c s v y) (nx : ∀ j, v ≤ j → j < t → ¬ Moves r α c j x)
    (ny : ∀ j, v ≤ j → j < t → ¬ Moves r α c j y) {k : ℕ} (k1 : v ≤ k) (k2 : k ≤ t) : Near r α c k x y := by
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  exact P.still.pair_glide hxy (by omega) P.h2.le le_rfl k1 k2 P.h3.le P.h3 P.last (P.mv P.h2.le le_rfl hx).1
    (P.mv P.h2.le le_rfl hy).1 Ox Oy nx ny

/-- The half of `l` is on `Y` with one colour, and it stays above the level `Y + 1`. -/
theorem flat {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c v g).1) (ho : Own b (plc r α c v g).1) :
    (plc r α c v g).2 = Y ∧ ∀ k, v ≤ k → k ≤ t → Y + 1 ≤ lv r α c k g := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have hv := F.team (show s ≤ v by omega) (by omega)
  obtain ⟨O, n⟩ := P.half hg ho
  have key : (plc r α c v g).2 = Y := by
    by_cases hgg : g₁ = g
    · rw [← hgg]; exact P.y₁
    obtain ⟨O₁, n₁⟩ := P.half P.f₁ P.o₁
    refine (near_top (P.near hgg P.f₁ hg O₁ O n₁ n le_rfl P.h2.le) P.y₁ ?_).1
    rcases (P.serve.foll g hg).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, hop, h, -⟩
    · exact h
    · exfalso
      obtain rfl := own_unique (F.duo.lead v).1 hp.1 (hv.onCol hg) ho hop
      obtain rfl := hv.lead_one (F.duo.lead v) hp
      exact point_off (Ξ := Y) hv hp.1 hg ho (by rw [← h, P.base v le_rfl P.h2.le])
  refine ⟨key, fun k k1 k2 => ?_⟩
  have h1 := abs_le.1 (P.still.span O k1 le_rfl k2 P.h2.le P.h3.le n)
  have h2 := below_ge w.1.col g
  have h3 : lv r α c v g = Y + below w.1.col g := by unfold lv; rw [key]
  linarith [h1.1]

/-- **A signal to the other half before `t`** is read under `Y` or at least `1` higher. -/
theorem kinds {j : ℕ} {f : Fin w.1.n} (j1 : v ≤ j) (j2 : j < t) (hf : Foll w.1.n (plc r α c v f).1)
    (ho : Own b' (plc r α c v f).1) (hM : Moves r α c j f) :
    ∃ Ξ, Gives r α c b' l' j f Ξ ∧ HeldUntil r α c b' l' f Ξ j T ∧ (Ξ = Y ∨ Y + 1 ≤ Ξ) := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h3
  obtain ⟨q1, q2⟩ := P.mv j1 j2.le hf
  have hj := F.team (show s ≤ j by omega) (by omega)
  obtain ⟨Ξ, Gv, K⟩ := signal_of F.symm P.still.held (by omega) (by omega) q1 (by rw [q2]; exact ho) hM (P.first j j1 j2 f)
  refine ⟨Ξ, Gv, K, ?_⟩
  have pl := P.base j j1 j2.le
  rcases Gv.reads.leads b l (F.duo.lead j) F.duo.ne with ⟨f', hf', ho', σ, s0, s1, h⟩ | ⟨-, h⟩
  · left
    rw [pl] at h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    unfold onWay at e1 e2
    simp only at e1 e2
    have hs := point_off (Ξ := Ξ) hj (F.duo.lead j).1 hf' ho'
    have : σ * ((signalFor w.1.col (plc r α c j) b Ξ f').1 - b) = 0 := by linarith
    rw [(mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hs)] at e2
    linarith
  · right
    obtain ⟨a1, a2⟩ := P.mv j1 j2.le P.f₁
    have hne : g₁ ≠ f := fun e' => F.duo.ne (own_unique (F.duo.lead v).1 (F.duo.lead' v).1
      ((F.team (by omega) (by omega)).onCol P.f₁) P.o₁ (e' ▸ ho))
    have h1 := h g₁ a1 hne
    rw [row_at] at h1
    have h2 := (P.flat P.f₁ P.o₁).2 j j1 j2.le
    unfold lv at h2
    linarith

/-- **No signal under a low level** can be the last thing that a follower of the other half obeyed before `t`. -/
theorem no_low {j : ℕ} {f : Fin w.1.n} {Ξ : ℝ} (j1 : s ≤ j) (j2 : j < t) (Gv : Gives r α c b' l' j f Ξ)
    (K : HeldUntil r α c b' l' f Ξ j T) (hΞ : Ξ ≤ Y + 1 / 3) (hn : ∀ k, j < k → k < t → ¬ LastSignal r α c k f) : False := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have h1 := low_end F.symm P.still.held Gv K j1 j2 P.h3.le (P.last.2.2 b' l' (F.duo.lead' t)) hn
  have h2 := (P.still.two_close (show s ≤ t by omega) P.h3 P.last (P.mv P.h2.le le_rfl P.f₁).1
    (foll_at F j1 (by omega) (by omega) (by omega) Gv.foll)).1
  have h3 := (P.flat P.f₁ P.o₁).2 t P.h2.le le_rfl
  linarith [(abs_le.1 h2).2]

theorem other_low : (plc r α c v l').2 ≤ Y := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  obtain ⟨f, hf, ho, σ, -, s0, s1, -, -, h, -⟩ := P.serve.lead b' l' (F.duo.lead' v)
  rw [h]
  exact (SevenServiceFirst.ray_band (F.team (by omega) (by omega)) (F.duo.lead' v).1 hf ho s0 s1).1

/-- At the time `v` no move from a signal is pending. -/
theorem old_all {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c v f).1) : Old r α c s v f := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have hv := F.team (show s ≤ v by omega) (by omega)
  rcases half_or F (t := v) (plc r α c v f).1 with ho | ho
  · exact (P.half hf ho).1
  rcases rest_or F P.e₁ (show m₀ ≤ v by omega) f with h | ⟨u, u1, u2, hM, hno, hn, hp⟩ | h
  · exact .inl h
  · exfalso
    have hf' := foll_at F (show s ≤ v by omega) (by omega) u1 (by omega) hf
    obtain ⟨Ξ, Gv, K⟩ := signal_of F.symm P.still.held u1 (by omega) hf'
      (by rw [abs_at F (show s ≤ v by omega) (by omega) u1 (by omega) hf]; exact ho) hM hno
    obtain ⟨e1, -⟩ := SevenHeldService.at_point_of F.symm Gv K u1 u2 (by omega) hn hp
    refine P.no_low u1 (by omega) Gv K ?_ fun k k1 k2 hL => ?_
    · have h1 := P.other_low
      have h2 := (geo_of hv F.duo.even (by have := F.n8; omega) (F.duo.lead' v).1).le (mem_half.2 ⟨hf, ho⟩)
      rw [e1, signal_at] at h1
      simp only at h1
      linarith
    · rcases Nat.lt_or_ge k v with h | h
      · exact hn k k1 h hL.2.1.1
      · exact P.first k h k2 f hL
  · exact .inr h

theorem half_le {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c v f).1) : (plc r α c v f).2 ≤ Y := by
  rcases (P.serve.foll f hf).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
  · exact h.le
  · have := rowOf_le w.1.col Y f; rw [h]; linarith
  · exact h

/-- Two different followers of the other half: one of them is on `Y` or on its row at the time `v`. -/
theorem one_of {f g : Fin w.1.n} (hf : Foll w.1.n (plc r α c v f).1) (hg : Foll w.1.n (plc r α c v g).1)
    (of : Own b' (plc r α c v f).1) (og : Own b' (plc r α c v g).1) (hfg : f ≠ g) :
    ((plc r α c v f).2 = Y ∨ (plc r α c v f).2 = Y - below w.1.col f) ∨
      ((plc r α c v g).2 = Y ∨ (plc r α c v g).2 = Y - below w.1.col g) := by
  have F := P.still.field
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have hv := F.team (show s ≤ v by omega) (by omega)
  have key : ∀ {f}, Foll w.1.n (plc r α c v f).1 → Own b' (plc r α c v f).1 →
      ((plc r α c v f).2 = Y ∨ (plc r α c v f).2 = Y - below w.1.col f) ∨
        plc r α c v l' = signalFor w.1.col (plc r α c v) b' Y f := by
    intro f hf ho
    rcases (P.serve.foll f hf).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, hop, h, -⟩
    · exact .inl h
    · obtain rfl := own_unique (F.duo.lead' v).1 hp.1 (hv.onCol hf) ho hop
      obtain rfl := hv.lead_one (F.duo.lead' v) hp
      exact .inr h
  rcases key hf of with h | h
  · exact .inl h
  rcases key hg og with h' | h'
  · exact .inr h'
  · exact absurd (one_point hv F.duo.even (by have := F.n8; omega) (F.duo.lead' v).1 hf of hg og h h').1 hfg

/-- **No signal is obeyed between `v` and `t`.**  It would be read at least `1` above `Y`, and the other leader does not get there. -/
theorem no_moves : ∀ j, v ≤ j → j < t → ∀ f, Foll w.1.n (plc r α c v f).1 → ¬ Moves r α c j f := by
  have F := P.still.field
  have D := F.duo
  have H := P.still.held
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have n8 := F.n8
  have hv := F.team (show s ≤ v by omega) (by omega)
  by_contra hcon
  push Not at hcon
  have hex : ∃ j, v ≤ j ∧ j < t ∧ ∃ f, Foll w.1.n (plc r α c v f).1 ∧ Moves r α c j f := hcon
  obtain ⟨j1, j2, f, hf, hM⟩ := Nat.find_spec hex
  have hmin := fun {k : ℕ} (hk : k < Nat.find hex) => Nat.find_min hex hk
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  rw [← hj] at j1 j2 hM hmin
  have ho : Own b' (plc r α c v f).1 := (half_or F (t := v) (plc r α c v f).1).resolve_left fun ho => (P.half hf ho).2 j j1 j2 hM
  have non : ∀ {g}, Foll w.1.n (plc r α c v g).1 → ∀ k, v ≤ k → k < j → ¬ Moves r α c k g := fun hg k k1 k2 hM =>
    hmin k2 ⟨k1, by omega, _, hg, hM⟩
  obtain ⟨Ξ, Gv, K, hΞ⟩ := P.kinds j1 j2 hf ho hM
  have hΞ : Y + 1 ≤ Ξ := hΞ.resolve_left fun h => P.no_low (by omega) j2 Gv K (by linarith) fun k k1 k2 => P.first k (by omega) k2 f
  have sp : ∀ {g}, Foll w.1.n (plc r α c v g).1 → ∀ k, v ≤ k → k ≤ j → |lv r α c k g - lv r α c v g| ≤ 1 / 2 := fun hg k k1 k2 =>
    P.still.span (P.old_all hg) k1 le_rfl k2 j1 (by omega) (non hg)
  have hj' := F.team (show s ≤ j by omega) (by omega)
  -- nobody of the other half is on its row at the time `v`
  have norow : ∀ g, Foll w.1.n (plc r α c v g).1 → Own b' (plc r α c v g).1 → (plc r α c v g).2 ≠ Y - below w.1.col g := by
    intro g hg hog h
    have h1 := abs_le.1 (sp hg j j1 le_rfl)
    have h2 : Ξ ≤ lv r α c j g := by
      have q := below_ge w.1.col g
      obtain ⟨a1, a2⟩ := P.mv j1 j2.le hg
      unfold lv
      by_cases hgf : g = f
      · subst hgf
        have := Gv.low.trans Gv.le
        rw [row_at] at this; linarith
      · rcases Gv.reads.half g a1 (by rw [a2]; exact hog) hgf with h | h
        · linarith
        · rw [row_at] at h; linarith
    have h3 : lv r α c v g = Y := by unfold lv; rw [h]; ring
    linarith [h1.2]
  -- a follower of the other half that waits on `Y`
  obtain ⟨p, hp, hop, hpY⟩ : ∃ p, Foll w.1.n (plc r α c v p).1 ∧ Own b' (plc r α c v p).1 ∧ (plc r α c v p).2 = Y := by
    obtain ⟨p, hp, p', hp', hne⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c v) b').card by
      have := half_three hv D.even n8 (D.lead' v).1; omega)
    obtain ⟨a1, a2⟩ := mem_half.1 hp
    obtain ⟨c1, c2⟩ := mem_half.1 hp'
    rcases P.one_of a1 c1 a2 c2 hne with h | h
    · exact ⟨p, a1, a2, h.resolve_right (norow p a1 a2)⟩
    · exact ⟨p', c1, c2, h.resolve_right (norow p' c1 c2)⟩
  have hpl : ∀ k, v ≤ k → k ≤ j → Y + 1 ≤ lv r α c k p := fun k k1 k2 => by
    have h1 := abs_le.1 (sp hp k k1 k2)
    have h2 := below_ge w.1.col p
    have h3 : lv r α c v p = Y + below w.1.col p := by unfold lv; rw [hpY]
    linarith [h1.1]
  have high : ∀ g, Foll w.1.n (plc r α c v g).1 → ∀ k, v ≤ k → k ≤ j → (plc r α c k g).2 ≤ Y + 1 / 2 := fun g hg k k1 k2 => by
    have h1 := abs_le.1 (sp hg k k1 k2)
    have h2 := P.half_le hg
    unfold lv at h1
    linarith [h1.2]
  -- the other leader stays low, or it is at rest on its base column
  have inv : ∀ k, v ≤ k → k ≤ j → ((plc r α c k l').2 ≤ Y + 1 / 2 ∧ (tgt r α c k l').2 ≤ Y + 1 / 2) ∨
      ((plc r α c k l').1 = b' ∧ (tgt r α c k l').1 = b') := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨u, -, -, -, -, h | ⟨X, g, hg, σ, σ', β, s0, s1, s0', s1', b0, b1, o1, o2, -⟩⟩ :=
        prior F.symm P.e₂ (by omega) P.h1 (by omega)
      · exact .inr h
      · left
        have G := geo_of hv D.even (by omega) (D.lead' v).1
        have q1 := G.band hg s0' s1' o1
        have q2 := G.band hg (by nlinarith) (by nlinarith) o2
        have q3 := P.other_low
        exact ⟨by linarith, by linarith [q1.1, q2.2]⟩
    | succ k hk ih =>
      intro hk'
      have ih := ih (by omega)
      rcases D.one k l' with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x1, -⟩
      · rw [x2]
        have e1 : (plc r α c (k + 1) l').1 = (plc r α c k l').1 + β * ((tgt r α c k l').1 - (plc r α c k l').1) := by rw [x1]; rfl
        have e2 : (plc r α c (k + 1) l').2 = (plc r α c k l').2 + β * ((tgt r α c k l').2 - (plc r α c k l').2) := by rw [x1]; rfl
        rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩
        · exact .inl ⟨by rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)], i2⟩
        · exact .inr ⟨by rw [e1, i1, i2]; ring, i2⟩
      · rw [x1]
        have hkt := F.team (show s ≤ k by omega) (by omega)
        have G := geo_of hkt D.even (by omega) (D.lead' k).1
        rcases look_view F.symm (show s ≤ k by omega) (by omega) hl with ⟨X, -, V1, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, c1, c2, -⟩ |
          ⟨c1, c2⟩
        swap
        · exact .inr ⟨sub_eq_zero.1 c1, sub_eq_zero.1 c2⟩
        have q1 := G.band hg s0 s1 o1
        have q2 := G.band hg s0' s1' o2
        obtain ⟨a1, a2⟩ := P.mv hk (by omega) hp
        have mp : p ∈ halfOf (plc r α c k) b' := mem_half.2 ⟨a1, by rw [a2]; exact hop⟩
        rcases V1 p mp with h | h | ⟨h, h', o⟩
        · have := high p hp k hk (by omega)
          simp only at h
          exact .inl ⟨by linarith, by linarith⟩
        · have hX : Y + 1 ≤ X := by
            have := hpl k hk (by omega)
            unfold lv at this
            simp only at h
            linarith
          rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩
          · exfalso; linarith
          have ha := sigA_ne (col := w.1.col) hkt (D.lead' k).1 (mem_half.1 hg).1 (mem_half.1 hg).2
          have hσ : σ = 0 := by
            have := o1.1
            rw [i1, sub_self] at this
            exact (mul_eq_zero.1 this.symm).resolve_right ha
          by_cases hσ' : σ' = 0
          · right
            have := o2.1
            rw [hσ', zero_mul] at this
            exact ⟨i1, sub_eq_zero.1 this⟩
          exfalso
          have hg' := P.back hk (by omega) (mem_half.1 hg).1
          have := high g hg' k hk (by omega)
          rcases V1 g hg with h | h | ⟨-, -, o⟩
          · simp only at h; linarith
          · exact c1 (by rw [hσ]; exact lt_of_le_of_ne s0' (Ne.symm hσ')) h
          · have := o.1
            rw [i1, sub_self, one_mul] at this
            exact ha this.symm
        · obtain ⟨e1, e2⟩ := G.ray mp hg one_pos s0 o o1
          subst e2
          have hσ' : σ' = 1 := by
            by_contra hne
            have := c2 (by rw [← e1]; exact lt_of_le_of_ne s1' hne)
            simp only at h
            linarith
          rcases ih with ⟨i1, -⟩ | ⟨i1, -⟩
          · refine .inl ⟨i1, ?_⟩
            have e3 := o1.2
            have e4 := o2.2
            rw [← e1] at e3
            rw [hσ'] at e4
            linarith
          · exfalso
            have := o.1
            rw [i1, sub_self, one_mul] at this
            exact sigA_ne (col := w.1.col) hkt (D.lead' k).1 (mem_half.1 mp).1 (mem_half.1 mp).2 this.symm
  obtain ⟨a1, a2⟩ := P.mv j1 j2.le hf
  have ho' : Own b' (plc r α c j f).1 := by rw [a2]; exact ho
  have pt : plc r α c j l' = signalFor w.1.col (plc r α c j) b' Ξ f := Gv.reads.point
  rcases inv j j1 le_rfl with ⟨i1, -⟩ | ⟨i1, -⟩
  · have h2 := (geo_of hj' D.even (by omega) (D.lead' j).1).le (mem_half.2 ⟨a1, ho'⟩)
    rw [pt, signal_at] at i1
    simp only at i1
    linarith
  · exact point_off (Ξ := Ξ) hj' (D.lead' j).1 a1 ho' (by rw [← pt]; exact i1)

/-- **There is no early leg.** -/
theorem no_early : False := by
  have F := P.still.field
  have D := F.duo
  have H := P.still.held
  have := P.le₀; have := P.h1; have := P.h2; have := P.h3
  have n8 := F.n8
  have hv := F.team (show s ≤ v by omega) (by omega)
  have nm := P.no_moves
  have N : ∀ {x y}, x ≠ y → Foll w.1.n (plc r α c v x).1 → Foll w.1.n (plc r α c v y).1 → ∀ k, v ≤ k → k ≤ t → Near r α c k x y :=
    fun hxy hx hy k k1 k2 => P.near hxy hx hy (P.old_all hx) (P.old_all hy) (fun j j1 j2 => nm j j1 j2 _ hx)
      (fun j j1 j2 => nm j j1 j2 _ hy) k1 k2
  -- a follower of another colour
  obtain ⟨q, hq, hqc⟩ : ∃ q, Foll w.1.n (plc r α c v q).1 ∧ w.1.col g₁ ≠ w.1.col q := by
    obtain ⟨q, q', h1, h2, h3⟩ := P.serve.two
    by_cases hc : w.1.col g₁ = w.1.col q
    · exact ⟨q', h2, fun h => h3 (hc.symm.trans h)⟩
    · exact ⟨q, h1, hc⟩
  have hqn : ¬ ((plc r α c v q).2 = Y ∨ (plc r α c v q).2 = Y - below w.1.col q) := fun h =>
    hqc (near_top (N (fun e' => hqc (by rw [e'])) P.f₁ hq v le_rfl P.h2.le) P.y₁ h).2
  have hoq : Own b' (plc r α c v q).1 := (half_or F (t := v) (plc r α c v q).1).resolve_left fun ho => hqn (.inl (P.flat hq ho).1)
  have pt : plc r α c v l' = signalFor w.1.col (plc r α c v) b' Y q := by
    rcases (P.serve.foll q hq).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, hop, h, -⟩
    · exact absurd h hqn
    · obtain rfl := own_unique (D.lead' v).1 hp.1 (hv.onCol hq) hoq hop
      obtain rfl := hv.lead_one (D.lead' v) hp
      exact h
  -- the others of the other half wait on `Y`
  have onY : ∀ g, Foll w.1.n (plc r α c v g).1 → Own b' (plc r α c v g).1 → g ≠ q → (plc r α c v g).2 = Y ∧ w.1.col g₁ = w.1.col g := by
    intro g hg hog hne
    have hg₁ : g₁ ≠ g := fun e' => D.ne (own_unique (D.lead v).1 (D.lead' v).1 (hv.onCol hg) (e' ▸ P.o₁) hog)
    exact near_top (N hg₁ P.f₁ hg v le_rfl P.h2.le) P.y₁ ((P.one_of hg hq hog hoq hne).resolve_right hqn)
  have Gv := geo_of hv D.even (by omega) (D.lead' v).1
  have mq : q ∈ halfOf (plc r α c v) b' := mem_half.2 ⟨hq, hoq⟩
  obtain ⟨p, mp, hpq⟩ := Gv.other q
  obtain ⟨hp, hop⟩ := mem_half.1 mp
  obtain ⟨hpY, hpc⟩ := onY p hp hop hpq
  have lp : ∀ k, v ≤ k → k ≤ t → Y + 1 ≤ lv r α c k p := fun k k1 k2 => by
    have h1 := abs_le.1 (P.still.span (P.old_all hp) k1 le_rfl k2 P.h2.le P.h3.le fun j j1 j2 => nm j j1 j2 _ hp)
    have h2 := below_ge w.1.col p
    have h3 : lv r α c v p = Y + below w.1.col p := by unfold lv; rw [hpY]
    linarith [h1.1]
  have lall : ∀ g, Foll w.1.n (plc r α c v g).1 → Own b' (plc r α c v g).1 → Y + 3 / 4 ≤ lv r α c v g := by
    intro g hg hog
    by_cases hgq : g = q
    · subst hgq
      have h1 := abs_le.1 ((N hpq hp hq v le_rfl P.h2.le).2 fun e' => hqc (hpc.trans e'))
      have h2 := below_ge w.1.col p
      have h3 : lv r α c v p = Y + below w.1.col p := by unfold lv; rw [hpY]
      linarith [h1.2]
    · have h2 := below_ge w.1.col g
      have h3 : lv r α c v g = Y + below w.1.col g := by unfold lv; rw [(onY g hg hog hgq).1]
      linarith
  obtain ⟨S, hS⟩ : ∃ S, S = -(Real.sign b') := ⟨_, rfl⟩
  have side : ∀ {k g}, s ≤ k → k ≤ T → g ∈ halfOf (plc r α c k) b' → 0 < S * sigA w.1.col (plc r α c k) b' g := by
    intro k g k1 k2 hg
    rw [hS]; exact side_pos (F.team k1 k2) (D.lead' k).1 D.b0' hg
  have off : (plc r α c v l').1 ≠ b' := by rw [pt]; exact point_off hv (D.lead' v).1 hq hoq
  -- the other leader does not turn home
  have inv : ∀ k, v ≤ k → k ≤ t → (0 < S * ((plc r α c k l').1 - b') ∧ 0 < S * ((tgt r α c k l').1 - b')) ∧
      (plc r α c k l').2 ≤ Y ∧ (tgt r α c k l').2 ≤ Y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have low := P.other_low
      obtain ⟨u, u1, u2, u3, u4, h | ⟨X, g, hg, σ, σ', β, s0, s1, s0', s1', b0, b1, o1, o2, c2⟩⟩ :=
        prior F.symm P.e₂ (by omega) P.h1 (by omega)
      · exact absurd h.1 off
      have m0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith
      have m1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith
      have hX : X ≤ Y := (Gv.circle hg m0 m1 o2 (Gv.pos q mq) (Gv.norm q mq) (by rw [pt, signal_at]; simp only; ring)
        (by rw [pt, signal_at])).1
      have sg := side (show s ≤ v by omega) (by omega) hg
      have hσ' : σ' ≠ 0 := by
        intro h0
        have hσ : 0 < σ := by
          refine lt_of_le_of_ne s0 fun h => off ?_
          have := o2.1
          rw [h0, ← h] at this
          linarith
        have h1 := c2 (by rw [h0]; exact hσ)
        obtain ⟨g1, g2⟩ := mem_half.1 hg
        have g1' := foll_at F (show s ≤ v by omega) (by omega) (show s ≤ u by omega) (by omega) g1
        have tb : (tgt r α c v l').1 = b' := by have := o1.1; rw [h0, zero_mul] at this; linarith
        have h2 := (cap F H (U := (plc r α c u g).2 + 1 / 2) (show s ≤ u by omega) u2.le (by omega) g1' (fun j a1 a2 hL => ?_) (by linarith)
          (F.up P.e₁ (by omega) (by omega) g1')).1
        · have h3 := lall g g1 g2
          unfold lv at h3
          linarith
        · have a3 : j ≠ u := fun e' => (F.team (show s ≤ u by omega) (by omega)).not_foll (D.lead' u) (looks_same (e' ▸ hL.2.1.1) u3 ▸ g1')
          obtain ⟨y1, β', -, -, y2⟩ := way_on D (i := l') a2.le fun i a4 a5 => u4 i (by omega) a5
          refine off ?_
          rw [y2]; unfold partWay; simp only
          rw [hL.2.2 b' l' (D.lead' j), ← y1, tb]; ring
      have hσ0 : 0 < σ' := lt_of_le_of_ne s0' (Ne.symm hσ')
      have e1 := o1.1
      have e2 := o2.1
      have m2 : 0 < σ + β * (σ' - σ) := lt_of_le_of_ne m0 fun h => off (by rw [← h, zero_mul] at e2; linarith)
      refine ⟨⟨?_, ?_⟩, low, (Gv.band hg s0' s1' o1).1.trans hX⟩
      · rw [e2]; have := mul_pos m2 sg; linarith
      · rw [e1]; have := mul_pos hσ0 sg; linarith
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      rcases D.one k l' with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, -, x1, -⟩
      · rw [x2]
        have e1 : (plc r α c (k + 1) l').1 = (plc r α c k l').1 + β * ((tgt r α c k l').1 - (plc r α c k l').1) := by rw [x1]; rfl
        have e2 : (plc r α c (k + 1) l').2 = (plc r α c k l').2 + β * ((tgt r α c k l').2 - (plc r α c k l').2) := by rw [x1]; rfl
        refine ⟨⟨?_, i2⟩, by rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 i4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i3)], i4⟩
        have : S * ((plc r α c (k + 1) l').1 - b') = (1 - β) * (S * ((plc r α c k l').1 - b')) + β * (S * ((tgt r α c k l').1 - b')) := by
          rw [e1]; ring
        rw [this]
        rcases b0.eq_or_lt with h | h
        · rw [← h]; linarith
        · have := mul_pos h i2
          have := mul_nonneg (sub_nonneg.2 b1) i1.le
          linarith
      · rw [x1]
        have hkt := F.team (show s ≤ k by omega) (by omega)
        have G := geo_of hkt D.even (by omega) (D.lead' k).1
        rcases look_view F.symm (show s ≤ k by omega) (by omega) hl with ⟨X, -, V1, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, c1, c2, -⟩ |
          ⟨c1, c2⟩
        swap
        · rw [c1, mul_zero] at i1; exact absurd i1 (lt_irrefl _)
        have q1 := G.band hg s0 s1 o1
        have hσ : 0 < σ := lt_of_le_of_ne s0 fun h => by
          rw [o1.1, ← h, zero_mul, mul_zero] at i1; exact absurd i1 (lt_irrefl _)
        have hle : σ ≤ σ' := by
          by_contra hlt
          push Not at hlt
          have h1 := c2 hlt
          simp only at h1
          obtain ⟨a1, a2⟩ := P.mv hk (by omega) hp
          have mpk : p ∈ halfOf (plc r α c k) b' := mem_half.2 ⟨a1, by rw [a2]; exact hop⟩
          rcases V1 p mpk with h | h | ⟨h, -, o⟩
          · simp only at h
            have hb := below_ge w.1.col p
            by_cases hpg : p = g
            · subst hpg; linarith
            · have h2 := abs_le.1 (N hpg hp (P.back hk (by omega) (mem_half.1 hg).1) k hk (by omega)).1
              unfold lv at h2
              linarith [h2.2]
          · simp only at h
            have := lp k hk (by omega)
            unfold lv at this
            linarith
          · obtain ⟨-, e2⟩ := G.ray mpk hg one_pos s0 o o1
            subst e2
            simp only at h
            linarith
        refine ⟨⟨i1, ?_⟩, i3, ?_⟩
        · rw [o2.1]
          have := mul_pos (hσ.trans_le hle) (side (show s ≤ k by omega) (by omega) hg)
          linarith
        · have := mul_le_mul_of_nonneg_right hle (G.pos g hg).le
          have e1 := o1.2
          have e2 := o2.2
          linarith
  have h1 := (inv t P.h2.le le_rfl).1.1
  rw [P.last.2.2 b' l' (D.lead' t), sub_self, mul_zero] at h1
  exact absurd h1 (lt_irrefl _)

end EarlyLeg

/-! ## After a last signal -/

/-- **After a last signal no leader leaves its base column.**  Three epochs after the start of a stretch in which every signal is right
and held and every last signal is read under the own rank of its reader. -/
theorem Still.stays (S : Still r α c e b b' l l' s T) {m₀ m₁ m₂ t : ℕ} (E₁ : r.Epoch s m₀) (E₂ : r.Epoch m₀ m₁) (E₃ : r.Epoch m₁ m₂)
    (h1 : m₂ ≤ t) {i : Fin w.1.n} (ht : t < T) (L : LastSignal r α c t i) :
    ∀ k, t ≤ k → k ≤ T → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := by
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  by_contra hcon
  push Not at hcon
  have hex : ∃ k, t ≤ k ∧ k ≤ T ∧ ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β := hcon
  obtain ⟨k1, k2, β, p, hp, hne⟩ := Nat.find_spec hex
  have hmin := fun {k : ℕ} (hk : k < Nat.find hex) => Nat.find_min hex hk
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  rw [← hk] at k1 k2 hp hne hmin
  have on : ∀ j, t ≤ j → j < k → ∀ β p, Leads (plc r α c j) β p → (plc r α c j p).1 = β := fun j j1 j2 β p hp => by
    by_contra hx
    exact hmin j2 ⟨j1, by omega, β, p, hp, hx⟩
  have hkt : t ≠ k := fun h => hne (L.2.2 β p (h ▸ hp) ▸ by rw [h])
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + 1 := ⟨k - 1, by omega⟩
  have main : ∀ {b b' l l'}, Still r α c e b b' l l' s T → (plc r α c (k₁ + 1) l).1 ≠ b → False := by
    intro b b' l l' S n1
    have F := S.field
    have D := F.duo
    have n8 := F.n8
    obtain ⟨v, Y, v1, v2, v3, stay, Sv, g₁, g1, g2, g3⟩ := leaves F E₃ (by omega) (show m₂ ≤ k₁ by omega) (by omega)
      (on k₁ (by omega) (Nat.lt_succ_self _) b l (D.lead k₁)) n1
    have hv := F.team (show s ≤ v by omega) (by omega)
    rcases Nat.lt_or_ge v t with h | h
    · -- the leg is older than the last signal
      have hex' : ∃ j, v ≤ j ∧ ∃ g, LastSignal r α c j g := ⟨t, h.le, i, L⟩
      obtain ⟨j1, g, hg⟩ := Nat.find_spec hex'
      have hm : Nat.find hex' ≤ t := Nat.find_min' hex' ⟨h.le, i, L⟩
      have hvj : v ≠ Nat.find hex' := fun e' => by
        have q := hg.2.1.1
        rw [← e'] at q hg
        exact hv.not_foll (D.lead v) (looks_same q v3 ▸ hg.1)
      exact EarlyLeg.no_early (m₀ := m₀) (m₁ := m₁) (v := v) (t := Nat.find hex') (Y := Y) (g₁ := g₁) (i := g)
        ⟨S, E₁, E₂, v1, by omega, by omega, fun k a1 a2 => stay k a1 (by omega), Sv, g1, g2, g3, hg,
          fun j a1 a2 g hL => Nat.find_min hex' a2 ⟨a1, g, hL⟩⟩
    · -- the leg is newer: both leaders are on their base columns at its *Look*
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
  have F := S.field
  have D := F.duo
  have hT := F.team (show s ≤ k₁ + 1 by omega) k2
  have hβ : β = b ∨ β = b' := by
    have n := D.ne
    rcases (base_even D.even).1 hp.1 with h | h <;> rcases (base_even D.even).1 (D.lead 0).1 with h' | h' <;>
      rcases (base_even D.even).1 (D.lead' 0).1 with h'' | h'' <;> rw [h, h', h''] <;> first | exact absurd (h'.trans h''.symm) n | simp
  rcases hβ with rfl | rfl
  · obtain rfl := hT.lead_one (D.lead _) hp
    exact main S hne
  · obtain rfl := hT.lead_one (D.lead' _) hp
    exact main S.symm hne

/-! ## Late in a stretch -/

/-- **A signal after a last signal needs a foreign rank before it**, even `n ≥ 8`, under `LateHeld`: if, late in a stretch, a follower
obeyed a last signal at the time `t` and at a later time `t'` some leader is off its base column, then an earlier last signal of the
stretch was read under a rank that is not the own rank of its reader. -/
theorem foreign_before (hH : LateHeld) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m m' T, r.EpochsBetween C s m → r.EpochsBetween 3 m m' → m' ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t t' g β p, m' ≤ t → t < t' → t' ≤ T → LastSignal r α c t g → Leads (plc r α c t') β p → (plc r α c t' p).1 ≠ β →
      ∃ u i, m ≤ u ∧ u < t' ∧ LastSignal r α c u i ∧ ¬ OwnRank r α c u i := by
  obtain ⟨C, hH⟩ := hH
  refine ⟨C, fun δ hδ w hn ho h2 r hr α c hF s m m' T E E' hmT hyp t t' g β p h1 h3 h4 hL hp hne => ?_⟩
  have a0 := epochs_le E
  have a1 := epochs_le E'
  by_contra hcon
  push Not at hcon
  have H : AllHeld r α c m T := hH δ hδ w hn ho h2 r hr α c hF s m T E (by omega) hyp
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  obtain ⟨m₀, E₁, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₁, E₂, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₂, E₃, E', -⟩ := Sys.split_epoch E'
  have a2 := epochs_le E'
  have S : Still r α c e b b' l l' m t' := ⟨F.mono a0 h4, H.mono le_rfl h4, fun u i c1 c2 hu => hcon u i c1 c2 hu⟩
  exact hne (S.stays E₁ E₂ E₃ (by omega) h3 hL t' h3.le le_rfl β p hp)

/-- **Every late last signal is read with the own rank**, even `n ≥ 8`: STATED, OPEN.  `SevenLateClear.LateRank` asks it only of the
closest follower of a half. -/
def LateOwn : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g

/-- `LateOwn` contains `LateRank`. -/
theorem lateRank_of_own (hO : LateOwn) : LateRank := by
  obtain ⟨C, h⟩ := hO
  exact ⟨C, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp u g b l a1 a2 _ _ hL =>
    h δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp u g a1 a2 hL⟩

/-- **`LateStill` from `LateHeld` and `LateOwn`**, both open. -/
theorem lateStill_of (hH : LateHeld) (hO : LateOwn) : LateStill := by
  obtain ⟨C, h1⟩ := foreign_before hH
  obtain ⟨C', h2⟩ := hO
  refine ⟨C' + C + 3, fun δ hδ w hn ho hc r hr α c hF s m T hE hmT hyp t t' g f a1 a2 a3 hL hf hM β p hp => ?_⟩
  by_contra hne
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add (C' + C) hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  have htt : t ≠ t' := fun e' => hne (by subst e'; exact hL.2.2 β p hp)
  obtain ⟨u, i, u1, u2, hu, hno⟩ := h1 δ hδ w hn ho hc r hr α c hF s m₁ m T (epochs_fewer E₁ (by omega)) E₂ hmT hyp t t' g β p a1
    (by omega) a3.le hL hp hne
  exact hno (h2 δ hδ w hn ho hc r hr α c hF s m₁ T (epochs_fewer E₁ (by omega)) (by omega) hyp u i u1 (by omega) hu)

/-- **`LateStill` from `LateRight` and `LateOwn`**, both open. -/
theorem lateStill_of_right (hR : LateRight) (hO : LateOwn) : LateStill :=
  lateStill_of (lateHeld_of_rank hR (lateRank_of_own hO)) hO

/-- **The conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8` follows from `LateRight` and `LateOwn`**, both open. -/
theorem over_of_own (hR : LateRight) (hO : LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u :=
  over_of_right hR (lateStill_of_right hR hO)

end runs

end SevenStillSignals

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
