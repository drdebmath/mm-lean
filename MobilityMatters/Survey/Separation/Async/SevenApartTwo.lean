module

public import MobilityMatters.Survey.Separation.Async.SevenLiftedSignals
public import MobilityMatters.Survey.Separation.Async.SevenHeldService

@[expose] public section

/-!
# Separation in ASYNC, our revised program (seventh revision): a rise while the leader is on a leg, two colours

Hub task #7254, continues #7245 (`SevenLiftedSignals.lean`: `Overlap`, `LateApartTwo`).  Even `n ≥ 8`, at most two colours, stretches with
only good views in which the leaders stay inside.

**Result.**  `LateApartTwo` is NEITHER PROVED NOR REFUTED.  Proved is the state that a late `Overlap` needs (`overlap_needs`), and from it
that `LateApartTwo` follows from two open statements (`lateApartTwo_of`).

The program is OUR REVISED PROGRAM (`RevisedSeven.lean`, #7113), not the printed one.  Source of the problem and of the signals:
[Flocchini2025Separation], Theorem 2, pp. 186-189; signals pp. 187-188; LAST SIGNAL p. 188.  The paper has no statement of this
form: all statements below are ours.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| ours, first lemma asked for in #7254 | `rise_last` | PROVED: one epoch after the start of the stretch every pending rise of a follower comes from a last signal obeyed in the stretch, so no rise is older than the stretch |
| ours | `start_view` | PROVED: what a leader sees when it starts a leg while both leaders are on their base columns |
| ours | `past_of`, `Past.no_mix`, `Past.no_two` | PROVED: two followers with old targets |
| ours | `leg_needs` | PROVED: a leg after a last signal needs `Pending` or `Lone` at that signal |
| ours, item (1) of the brief | `overlap_needs` | PROVED: two epochs after the start, an `Overlap` needs a last signal that is `Early`, `Pending` or `Lone` |
| ours | `overlap_held` | PROVED (CONDITIONAL: `AllHeld` in the stretch): then `Early` or `Lone` |
| ours, items (2), (3) | `LateSettled` | STATED ONLY, open: late last signals are neither `Early` nor `Lone` |
| ours | `lateApartTwo_of` | PROVED (CONDITIONAL: `LateHeld`, `LateSettled`, both open) |
| ours | `lateRightTwo_of_settled` | PROVED (CONDITIONAL: `LateHeld`, `LateSettled`, both open) |

The lemmas on runs have the hypothesis `Field` (`SevenHeldSignals.lean`): two leaders, even `n ≥ 8`, near targets, no waiting or home row,
good views.  `field_of` gives it in every stretch of `LateApartTwo`.

**Words.**  At a last signal all leaders *stand* on their base columns.  It is `Early` if the target of some leader is already off its
base column; `Pending` if some follower is still on its way from a signal; `Lone` if its reader is the only follower of its colour and
took the other rank for its own.

**Limits.**  A last signal that is `Early` because of the leader of the reader's own half IS an `Overlap`.  So `LateSettled` contains a
part of what `LateApartTwo` says, and `lateApartTwo_of` is a reduction, not a proof.  What is gained: a rise and a later leg need no
separate treatment, only the state at one last signal counts.  It is not shown that `LateApartTwo` gives `LateSettled` back.

**Why.**  Take the last one of the last signals before the first leg, with reader `i`.  If it is not `Early` and not `Pending`, every
other follower rests or has a target from a last signal, and gets no new one until the leg starts.  The leader that starts sees every
follower on one height `X` or on its row under `X`, and one on `X`.  Of two old targets, the later reader saw the other follower
within `1/4` of its row, and exactly on it if the ranks differ.  This leaves no room for one follower on `X` and another on its row, nor
for two colours on `X`.  So all others wait on `X` with one colour, `i` is alone in its colour, and it read the other rank.

**Search, before the proof** (exact integer vectors over a cyclotomic basis, no tolerance; about 17 CPU-minutes, `n = 8, 10`, two
colours; no proof).  597441 last signals.  A leg followed 13 `Pending` ones and 1 `Early` one, all in the first epoch and from
planted states, and none of the others.  From idle starts, the only ones a run reaches at time 0, there were 4 `Early` signals, all
in the first epoch, with no leg after them.  Only 49 `Lone` signals were met, all in the first epoch.  No late `Overlap` was found.  Planted
states alone say nothing about late times.  Control: with `n = 6` the program finds the homecoming of #7160.

**Left.**
1. No late last signal is `Early`: the leader looked from its base column before the last signal and has not started, or has started
   and is not away yet; the signals of the other half in between must be followed.
2. No late last signal is `Lone`: this needs the heights of the leaders or the history of the reader.
3. `LateHeld` (`SevenHeldSignals.lean`), which excludes `Pending`.
4. Three colours or more: `Past.no_mix` and `Past.no_two` use the two rows `3/2` and `5/2`.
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

namespace SevenApartTwo

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (last_look gate_both)
open SevenLastThenSignal (last_such)
open SevenHeldSignals (Field LateHeld field_of)
open SevenHeldService (AllHeld OnSignal way_on foll_at rest_or last_clear look_view below_ge)
open SevenLiftedSignals (Overlap LateApartTwo LateRightTwo lateRightTwo_of)

/-! ## Two followers between a last signal and the start of a leg, in numbers -/

section numbers

/-- **Two followers since the later one of their last *Looks***, rows `A` and `B` below the level: the first one is at `x` at that
time, at `x₀` at the last signal and at `x₁` when the leg starts; the second one looked then, read the row `W` below `Z`, and is at `y₀` and `y₁`.
The first one goes one way all the time, by `1/2` at most; the second one stays within `1/4` of the row that it read. -/
structure Later (A B x x₀ x₁ y y₀ y₁ : ℝ) : Prop where
  read : ∃ Z W : ℝ, (W = 3 / 2 ∨ W = 5 / 2) ∧ |x - (Z - A)| ≤ 1 / 4 ∧ (W ≠ A → x = Z - A) ∧ |y - (Z - W)| ≤ 1 / 4 ∧
    |y₀ - (Z - W)| ≤ 1 / 4 ∧ |y₁ - (Z - W)| ≤ 1 / 4
  half : |x₁ - x| ≤ 1 / 2
  way : (x ≤ x₀ ∧ x₀ ≤ x₁) ∨ (x₁ ≤ x₀ ∧ x₀ ≤ x)
  way' : (y ≤ y₀ ∧ y₀ ≤ y₁) ∨ (y₁ ≤ y₀ ∧ y₀ ≤ y)

/-- What is known about two followers `x`, `y` that did not get the last signal: one of them rests since then, or `Later`. -/
def Past (A B x₀ x₁ y₀ y₁ : ℝ) : Prop :=
  (x₁ = x₀ ∧ |y₁ - y₀| ≤ 1 / 2) ∨ (y₁ = y₀ ∧ |x₁ - x₀| ≤ 1 / 2) ∨ (∃ x y, Later A B x x₀ x₁ y y₀ y₁) ∨
    ∃ x y, Later B A y y₀ y₁ x x₀ x₁

variable {A B x₀ x₁ y₀ y₁ Z X : ℝ}

/-- **No two of the others are apart**, one on `X` and one on its row under `X`. -/
theorem Past.no_mix (P : Past A B x₀ x₁ y₀ y₁) (hA : A = 3 / 2 ∨ A = 5 / 2) (hB : B = 3 / 2 ∨ B = 5 / 2)
    (h1 : |x₀ - (Z - A)| ≤ 1 / 4) (h2 : |y₀ - (Z - B)| ≤ 1 / 4) (e1 : x₁ = X) (e2 : y₁ = X - B) : False := by
  rw [abs_le] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rcases P with ⟨a, b⟩ | ⟨a, b⟩ | ⟨x, y, ⟨Y, W, hW, a1, a2, a3, a4, a5⟩, b, c, d⟩ | ⟨x, y, ⟨Y, W, hW, a1, a2, a3, a4, a5⟩, b, c, d⟩
  · rw [abs_le] at b; rcases hA with rfl | rfl <;> linarith [b.1, b.2]
  · rw [abs_le] at b; rcases hA with rfl | rfl <;> linarith [b.1, b.2]
  all_goals
    rw [abs_le] at a1 a3 a4 a5 b
    obtain ⟨a1, a1'⟩ := a1
    obtain ⟨a3, a3'⟩ := a3
    obtain ⟨a4, a4'⟩ := a4
    obtain ⟨a5, a5'⟩ := a5
    obtain ⟨b, b'⟩ := b
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hW with rfl | rfl <;>
      first
        | (rcases c with ⟨c, c'⟩ | ⟨c, c'⟩ <;> linarith)
        | (have a2 := a2 (by norm_num); rcases c with ⟨c, c'⟩ | ⟨c, c'⟩ <;> linarith)

/-- **All of the others that wait on `X` have one colour**, if at the last signal one of the two was exactly on its row. -/
theorem Past.no_two (P : Past (3 / 2) (5 / 2) x₀ x₁ y₀ y₁) (h1 : |x₀ - (Z - 3 / 2)| ≤ 1 / 4) (h2 : |y₀ - (Z - 5 / 2)| ≤ 1 / 4)
    (h3 : x₀ = Z - 3 / 2 ∨ y₀ = Z - 5 / 2) (e1 : x₁ = X) (e2 : y₁ = X) : False := by
  have key : 3 / 4 ≤ x₀ - y₀ := by
    rw [abs_le] at h1 h2
    rcases h3 with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases P with ⟨a, b⟩ | ⟨a, b⟩ | ⟨x, y, ⟨Y, W, hW, a1, a2, a3, a4, a5⟩, b, c, d⟩ | ⟨x, y, ⟨Y, W, hW, a1, a2, a3, a4, a5⟩, b, c, d⟩
  · rw [abs_le] at b; linarith [b.1, b.2]
  · rw [abs_le] at b; linarith [b.1, b.2]
  all_goals
    rw [abs_le] at a1 a3 a4 a5 b
    obtain ⟨a1, a1'⟩ := a1
    obtain ⟨a3, a3'⟩ := a3
    obtain ⟨a4, a4'⟩ := a4
    obtain ⟨a5, a5'⟩ := a5
    obtain ⟨b, b'⟩ := b
    rcases hW with rfl | rfl <;>
      first
        | (rcases c with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases d with ⟨d, d'⟩ | ⟨d, d'⟩ <;> linarith)
        | (have a2 := a2 (by norm_num); rcases c with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases d with ⟨d, d'⟩ | ⟨d, d'⟩ <;> linarith)

end numbers

/-! ## One *Look*: a last signal, with the followers of the other colour -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ : ℝ} {z : ℝ × ℝ}

/-- **The follower `i` obeys a last signal under `Ξ` and takes `k` for its own rank**; `z` is its new target.  All others are within
`1/4` of their true rows, and those of another rank than `k` are **exactly** on them; place and target of `i` are within `1/4` of
the row of rank `k`. -/
structure Takes (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  near : ∀ g, Foll n (x g).1 → g ≠ i → |(x g).2 - (Ξ - below col g)| ≤ 1 / 4
  exact' : ∀ g, Foll n (x g).1 → g ≠ i → rk (palette col) (col g) ≠ k → (x g).2 = Ξ - below col g
  own : |(x i).2 - (Ξ - (k + 1 / 2))| ≤ 1 / 4
  aim : |z.2 - (Ξ - (k + 1 / 2))| ≤ 1 / 4

/-- **Every last signal is of this kind**, for some `Ξ` and `k`. -/
theorem takes_of (h : Team x col e) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, Takes col x i z Ξ k := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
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
  have ho := (hR.1.1.2.1 _ mi hi).1
  rw [oi, abs_le] at ho
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have goal : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → t.2 = R + θ → (∀ g, Foll n (x g).1 → g ≠ i → col g ≠ k →
      off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = 0) → ∃ Ξ k, Takes col x i z Ξ k := by
    intro θ t1 t2 ht hex
    have b1' := sub_nonneg.2 b1
    refine ⟨Ξ + (x i).2, rk (palette col) k, rk_pos hk, rk_le _ _, fun g hg hgi => ?_, fun g hg hgi hne => ?_, ?_, ?_⟩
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
  · -- it goes to its row, so it is off its row, and all that are off their rows have its colour
    refine goal 0 (by norm_num) (by norm_num) (by rw [ht, add_zero]) fun g hg hgi hne => ?_
    by_contra hx
    refine hne (hR.1.2 _ (mem hgi) _ mi hg hi hx fun h0 => stay ?_)
    rw [oi] at h0
    rw [ht, show R = 0 by linarith]

end look

/-! ## From a last signal to the start of a leg -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **An early leg**: at the time `t` the target of some leader is off its base column. -/
def Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β

/-- **A signal that was let go**, if `t` is the time of a last signal: some follower is still on its way from a signal, obeyed at the
time `s` or later. -/
def Pending (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s t : ℕ) : Prop :=
  ∃ g, Foll w.1.n (plc r α c t g).1 ∧ OnSignal r α c s t g

/-- **A lone follower that takes a wrong rank**: no other follower has the colour of `i`, and the last signal that `i` obeys at the time
`t` is read under a rank `k` that is not its own. -/
def Lone (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop :=
  (∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ i → w.1.col g ≠ w.1.col i) ∧
    ∃ Ξ k, Takes w.1.col (plc r α c t) i (tgt r α c (t + 1) i) Ξ k ∧ k ≠ rk (palette w.1.col) (w.1.col i)

section way

variable (D : Duo r α c e b b' l l')

include D

/-- Without a new target a robot goes towards the old one, or has stopped. -/
theorem drift {g : Fin w.1.n} {a t : ℕ} (h : a ≤ t) (hn : ∀ k, a ≤ k → k < t → ¬ Moves r α c k g) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c t g).2 = (plc r α c a g).2 + β * ((tgt r α c a g).2 - (plc r α c a g).2)) ∧
      ((tgt r α c t g).2 = (tgt r α c a g).2 ∨ (tgt r α c t g).2 = (plc r α c t g).2) := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨⟨0, le_rfl, zero_le_one, by ring⟩, .inl rfl⟩
  | succ t h ih =>
    obtain ⟨⟨β, b0, b1, i1⟩, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    rcases D.one t g with ⟨β', b0', b1', x1, x2⟩ | ⟨hl, -, x1, -⟩
    · have y1 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β' * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [x1]; rfl
      rcases i2 with i2 | i2
      · refine ⟨⟨β + β' * (1 - β), by nlinarith, by nlinarith, ?_⟩, .inl (by rw [x2, i2])⟩
        rw [y1, i2, i1]; ring
      · have : (plc r α c (t + 1) g).2 = (plc r α c t g).2 := by rw [y1, i2]; ring
        exact ⟨⟨β, b0, b1, by rw [this, i1]⟩, .inr (by rw [x2, i2, this])⟩
    · refine ⟨⟨β, b0, b1, by rw [x1, i1]⟩, .inr ?_⟩
      rw [x1]
      by_contra hx
      exact hn t h (by omega) ⟨hl, fun e' => hx (by rw [e'])⟩

/-- Without a new target a robot goes one way. -/
theorem one_way {g : Fin w.1.n} {a t t' : ℕ} (h : a ≤ t) (h' : t ≤ t') (hn : ∀ k, a ≤ k → k < t' → ¬ Moves r α c k g) :
    ((plc r α c a g).2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ (plc r α c t' g).2) ∨
      ((plc r α c t' g).2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ (plc r α c a g).2) := by
  obtain ⟨⟨β, b0, b1, i1⟩, i2⟩ := drift D h fun k a1 a2 => hn k a1 (by omega)
  obtain ⟨⟨β', b0', b1', j1⟩, -⟩ := drift D h' fun k a1 a2 => hn k (by omega) a2
  generalize (plc r α c a g).2 = A at *
  generalize (plc r α c t g).2 = B at *
  generalize (plc r α c t' g).2 = C at *
  generalize (tgt r α c a g).2 = G at *
  rcases i2 with i2 | i2
  · rw [i2] at j1
    have e1 : B - A = β * (G - A) := by rw [i1]; ring
    have e2 : C - B = β' * (1 - β) * (G - A) := by rw [j1, i1]; ring
    have p := mul_nonneg b0' (sub_nonneg.2 b1)
    rcases le_total A G with hh | hh
    · exact .inl ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 hh)], by nlinarith [mul_nonneg p (sub_nonneg.2 hh)]⟩
    · exact .inr ⟨by nlinarith [mul_nonneg p (sub_nonneg.2 hh)], by nlinarith [mul_nonneg b0 (sub_nonneg.2 hh)]⟩
  · have e2 : C = B := by rw [j1, i2]; ring
    rw [e2]
    rcases le_total A B with hh | hh
    · exact .inl ⟨hh, le_rfl⟩
    · exact .inr ⟨le_rfl, hh⟩

end way

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- A last signal in a run. -/
theorem takes_at {u : ℕ} {g : Fin w.1.n} (h1 : s ≤ u) (h2 : u ≤ T) (hL : LastSignal r α c u g) :
    ∃ Ξ k, Takes w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k := by
  obtain ⟨-, -, hT⟩ := F.duo.look hL.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  exact takes_of (F.team h1 h2) q1 q2 hL.1 hT hL.2.1.2 hL.2.2

/-- After a last signal a follower stays within `1/4` of the row that it read, until it gets a new target. -/
theorem band {u t : ℕ} {g : Fin w.1.n} {Ξ : ℝ} {k : ℕ} (hl : r.Looks u g) (K : Takes w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ k)
    (h : u < t) (hn : ∀ k, u < k → k < t → ¬ Moves r α c k g) : |(plc r α c t g).2 - (Ξ - (k + 1 / 2))| ≤ 1 / 4 := by
  obtain ⟨⟨β, b0, b1, i1⟩, -⟩ := drift F.duo (show u + 1 ≤ t from h) fun k a1 a2 => hn k (by omega) a2
  rw [(F.duo.look hl).2.1] at i1
  have q1 := abs_le.1 K.own
  have q2 := abs_le.1 K.aim
  have b1' := sub_nonneg.2 b1
  rw [i1, abs_le]
  constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 q2.1), mul_nonneg b0 (sub_nonneg.2 q2.2),
    mul_nonneg b1' (sub_nonneg.2 q1.1), mul_nonneg b1' (sub_nonneg.2 q1.2)]

/-- **A signal never lifts**, and so an old rise is gone after one epoch: later a follower that is on its way up obeyed a last signal in
its last *Look*. -/
theorem rise_last {m u : ℕ} (E : r.Epoch s m) (h1 : m ≤ u) (h2 : u ≤ T) {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c u g).1)
    (hr : (plc r α c u g).2 < (tgt r α c u g).2) :
    ∃ v, s ≤ v ∧ v < u ∧ LastSignal r α c v g ∧ ∀ j, v < j → j < u → ¬ r.Looks j g := by
  have sm := E.1
  rcases rest_or F E h1 g with h | ⟨v, v1, v2, hM, hno, hn, -⟩ | h
  · rw [h] at hr; exact absurd hr (lt_irrefl _)
  swap
  · exact h
  exfalso
  have hg' := foll_at F (show s ≤ u by omega) h2 v1 (by omega) hg
  have hoff : ∃ β p, Leads (plc r α c v) β p ∧ (plc r α c v p).1 ≠ β := by
    by_contra hc
    push Not at hc
    exact hno ⟨hg', hM, hc⟩
  have := F.n8
  obtain ⟨q1, q2⟩ := F.quiet v v1 (by omega)
  obtain ⟨-, -, -, -, -, -, z2⟩ := gate_both (F.team v1 (by omega)) (by omega) F.duo.even q1 q2 hg' (F.duo.look hM.1).2.2 hM.2 hoff
  obtain ⟨y1, β, b0, b1, y2⟩ := way_on F.duo (i := g) (show v + 1 ≤ u from v2) fun k a1 a2 => hn k (by omega) a2
  rw [(F.duo.look hM.1).2.1] at y2
  have y3 : (plc r α c u g).2 = (plc r α c v g).2 + β * ((tgt r α c (v + 1) g).2 - (plc r α c v g).2) := by rw [y2]; rfl
  rw [y1, y3] at hr
  nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 z2)]

/-- What is pending for a follower at the time `t`: nothing, or a move of a last signal. -/
def Old (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s t : ℕ) (g : Fin w.1.n) : Prop :=
  tgt r α c t g = plc r α c t g ∨ ∃ u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < t → ¬ r.Looks j g

variable (hK : (palette w.1.col).card ≤ 2)

omit F in
include hK in
theorem below_or (g : Fin w.1.n) : below w.1.col g = 3 / 2 ∨ below w.1.col g = 5 / 2 := by
  have k1 := rk_pos (mem_palette w.1.col g)
  have k2 := (rk_le (palette w.1.col) (w.1.col g)).trans hK
  unfold below
  rcases (show rk (palette w.1.col) (w.1.col g) = 1 ∨ rk (palette w.1.col) (w.1.col g) = 2 by omega) with h | h <;> rw [h] <;> norm_num

/-- From an old target a follower moves by `1/2` at most. -/
theorem Old.half {t j : ℕ} {g : Fin w.1.n} (O : Old r α c s t g) (h2 : t ≤ j) (h3 : j ≤ T)
    (hn : ∀ k, t ≤ k → k < j → ¬ Moves r α c k g) : |(plc r α c j g).2 - (plc r α c t g).2| ≤ 1 / 2 := by
  rcases O with h | ⟨u, u1, u2, hL, u4⟩
  · obtain ⟨⟨β, -, -, i1⟩, -⟩ := drift F.duo h2 hn
    rw [i1, h]; norm_num
  · obtain ⟨Ξ, k, K⟩ := takes_at F u1 (by omega) hL
    have q1 := abs_le.1 (band F hL.2.1.1 K u2 fun k a1 a2 hM => u4 k a1 a2 hM.1)
    have q2 := abs_le.1 (band F hL.2.1.1 K (show u < j by omega) fun k a1 a2 hM => by
      rcases Nat.lt_or_ge k t with h | h
      · exact u4 k a1 h hM.1
      · exact hn k h a2 hM)
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]

include hK in
/-- **Two followers with old targets** at the time `t` that get no new target until `j` are as `Past` says. -/
theorem past_of {t j : ℕ} {x y : Fin w.1.n} (hxy : x ≠ y) (h1 : s ≤ t) (h2 : t ≤ j) (h3 : j ≤ T) (hx : Foll w.1.n (plc r α c t x).1)
    (hy : Foll w.1.n (plc r α c t y).1) (Ox : Old r α c s t x) (Oy : Old r α c s t y)
    (nx : ∀ k, t ≤ k → k < j → ¬ Moves r α c k x) (ny : ∀ k, t ≤ k → k < j → ¬ Moves r α c k y) :
    Past (below w.1.col x) (below w.1.col y) (plc r α c t x).2 (plc r α c j x).2 (plc r α c t y).2 (plc r α c j y).2 := by
  have rest : ∀ {g}, tgt r α c t g = plc r α c t g → (∀ k, t ≤ k → k < j → ¬ Moves r α c k g) →
      (plc r α c j g).2 = (plc r α c t g).2 := fun h hn => by
    obtain ⟨⟨β, -, -, i1⟩, -⟩ := drift F.duo h2 hn
    rw [i1, h]; ring
  have hx2 := Old.half F Ox h2 h3 nx
  have hy2 := Old.half F Oy h2 h3 ny
  -- the later one of the two is `y`
  have main : ∀ {x y : Fin w.1.n}, x ≠ y → Foll w.1.n (plc r α c t x).1 → (∀ k, t ≤ k → k < j → ¬ Moves r α c k x) →
      (∀ k, t ≤ k → k < j → ¬ Moves r α c k y) → ∀ {u v : ℕ}, s ≤ u → u < v → v < t → LastSignal r α c u x →
      LastSignal r α c v y → (∀ k, u < k → k < t → ¬ r.Looks k x) → (∀ k, v < k → k < t → ¬ r.Looks k y) →
      Later (below w.1.col x) (below w.1.col y) (plc r α c v x).2 (plc r α c t x).2 (plc r α c j x).2
        (plc r α c v y).2 (plc r α c t y).2 (plc r α c j y).2 := by
    intro x y hxy hx nx ny u v u1 uv vt Lx Ly ux vy
    have mx : ∀ k, u < k → k < j → ¬ Moves r α c k x := fun k a1 a2 hM => by
      rcases Nat.lt_or_ge k t with h | h
      · exact ux k a1 h hM.1
      · exact nx k h a2 hM
    have my : ∀ k, v < k → k < j → ¬ Moves r α c k y := fun k a1 a2 hM => by
      rcases Nat.lt_or_ge k t with h | h
      · exact vy k a1 h hM.1
      · exact ny k h a2 hM
    obtain ⟨Ξ, k, Kx⟩ := takes_at F u1 (by omega) Lx
    obtain ⟨Z, k', Ky⟩ := takes_at F (show s ≤ v by omega) (by omega) Ly
    have hxv := foll_at F h1 (by omega) (show s ≤ v by omega) (by omega) hx
    refine ⟨⟨Z, k' + 1 / 2, ?_, Ky.near x hxv hxy, fun hne => Ky.exact' x hxv hxy fun h => hne ?_, Ky.own,
      band F Ly.2.1.1 Ky vt fun k a1 a2 => my k a1 (by omega), band F Ly.2.1.1 Ky (by omega) my⟩, ?_,
      one_way F.duo vt.le h2 fun k a1 a2 => mx k (by omega) a2, ?_⟩
    · have := Ky.k1
      have := Ky.k2
      rcases (show k' = 1 ∨ k' = 2 by omega) with h | h <;> rw [h] <;> norm_num
    · unfold below; rw [h]
    · have q1 := abs_le.1 (band F Lx.2.1.1 Kx uv fun k a1 a2 => mx k a1 (by omega))
      have q2 := abs_le.1 (band F Lx.2.1.1 Kx (show u < j by omega) mx)
      rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
    · have := one_way F.duo (g := y) (show v + 1 ≤ t from vt) h2 fun k a1 a2 => my k (by omega) a2
      rwa [(F.duo.look Ly.2.1.1).2.1] at this
  rcases Ox with ox | ⟨u, u1, u2, Lx, u4⟩
  · exact .inl ⟨rest ox nx, hy2⟩
  rcases Oy with oy | ⟨v, v1, v2, Ly, v4⟩
  · exact .inr (.inl ⟨rest oy ny, hx2⟩)
  rcases lt_trichotomy u v with h | h | h
  · exact .inr (.inr (.inl ⟨_, _, main hxy hx nx ny u1 h v2 Lx Ly u4 v4⟩))
  · subst h; exact absurd (looks_same Lx.2.1.1 Ly.2.1.1) hxy
  · exact .inr (.inr (.inr ⟨_, _, main hxy.symm hy ny nx v1 h u2 Ly Lx v4 u4⟩))

/-- **What a leader sees when it starts a leg from its base column** while the other leader is on its base column too: every follower
is on `X` or on its row under `X`, one is on `X`, and two have different colours. -/
theorem start_view {j : ℕ} (h1 : s ≤ j) (h2 : j < T) (hl : r.Looks j l) (hon : ∀ β p, Leads (plc r α c j) β p → (plc r α c j p).1 = β)
    (hs : (tgt r α c (j + 1) l).1 ≠ b) : ∃ X, (∀ g, Foll w.1.n (plc r α c j g).1 →
      (plc r α c j g).2 = X ∨ (plc r α c j g).2 = X - below w.1.col g) ∧
      (∃ g, Foll w.1.n (plc r α c j g).1 ∧ (plc r α c j g).2 = X) ∧
      ∃ q q', Foll w.1.n (plc r α c j q).1 ∧ Foll w.1.n (plc r α c j q').1 ∧ w.1.col q ≠ w.1.col q' := by
  have D := F.duo
  have h := F.team h1 h2.le
  have hb := hon b l (D.lead j)
  obtain ⟨X, hR, V1, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, c1, -⟩ := (look_view F h1 h2 hl).resolve_right fun h => hs (sub_eq_zero.1 h.2)
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  have ha := SevenHeldSignals.sigA_ne (col := w.1.col) h (D.lead j).1 g1 g2
  have e1 : σ = 0 := by
    have := o1.1
    rw [hb, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_right ha
  have e2 : 0 < σ' := lt_of_le_of_ne s0' fun h => hs (by have := o2.1; rw [← h, zero_mul] at this; linarith)
  have top : (plc r α c j g).2 = X := by
    rcases V1 g hg with h | h | ⟨-, -, h⟩
    · exact h
    · exact absurd h (c1 (by rw [e1]; exact e2))
    · have := h.1
      rw [hb, sub_self, one_mul] at this
      exact absurd this.symm ha
  rcases hR with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · obtain ⟨S, -⟩ := serve_of h (D.lead j) hI
    refine ⟨X, fun f hf => ?_, ⟨g, g1, top⟩, S.two⟩
    rcases (S.foll f hf).2 with ⟨-, h9⟩ | ⟨-, -, -, β, p, hp, ho, e3, -⟩
    · exact h9
    · exact absurd (by rw [← e3]; exact hon β p hp) (SevenHeldService.point_off (Ξ := X) (col := w.1.col) h hp.1 hf ho)
  · exfalso
    have := SevenSeenInside.final_near hI (SevenHeldService.inner_of F h1 h2.le g1) fun e' => h.not_foll (D.lead j) (e' ▸ g1)
    unfold SevenSeenInside.lev at this
    rw [top] at this
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    linarith [(abs_le.1 this).2]

include hK in
/-- **What a leg after a last signal needs**, at most two colours.  The follower `i` obeys a last signal at the time `t`; after it no
follower gets a new target until the time `j`, when the leader `l` starts a leg from its base column while the other leader is on its
base column too.  Then at the time `t` a move from a signal was pending, or `i` is the only follower of its colour and took the
other rank for its own. -/
theorem leg_needs {m t j : ℕ} {i : Fin w.1.n} (E : r.Epoch s m) (h1 : m ≤ t) (h2 : t < j) (h3 : j < T) (hL : LastSignal r α c t i)
    (hno : ∀ k, t < k → k < j → ∀ g, Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g) (hl : r.Looks j l)
    (hon : ∀ β p, Leads (plc r α c j) β p → (plc r α c j p).1 = β) (hs : (tgt r α c (j + 1) l).1 ≠ b) :
    Pending r α c s t ∨ Lone r α c t i := by
  by_cases hP : Pending r α c s t
  · exact .inl hP
  right
  have sm := E.1
  obtain ⟨X, two, ⟨f, hf, top⟩, q, q', hq, hq', hqq⟩ := start_view F (by omega) h3 hl hon hs
  obtain ⟨Z, k, K⟩ := takes_at F (show s ≤ t by omega) (by omega) hL
  have back : ∀ {g}, Foll w.1.n (plc r α c j g).1 → Foll w.1.n (plc r α c t g).1 := fun hg =>
    foll_at F (by omega) h3.le (by omega) (by omega) hg
  have forth : ∀ {g}, Foll w.1.n (plc r α c t g).1 → Foll w.1.n (plc r α c j g).1 := fun hg =>
    foll_at F (by omega) (by omega) (by omega) h3.le hg
  have old : ∀ {g}, Foll w.1.n (plc r α c j g).1 → Old r α c s t g := fun {g} hg => by
    rcases rest_or F E h1 g with h | h | h
    · exact .inl h
    · exact absurd ⟨g, back hg, h⟩ hP
    · exact .inr h
  have still : ∀ {g}, Foll w.1.n (plc r α c j g).1 → g ≠ i → ∀ k, t ≤ k → k < j → ¬ Moves r α c k g := fun {g} hg hgi k a1 a2 hM => by
    rcases a1.eq_or_lt with rfl | a1
    · exact hgi (looks_same hM.1 hL.2.1.1)
    · exact hno k a1 a2 g (foll_at F (show s ≤ j by omega) h3.le (by omega) (by omega) hg) hM
  have half : ∀ {g}, Foll w.1.n (plc r α c j g).1 → g ≠ i → |(plc r α c j g).2 - (plc r α c t g).2| ≤ 1 / 2 := fun hg hgi =>
    Old.half F (old hg) h2.le h3.le (still hg hgi)
  have hi : |(plc r α c j i).2 - (Z - (k + 1 / 2))| ≤ 1 / 4 := band F hL.2.1.1 K h2 fun k a1 a2 =>
    hno k a1 a2 i (foll_at F (show s ≤ t by omega) (by omega) (by omega) (by omega) hL.1)
  have hk : (k : ℝ) = 1 ∨ (k : ℝ) = 2 := by
    have := K.k1
    have := K.k2
    rcases (show k = 1 ∨ k = 2 by omega) with h | h <;> rw [h] <;> norm_num
  -- somebody else than `i` waits on `X`
  have wait : ∃ x, x ≠ i ∧ Foll w.1.n (plc r α c j x).1 ∧ (plc r α c j x).2 = X := by
    by_contra hx
    push Not at hx
    have hfi : f = i := by
      by_contra h
      exact hx f h hf top
    obtain ⟨g, hg, hgi⟩ : ∃ g, Foll w.1.n (plc r α c j g).1 ∧ g ≠ i := by
      by_cases h : q = i
      · exact ⟨q', hq', fun h' => hqq (by rw [h, h'])⟩
      · exact ⟨q, hq, h⟩
    have r1 := (two g hg).resolve_left (hx g hgi hg)
    have r2 := abs_le.1 (half hg hgi)
    have r3 := abs_le.1 (K.near g (back hg) hgi)
    rw [← hfi, top] at hi
    have r4 := abs_le.1 hi
    rcases hk with h | h <;> rw [h] at r4 <;> linarith [r2.1, r2.2, r3.1, r3.2, r4.1, r4.2]
  obtain ⟨x, hxi, hx, xX⟩ := wait
  -- so all others wait on `X`
  have all : ∀ g, Foll w.1.n (plc r α c j g).1 → g ≠ i → (plc r α c j g).2 = X := by
    intro g hg hgi
    by_contra hne
    have hgx : x ≠ g := fun h => hne (h ▸ xX)
    exact (past_of F hK hgx (by omega) h2.le h3.le (back hx) (back hg) (old hx) (old hg) (still hx hxi) (still hg hgi)).no_mix
      (below_or hK x) (below_or hK g) (K.near x (back hx) hxi) (K.near g (back hg) hgi) xX ((two g hg).resolve_left hne)
  -- and all others have one colour
  have rank : ∀ {g g' : Fin w.1.n}, below w.1.col g = below w.1.col g' → w.1.col g = w.1.col g' := fun {g g'} h => by
    unfold below at h
    exact rk_inj (mem_palette w.1.col g) (mem_palette w.1.col g') (by exact_mod_cast (by linarith :
      (rk (palette w.1.col) (w.1.col g) : ℝ) = rk (palette w.1.col) (w.1.col g')))
  have pair : ∀ {g g'}, Foll w.1.n (plc r α c j g).1 → g ≠ i → Foll w.1.n (plc r α c j g').1 → g' ≠ i →
      below w.1.col g = 3 / 2 → below w.1.col g' = 5 / 2 → False := by
    intro g g' hg hgi hg' hgi' e1 e2
    have P := past_of F hK (fun h => by rw [h, e2] at e1; norm_num at e1) (by omega) h2.le h3.le (back hg) (back hg') (old hg) (old hg')
      (still hg hgi) (still hg' hgi')
    have n1 := K.near g (back hg) hgi
    have n2 := K.near g' (back hg') hgi'
    rw [e1, e2] at P
    rw [e1] at n1
    rw [e2] at n2
    refine P.no_two n1 n2 ?_ (all g hg hgi) (all g' hg' hgi')
    by_cases h : rk (palette w.1.col) (w.1.col g) = k
    · right
      rw [← e2]
      refine K.exact' g' (back hg') hgi' fun h' => ?_
      unfold below at e1 e2
      rw [h] at e1
      rw [h'] at e2
      linarith
    · left
      rw [← e1]
      exact K.exact' g (back hg) hgi h
  have same : ∀ g, Foll w.1.n (plc r α c j g).1 → g ≠ i → w.1.col g = w.1.col x := by
    intro g hg hgi
    refine rank ?_
    rcases below_or hK g with h | h <;> rcases below_or hK x with h' | h'
    · rw [h, h']
    · exact (pair hg hgi hx hxi h h').elim
    · exact (pair hx hxi hg hgi h' h).elim
    · rw [h, h']
  -- the second colour is the one of `i`
  have hix : w.1.col x ≠ w.1.col i := by
    intro h
    have one : ∀ g, Foll w.1.n (plc r α c j g).1 → w.1.col g = w.1.col x := fun g hg => by
      by_cases hgi : g = i
      · rw [hgi, h]
      · exact same g hg hgi
    exact hqq ((one q hq).trans (one q' hq').symm)
  refine ⟨fun g hg hgi => by rw [same g (forth hg) hgi]; exact hix, Z, k, K, fun hown => ?_⟩
  -- a follower that reads its own rank does not get there
  have ex := K.exact' x (back hx) hxi fun h => hix (rk_inj (mem_palette w.1.col x) (mem_palette w.1.col i) (h.trans hown))
  have hb : (k : ℝ) + 1 / 2 = below w.1.col i := by unfold below; rw [hown]
  have hne : below w.1.col x ≠ below w.1.col i := fun h => hix (rank h)
  have r1 := abs_le.1 (half hx hxi)
  rw [xX, ex] at r1
  rw [hb] at hi
  have r2 := abs_le.1 hi
  rcases two i (forth hL.1) with h | h <;> rw [h] at r2 <;> rcases below_or hK x with h4 | h4 <;> rcases below_or hK i with h5 | h5 <;>
    rw [h4, h5] at hne <;> rw [h4] at r1 <;> rw [h5] at r2 <;>
    first
      | exact absurd rfl hne
      | linarith [r1.1, r1.2, r2.1, r2.2]

end field

section overlap

variable (F : Field r α c e b b' l l' s T)

include F

/-- **The state that a late `Overlap` needs**, at most two colours, even `n ≥ 8`.  Two epochs after the start of the stretch let a last
signal be obeyed, or a rise of a follower be pending, while place or target of the leader of its half is off its base column.
Then some follower `i` obeyed a last signal at a time `t` with `m ≤ t ≤ u`, one epoch or more after the start of the stretch, and at
this time the target of some leader was already off its base column (`Early`), or a move from a signal was still pending (`Pending`),
or `i` was the only follower of its colour and took the other rank for its own (`Lone`). -/
theorem overlap_needs (hK : (palette w.1.col).card ≤ 2) {m m' u : ℕ} (E : r.Epoch s m) (E' : r.Epoch m m') (h1 : m' ≤ u) (h2 : u < T)
    {β : ℝ} {p : Fin w.1.n} (hO : Overlap r α c β p u) :
    ∃ t i, m ≤ t ∧ t ≤ u ∧ LastSignal r α c t i ∧ (Early r α c t ∨ Pending r α c s t ∨ Lone r α c t i) := by
  have D := F.duo
  have e1 := E.1
  have e2 := E'.1
  obtain ⟨hp, hoff, g, hg, -, hr⟩ := hO
  rcases hr with hr | hL
  swap
  · exact ⟨u, g, by omega, le_rfl, hL, .inl ⟨β, p, hp, hoff.resolve_left fun h => h (hL.2.2 β p hp)⟩⟩
  obtain ⟨t₁, t1, t2, hL₁, -⟩ := rise_last (F.mono e1 le_rfl) E' h1 h2.le hg hr
  by_cases hE : Early r α c t₁
  · exact ⟨t₁, g, t1, t2.le, hL₁, .inl hE⟩
  -- the first time after `t₁` at which some leader is off its base column or has its target off it
  have lead : ∀ {k : ℕ} (k' : ℕ) {β p}, Leads (plc r α c k) β p → Leads (plc r α c k') β p := fun {k} k' {β p} h => by
    rcases D.third h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D.lead k'
    · exact D.lead' k'
  have hex : ∃ k, t₁ ≤ k ∧ ∃ β p, Leads (plc r α c k) β p ∧ ((plc r α c k p).1 ≠ β ∨ (tgt r α c k p).1 ≠ β) :=
    ⟨u, t2.le, β, p, hp, hoff⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨k1, β₁, p₁, hp₁, hoff₁⟩ := hk ▸ Nat.find_spec hex
  have ku : k ≤ u := by rw [hk]; exact Nat.find_min' hex ⟨t2.le, β, p, hp, hoff⟩
  have on : ∀ j, t₁ ≤ j → j < k → ∀ β p, Leads (plc r α c j) β p → (plc r α c j p).1 = β ∧ (tgt r α c j p).1 = β := by
    intro j j1 j2 β p hp
    have := Nat.find_min hex (hk ▸ j2)
    by_contra hc
    refine this ⟨j1, β, p, hp, ?_⟩
    by_cases h : (plc r α c j p).1 = β
    · exact .inr fun h' => hc ⟨h, h'⟩
    · exact .inl h
  have kt : k ≠ t₁ := fun h => by
    subst h
    exact hE ⟨β₁, p₁, hp₁, hoff₁.resolve_left fun h => h (hL₁.2.2 β₁ p₁ hp₁)⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj := lead j hp₁
  obtain ⟨o1, o2⟩ := on j (by omega) (Nat.lt_succ_self j) β₁ p₁ hj
  have start : r.Looks j p₁ ∧ (tgt r α c (j + 1) p₁).1 ≠ β₁ := by
    rcases D.one j p₁ with ⟨γ, -, -, x1, x2⟩ | ⟨hl, -, x1, -⟩
    · exfalso
      have y1 : (plc r α c (j + 1) p₁).1 = β₁ := by rw [x1]; unfold partWay; simp only; rw [o1, o2]; ring
      exact hoff₁.elim (fun h => h y1) fun h => h (by rw [x2]; exact o2)
    · exact ⟨hl, hoff₁.resolve_left fun h => h (by rw [x1]; exact o1)⟩
  -- the last one of the last signals before it
  have ht₁ : t₁ < j := lt_of_le_of_ne (by omega) fun h => by
    subst h
    exact (F.team (show s ≤ t₁ by omega) (by omega)).not_foll hj (looks_same hL₁.2.1.1 start.1 ▸ hL₁.1)
  obtain ⟨t, a1, a2, ⟨i, hL⟩, a4⟩ := last_such (P := fun k => ∃ i, LastSignal r α c k i) (k := j) ⟨t₁, le_rfl, ht₁, g, hL₁⟩
  have hno : ∀ k, t < k → k < j → ∀ g, Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g := fun k c1 c2 g hg hM =>
    a4 k c1 c2 ⟨g, hg, hM, fun β p hp => (on k (by omega) (by omega) β p hp).1⟩
  have hon := fun β p hp => (on j (by omega) (Nat.lt_succ_self j) β p hp).1
  refine ⟨t, i, by omega, by omega, hL, .inr ?_⟩
  rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact leg_needs F hK E (by omega) a2 (by omega) hL hno start.1 hon start.2
  · exact leg_needs F.symm hK E (by omega) a2 (by omega) hL hno start.1 hon start.2

/-- **If all signals of the stretch are right and held**, a late `Overlap` needs a last signal that is `Early` or `Lone`. -/
theorem overlap_held (hK : (palette w.1.col).card ≤ 2) (H : AllHeld r α c s T) {m m' u : ℕ} (E : r.Epoch s m) (E' : r.Epoch m m')
    (h1 : m' ≤ u) (h2 : u < T) {β : ℝ} {p : Fin w.1.n} (hO : Overlap r α c β p u) :
    ∃ t i, m ≤ t ∧ t ≤ u ∧ LastSignal r α c t i ∧ (Early r α c t ∨ Lone r α c t i) := by
  obtain ⟨t, i, t1, t2, hL, h | ⟨g, hg, h⟩ | h⟩ := overlap_needs F hK E E' h1 h2 hO
  · exact ⟨t, i, t1, t2, hL, .inl h⟩
  · exact absurd h (last_clear F H (E.1.trans t1) (by omega) hL hg)
  · exact ⟨t, i, t1, t2, hL, .inr h⟩

end overlap

/-! ## The consequence for `LateApartTwo` -/

/-- **Late last signals are neither `Early` nor `Lone`**, at most two colours, even `n ≥ 8`: STATED, OPEN.  From `C` epochs on, when a
follower obeys a last signal, both leaders have their targets on their base columns, and the follower reads its own rank or is
not the only follower of its colour. -/
def LateSettled : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t i, m ≤ t → t < T → LastSignal r α c t i → ¬ Early r α c t ∧ ¬ Lone r α c t i

/-- **`LateHeld` and `LateSettled` give `LateApartTwo`.** -/
theorem lateApartTwo_of (hH : LateHeld) (hS : LateSettled) : LateApartTwo := by
  obtain ⟨C, hH⟩ := hH
  obtain ⟨C', hS⟩ := hS
  refine ⟨C + C' + 2, fun δ hδ w hn ho h2 hK r hr α c hF s m T hE hmT hyp u h1 h3 b l hO => ?_⟩
  obtain ⟨m₂, E₁, E₂⟩ := epochs_add (C + C') hE
  obtain ⟨m₃, E, E₂, -⟩ := Sys.split_epoch E₂
  obtain ⟨m₄, E', -, l4⟩ := Sys.split_epoch E₂
  obtain ⟨n₁, H₁, H₁'⟩ := epochs_add C E₁
  obtain ⟨n₂, S₁, S₁'⟩ := epochs_add C' (show r.EpochsBetween (C' + C) s m₂ by rwa [Nat.add_comm])
  have a1 := epochs_le E₁
  have a2 := epochs_le H₁'
  have a3 := epochs_le S₁'
  have a4 := E.1
  have a5 := E'.1
  obtain ⟨e, b₁, b₂, l₁, l₂, F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have hA : AllHeld r α c m₂ T := fun t f q1 q2 hf hM hoff =>
    hH δ hδ w hn ho h2 r hr α c hF s n₁ T H₁ (by omega) hyp t f (by omega) q2 hf hM hoff
  obtain ⟨t, i, t1, t2, hL, h⟩ := overlap_held (F.mono a1 le_rfl) hK hA E E' (by omega) h3 hO
  obtain ⟨n1, n2⟩ := hS δ hδ w hn ho h2 hK r hr α c hF s n₂ T S₁ (by omega) hyp t i (by omega) (by omega) hL
  exact h.elim n1 n2

/-- **`LateHeld` and `LateSettled` give `LateRightTwo`.** -/
theorem lateRightTwo_of_settled (hH : LateHeld) (hS : LateSettled) : LateRightTwo := lateRightTwo_of (lateApartTwo_of hH hS)

end runs

end SevenApartTwo
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
