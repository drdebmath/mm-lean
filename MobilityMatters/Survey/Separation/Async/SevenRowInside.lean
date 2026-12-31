module

public import MobilityMatters.Survey.Separation.Async.SevenLowLooks
public import MobilityMatters.Survey.Separation.Async.SevenRowEven

@[expose] public section

/-!
# Seventh revision for `separation/async`: `InsideEnds` of `SevenRowEven` and `RowOver` are false as stated

Hub task 7193.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, S5 for even `n`, no leader outside its base (task 7183) | `SevenRowInside.not_insideEnds : ¬ SevenRowEven.InsideEnds` | REFUTED: the negation is PROVED, no hypothesis |
| ours, S5 for all even `n` | `SevenRowInside.not_rowOver_even : ¬ RowOverFor (¬ Odd)` | REFUTED: the negation is PROVED, no hypothesis |
| ours, S5 of task 7113 | `SevenRowInside.not_rowOver : ¬ RowOver` | REFUTED: the negation is PROVED, no hypothesis |
| one admitted (so fair) run from an idle level row that is never over near the row | `SevenRowInside.row_run`, by `late_run`, `fall44` | PROVED, `n = 6`, two colours, `δ = 1/100` |
| ours, `n` even: a leader outside its base goes down to `2 κ + 2` below a resting lowest follower, whatever the schedule | `SevenRowInside.fall_step`, `Fall.stay`, `Fall.dest` | PROVED |
| ours, `n` even: after that, whenever the start is over, a robot is on `V` or lower | `SevenRowInside.fall_far` | PROVED |
| ours, `n` even: a homecoming lasts until the state is clean | `SevenRowInside.homing_lasts` | PROVED |
| `SevenRowEven.CrossEnds` | | not used; refuted in `Async/SevenRowCross.lean` (task 7194) |
| `RowOverFor Odd` | | not used, not decided here |
| `PhiDrops`, `FewReturns`, `Span` (all false), `StartLength`, `StartEnds` | | not used here |

## The run

It is the run of `SevenLowLooks.bad_run` (task 7190).  That run starts on a **level row**: all robots idle on the height `0`,
equidistant, only the two leaders `c = √3/6 = 0.289` inside their bases.  So its start is one of `InsideEnds`.  Folded units,
spacing `1`, `κ = 2`; the statement allows heights down to `3 κ + 3 = 9` below the row.

1. Up to time `44` no state is over.  None is clean, since the state at time `44` is not and clean states stay clean.  None
   is settled, since leader `2` is on its base column or inside.  None is a homecoming, since that would last until time `44`,
   and there two followers have different heights.
2. At time `44` follower `0` rests at `-c - 11/4 = -3.039`, and no place or target of a follower is lower; the followers `1`, `4`,
   `5` still have their old targets `-5/2`.  Leader `3` stands `1/2` outside its base.
3. **From there on every schedule gives the same.**  A leader outside its base makes all views unsound, so no follower gets a
   new target, and follower `0` stays the lowest one.  Leader `3` goes straight down to `V = -c - 35/4 = -9.039`, which is
   `2 κ + 2` below follower `0`, and only there to `2/5`.  So the break is complete at the height `V` and at no other.
4. Then the followers go to `V - 1/10`, the leaders come home to this row, and the clean state after it has a height
   `Ξ ≤ V - 1/10`, which no event changes.  In a clean state no follower is above `Ξ`.
5. So in every state that is over some robot is at `-9.039` or lower.  Hence no constant `C` and no time `T` help.

## What falls and what does not

* False hypotheses, or a false conclusion: `SevenRowEven.rowOver_even_of` (its hypothesis `InsideEnds` is false),
  `SevenRowRest.rowOver_of`, and all that has `RowOver` as a hypothesis: `cleanInTime_of`, `main_of_parts`,
  `theorem2_of_parts`, `theorem2_of_start`, `cleanInTime_of_startEnds`, `theorem2_of_startEnds`, and
  `cleanInTime_of_startOver`, `cleanInTime_of_slow`, `theorem2_of_startOver`, `theorem2_of_slow` of `SevenSlowReturns`.
* **Only the distance `3 κ + 3` is refuted, by `0.039`.**  In this run the start does end.  `InsideEnds` and `RowOver` with a
  larger distance are **open**, and so is the time.  They need a bound on how often the followers can be called for a lower
  `Ξ`, as `Span` does (task 7190); whether a run can repeat it was not examined.
* The program itself is not refuted.  `SevenRowEven.rowOver_even_out`, `rowOver_even_wait`, `rowOver_even_home` and
  `rowOver_even_idle` stay proved: they ask for a leader outside its base, or for both at home.
* `CrossEnds` starts with a leader outside its base; this run says nothing about it, but a run that reaches this one refutes it (`SevenRowCross.not_crossEnds`).  Odd `n` was not examined.

## Search

None was run for this task: the run was known from task 7190, and every step is proved here in exact arithmetic.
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

namespace SevenRowInside

open Settle (Cells same_lead same_inner lead_one lead_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts offs_mix offs_self offs_abs offs_zero part_fst part_snd Toward
  Firm Coming)
open SevenRowEven (Kind base_ne offs_eq unsound_out toward_lane in_view)

variable {n m : ℕ}

/-! ## A leader outside its base above a resting lowest follower -/

/-- **The pending move of a leader** at base `b`, from `a` to `z`: sideways above the height `V`; or down, not below `V`; or
sideways towards `2/5` at the height `V`. -/
def Way (V b : ℝ) (a z : ℝ × ℝ) : Prop := ∃ ρ, V < ρ ∧ Kind V ρ b a z

/-- **The fall**: no place and no target of a follower is below `L`, the follower `f₀` rests on `L`, the leader `l₀` is `2/5` or
more outside its base `b₀`, and comes to `2/5` only at the height `V`. -/
structure Fall (V L : ℝ) (x y : Fin n → ℝ × ℝ) (b₀ : ℝ) (l₀ f₀ : Fin n) : Prop where
  foll : ∀ f, Inner n (x f).1 → L ≤ (x f).2 ∧ L ≤ (y f).2
  low : Inner n (x f₀).1 ∧ (x f₀).2 = L ∧ (y f₀).2 = L
  lead : ∀ b l, Leads x b l → Way V b (x l) (y l)
  out : Leads x b₀ l₀ ∧ 2 / 5 ≤ offs b₀ (x l₀).1 ∧ 2 / 5 ≤ offs b₀ (y l₀).1
  down : (x l₀).2 = V ∨ (offs b₀ (x l₀).1 ≠ 2 / 5 ∧ (y l₀).1 = (x l₀).1)

variable {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {V L b₀ : ℝ} {l₀ f₀ : Fin n}

theorem Fall.floor (h : Fall V L x y b₀ l₀ f₀) {b : ℝ} {l : Fin n} (hl : Leads x b l) :
    V ≤ (x l).2 ∧ V ≤ (y l).2 ∧ (y l).2 ≤ (x l).2 := by
  obtain ⟨ρ, hρ, a⟩ := h.lead b l hl
  exact (a.le hρ).2

theorem Fall.at_low (h : Fall V L x y b₀ l₀ f₀) (h1 : offs b₀ (x l₀).1 = 2 / 5) : (x l₀).2 = V :=
  h.down.resolve_right fun d => d.1 h1

theorem Fall.not_home (hV : V < L) (h : Fall V L x y b₀ l₀ f₀) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨⟨-, a⟩, a'⟩ := h2 b₀ l₀ h.out.1
  have e1 := le_antisymm a h.out.2.1
  have e2 := h1 f₀ h.low.1
  rw [h.low.2.1] at e2
  rw [h.at_low e1, e1] at a'
  linarith

/-- **The break is complete only at the height `V`**, and then it is firm. -/
theorem Fall.firm (ho : ¬ Odd n) (hn : 5 ≤ n) (hV : V < L) (h : Fall V L x y b₀ l₀ f₀) (hW : ∃ k, WaitX x k) : Firm x y V := by
  obtain ⟨k, w1, -⟩ := hW
  have ek : k = V := by
    obtain ⟨a, a'⟩ := w1 b₀ l₀ h.out.1
    rw [← a', h.at_low a]
  subst ek
  refine ⟨fun b l hl => ?_, ⟨b₀, l₀, h.out.1, (w1 b₀ l₀ h.out.1).2⟩, fun f hf => ?_⟩
  · obtain ⟨a, a'⟩ := w1 b l hl
    obtain ⟨-, f2, f3⟩ := h.floor hl
    refine ⟨a, ?_, f2, f3⟩
    obtain ⟨ρ, hρ, ⟨d, -⟩ | ⟨d, -⟩ | ⟨-, -, d, -⟩⟩ := h.lead b l hl
    · linarith
    · exact d
    · rw [a, sub_self, abs_zero] at d
      have d := abs_eq_zero.1 (le_antisymm d (abs_nonneg _))
      have h0 := base_ne ho hn hl.1
      rw [offs_eq h0] at a d
      rcases sign_cases h0 with e | e <;> rw [e] at a d <;> linarith
  · obtain ⟨a, a'⟩ := h.foll f hf
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith⟩

/-- A pending move keeps the fall. -/
theorem Fall.move (ho : ¬ Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Fall V L x y b₀ l₀ f₀) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Fall V L x' y b₀ l₀ f₀ := by
  have b1' := sub_nonneg.2 b1
  refine ⟨fun f hf => ?_, ⟨same_inner hn hc hc' h.low.1, ?_, h.low.2.2⟩, fun b l hl => ?_,
    ⟨same_lead hn hc hc' h.out.1, ?_, h.out.2.2⟩, ?_⟩
  · obtain ⟨a, a'⟩ := h.foll f (same_inner hn hc' hc hf)
    by_cases hj : f = i
    · subst hj
      refine ⟨?_, a'⟩
      rw [hi, part_snd]
      linarith [mul_nonneg b1' (sub_nonneg.2 a), mul_nonneg b0 (sub_nonneg.2 a')]
    · rw [hne f hj]; exact ⟨a, a'⟩
  · by_cases hj : f₀ = i
    · subst hj; rw [hi, part_snd, h.low.2.1, h.low.2.2]; ring
    · rw [hne _ hj]; exact h.low.2.1
  · obtain ⟨ρ, hρ, a⟩ := h.lead b l (same_lead hn hc' hc hl)
    refine ⟨ρ, hρ, ?_⟩
    by_cases hj : l = i
    · subst hj; rw [hi]; exact a.move (base_ne ho hn hl.1) b0 b1
    · rw [hne l hj]; exact a
  · obtain ⟨hl, a, a'⟩ := h.out
    by_cases hj : l₀ = i
    · subst hj
      rw [hi, part_fst, offs_mix (fun h => absurd h (base_ne ho hn hl.1)) b0 b1]
      linarith [mul_nonneg b1' (sub_nonneg.2 a), mul_nonneg b0 (sub_nonneg.2 a')]
    · rw [hne _ hj]; exact a
  · by_cases hj : l₀ = i
    · subst hj
      rcases h.down with d | ⟨d, d'⟩
      · obtain ⟨-, f2, f3⟩ := h.floor h.out.1
        left
        rw [hi, part_snd, show (y l₀).2 = V by linarith, d]; ring
      · right
        have e1 : (x' l₀).1 = (x l₀).1 := by rw [hi, part_fst, d']; ring
        rw [e1]; exact ⟨d, d'⟩
    · rw [hne _ hj]; exact h.down

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

/-- **A follower stays** during the fall. -/
theorem Fall.stay (ho : ¬ Odd n) (hn : 5 ≤ n) (hV : V < L) (h : Fall V L x y b₀ l₀ f₀) (hW : ¬ ∃ k, WaitX x k)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) := by
  have hv := view_pts hQ
  obtain ⟨hl, h1, -⟩ := h.out
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home hV)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨⟨c, -, f, -, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      obtain ⟨q, hq, e1⟩ := in_view hQ c l₀
      have hm := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1)) hq
      exact unsound_out hl.1 (base_ne ho hn hl.1) hm (by show Wide q.1.1 b₀; rw [e1]; exact hl.2)
        (by show 0 < offs b₀ q.1.1; rw [e1]; linarith) hS
    · exact hs
  · exact absurd hi hi'

/-- The lowest follower is `f₀`. -/
theorem Fall.bottom (hn : 5 ≤ n) (h : Fall V L x y b₀ l₀ f₀) (hQ : Sight (lower (x i).2 x) col i Q) {b w : ℝ}
    (hi : Leads x b i) (hw : Bottom n (tidy n Q) w) : w = L - (x i).2 := by
  obtain ⟨⟨q, hq, hf, e1⟩, hm⟩ := hw
  obtain ⟨q1, q2⟩ := tidy_inner hn hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 q1
  have e1 : (x j).2 - (x i).2 = w := e1
  have a := (h.foll j q2).1
  have hne : f₀ ≠ i := fun e => h.low.1 b hi.1 (e ▸ hi.2)
  have ht : (lower (x i).2 x f₀, col f₀) ∈ tidy n Q := Finset.mem_image.2 ⟨_, hQ.mem hne,
    Prod.ext (ite_eq_right fun ⟨h1, h2⟩ => h.low.1 _ (home_base h2) h1) rfl⟩
  have a' : w ≤ (x f₀).2 - (x i).2 := hm _ ht h.low.1.foll
  linarith [h.low.2.1]

/-- **The destinations of a leader** during the fall: down, not below `V`; or sideways above `V`, if it is at most `2/5`
outside; or sideways to `2/5` at the height `V`. -/
theorem Fall.dest (ho : ¬ Odd n) (hn : 5 ≤ n) (hV : V = L - 2 * ((palette col).card : ℝ) - 2)
    (h : Fall V L x y b₀ l₀ f₀) (hW : ¬ ∃ k, WaitX x k) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) {b : ℝ} (hi : Leads x b i) :
    (∃ k, V ≤ k ∧ k ≤ (x i).2 ∧ s = ((x i).1, k - (x i).2)) ∨ (V < (x i).2 ∧ offs b (x i).1 ≤ 2 / 5 ∧ s.2 = 0) ∨
      ((x i).2 = V ∧ offs b (x i).1 ≠ 2 / 5 ∧ offs b s.1 = 2 / 5 ∧ s.2 = 0) := by
  have k0 : (0 : ℝ) ≤ ((palette col).card : ℝ) := Nat.cast_nonneg _
  have hV' : V < L := by linarith
  have hv := view_pts hQ
  have h0 := base_ne ho hn hi.1
  obtain ⟨hl, h1, -⟩ := h.out
  have xi := (h.floor hi).1
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨hi', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home hV')
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · exact absurd hi.2 (hi' b hi.1)
  obtain rfl := wide_unique hn hi.1 hb' hi.2 hw'
  rcases hs with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, hw, hB⟩
  · obtain ⟨q, hq, e1⟩ := in_view hQ c l₀
    exact absurd hS (unsound_out hl.1 (base_ne ho hn hl.1) hq (by rw [e1]; exact hl.2) (by rw [e1]; linarith))
  obtain rfl := h.bottom hn hQ hi hw
  rcases hB with ⟨a, ⟨-, l, hl', ⟨b₃, hb₃, hne, hw₃, h25, hlt, -⟩, rfl⟩ | ⟨hnl, ⟨-, rfl⟩ | ⟨hno, rfl⟩⟩⟩ |
    ⟨a, ⟨hd, rfl⟩ | ⟨hd, ⟨hh, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · obtain ⟨j', -, rfl⟩ := (hQ l).1 hl'
    have hlt : (x j').2 - (x i).2 < 0 := hlt
    have hj : Leads x b₃ j' := ⟨hb₃, hw₃⟩
    exact .inl ⟨(x j').2, (h.floor hj).1, by linarith, rfl⟩
  · exact .inl ⟨(x i).2, xi, le_rfl, by rw [sub_self]⟩
  · refine .inr (.inl ⟨?_, a.le, rfl⟩)
    rw [not_le] at hno; linarith
  · refine .inr (.inr ⟨le_antisymm (by linarith) xi, a, ?_, rfl⟩)
    show offs b (b + outward σ b (x i).1 * (2 / 5)) = 2 / 5
    unfold outward
    rw [offs_eq h0, ite_eq_right h0]
    rcases sign_cases h0 with e | e <;> rw [e] <;> ring
  · exact .inr (.inl ⟨by linarith [hh.2], hh.1.le, rfl⟩)
  · refine .inl ⟨V, le_rfl, xi, Prod.ext rfl ?_⟩
    show L - (x i).2 - 2 * _ - 2 = V - (x i).2
    linarith

/-- A target on the way sideways keeps the height. -/
theorem toward_flat {q : ℝ} {a z t : ℝ × ℝ} (h : Toward q a z t) (h2 : t.2 = 0) : z.2 = a.2 := by
  obtain ⟨β, -, -, rfl, -⟩ := h
  rw [part_snd, h2]; ring

/-- A *Look* keeps the fall. -/
theorem Fall.look {q : ℝ} (hq : 0 ≤ q) (ho : ¬ Odd n) (hn : 5 ≤ n)
    (hV : V = L - 2 * ((palette col).card : ℝ) - 2) (h : Fall V L x y b₀ l₀ f₀) (hW : ¬ ∃ k, WaitX x k)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) (y' i) s)
    (hne : ∀ j, j ≠ i → y' j = y j) : Fall V L x y' b₀ l₀ f₀ := by
  have k0 : (0 : ℝ) ≤ ((palette col).card : ℝ) := Nat.cast_nonneg _
  have hV' : V < L := by linarith
  have stay : Inner n (x i).1 → (y' i).2 = (x i).2 := fun hi =>
    toward_flat hT (by rw [h.stay ho hn hV' hW hQ hs hi])
  refine ⟨fun f hf => ?_, ⟨h.low.1, h.low.2.1, ?_⟩, fun b l hl => ?_, ⟨h.out.1, h.out.2.1, ?_⟩, ?_⟩
  · by_cases hj : f = i
    · subst hj; rw [stay hf]; exact ⟨(h.foll f hf).1, (h.foll f hf).1⟩
    · rw [hne f hj]; exact h.foll f hf
  · by_cases hj : f₀ = i
    · subst hj; rw [stay h.low.1]; exact h.low.2.1
    · rw [hne _ hj]; exact h.low.2.2
  · by_cases hj : l = i
    · subst hj
      have xi := (h.floor hl).1
      rcases h.dest ho hn hV hW hQ hs hl with ⟨k, k1, k2, rfl⟩ | ⟨k1, -, k2⟩ | ⟨k1, -, k2, k3⟩
      · obtain ⟨c1, c2, c3, -⟩ := hT.vert hq k2
        exact ⟨(x l).2 + 1, by linarith, .inr (.inl ⟨c1, k1.trans c2, c3, by linarith⟩)⟩
      · exact ⟨(x l).2, k1, .inl ⟨rfl, toward_flat hT k2⟩⟩
      · obtain ⟨c1, -, c3, c4, -⟩ := toward_lane hq (base_ne ho hn hl.1) hT k2 k3
        exact ⟨V + 1, by linarith, .inr (.inr ⟨k1, c1.trans k1, c3, c4⟩)⟩
    · rw [hne l hj]; exact h.lead b l hl
  · obtain ⟨hl, a, a'⟩ := h.out
    by_cases hj : l₀ = i
    · subst hj
      rcases h.dest ho hn hV hW hQ hs hl with ⟨k, k1, k2, rfl⟩ | ⟨k1, k2, -⟩ | ⟨k1, k4, k2, k3⟩
      · rw [(hT.vert hq k2).1]; exact a
      · exact absurd (h.at_low (le_antisymm k2 a)) k1.ne'
      · obtain ⟨-, -, -, c4, -⟩ := toward_lane hq (base_ne ho hn hl.1) hT k2 k3
        have p : 0 < offs b₀ (x l₀).1 - 2 / 5 := sub_pos.2 (lt_of_le_of_ne a (Ne.symm k4))
        exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left p).1 c4)
    · rw [hne _ hj]; exact a'
  · by_cases hj : l₀ = i
    · subst hj
      rcases h.dest ho hn hV hW hQ hs h.out.1 with ⟨k, k1, k2, rfl⟩ | ⟨k1, k2, -⟩ | ⟨k1, -⟩
      · exact h.down.imp id fun d => ⟨d.1, (hT.vert hq k2).1⟩
      · exact .inl (h.at_low (le_antisymm k2 h.out.2.1))
      · exact .inl k1
    · rw [hne _ hj]; exact h.down

end views

/-! ## The run after it -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Every event keeps the fall, if the break is not complete. -/
theorem fall_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {V L b₀ : ℝ} {l₀ f₀ : Fin w.1.n}
    (hV : V = L - 2 * ((palette w.1.col).card : ℝ) - 2) (h : Fall V L (placesAt r α c t) (aimsAt r α c t) b₀ l₀ f₀)
    (hW : ¬ ∃ k, WaitX (placesAt r α c t) k) : Fall V L (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) b₀ l₀ f₀ := by
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := SevenOver.unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact h
  · rw [h3]; exact h.move ho hn hc hc' b0 b1 hj hne
  · rw [h1]; exact h.look (div_pos hδ hFr.1).le ho hn hV hW hQ hs hT hne

/-- **All leaders at home on the row `H`**: the state is clean for a height `Ξ ≤ H`, if the followers have two colours. -/
theorem now_of_coming (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {H : ℝ} (hF : Coming (placesAt r α c t) (aimsAt r α c t) H)
    (hb : ∀ b l, Leads (placesAt r α c t) b l → (placesAt r α c t l).1 = b)
    (h3 : ∃ f g, Inner w.1.n (placesAt r α c t f).1 ∧ Inner w.1.n (placesAt r α c t g).1 ∧ w.1.col f ≠ w.1.col g) :
    ∃ Ξ ≤ H, Now r α c Ξ t := by
  obtain ⟨-, hN, Ξ, hC⟩ := (Six.Service.clean_iff hn h2 w.2.2.2).1 (SevenOver.coming_clean hn h2 hFr hF hb)
  refine ⟨Ξ, ?_, hFr, hN, hC⟩
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have hT := team_of (col := w.1.col) hn h2 w.2.2.2 (fun i => (he i).1) hN
  rcases hC.1 with ⟨hS, -⟩ | hS
  · obtain ⟨b, l, hl⟩ := lead_ex hn hc
    obtain ⟨f, hf, hfo, s, s', s0, s1, -, -, ex, -⟩ := hS.lead b l hl
    have hbl := hb b l hl
    have ex' : placesAt r α c t l = _ := ex
    rw [ex'] at hbl
    have e1 := Six.Service.onWay_col hT hl.1 hf hfo s0 s1 hbl
    have e2 : (placesAt r α c t l).2 = Ξ := by rw [ex', e1]
    have e3 := (hF.lead b l hl).2.1.1
    rw [hb b l hl, offs_self] at e3
    linarith
  · obtain ⟨f, g, hf, hg, hfg⟩ := h3
    exfalso
    have a := abs_le.1 (hS.foll f hf.foll).2.1
    have a' := abs_le.1 (hS.foll g hg.foll).2.1
    have ef : (shape w.1.n α c (r.posAt t) f).2 = H := (hF.foll f hf).1
    have eg : (shape w.1.n α c (r.posAt t) g).2 = H := (hF.foll g hg).1
    unfold gap rowOf row at a a'
    rw [ef] at a
    rw [eg] at a'
    have hk : rk (palette w.1.col) (w.1.col f) ≠ rk (palette w.1.col) (w.1.col g) := fun h =>
      hfg (rk_inj (mem_palette _ f) (mem_palette _ g) h)
    rcases lt_or_gt_of_ne hk with h | h
    · have : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
      linarith [a.1, a.2, a'.1, a'.2]
    · have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h
      linarith [a.1, a.2, a'.1, a'.2]

/-- In a clean state for `Ξ` no follower is above `Ξ`. -/
theorem now_le {t : ℕ} {Ξ : ℝ} (h : Now r α c Ξ t) {f : Fin w.1.n} (hf : Inner w.1.n (placesAt r α c t f).1) :
    (placesAt r α c t f).2 ≤ Ξ := by
  have low : rowOf w.1.col Ξ f + 1 / 4 ≤ Ξ := by
    unfold rowOf row
    linarith [Nat.cast_nonneg (α := ℝ) (rk (palette w.1.col) (w.1.col f))]
  rcases h.order.1 with ⟨hS, -⟩ | hS
  · rcases (hS.foll f hf.foll).2 with ⟨-, a | a⟩ | ⟨-, -, a, -⟩
    · exact a.le
    · exact (le_of_eq a).trans (by linarith)
    · exact a
  · have a := (abs_le.1 (hS.foll f hf.foll).2.1).2
    unfold gap at a
    show (shape w.1.n α c (r.posAt t) f).2 ≤ Ξ
    linarith

/-- **The four phases after the fall began**: the fall, a firm complete break at `V`, the homecoming to `V - 1/10`, and a clean
state for a height that is not above `V - 1/10`. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c V L b₀ : ℝ) (l₀ f₀ : Fin w.1.n) (t : ℕ) : Prop :=
  Fall V L (placesAt r α c t) (aimsAt r α c t) b₀ l₀ f₀ ∨ Firm (placesAt r α c t) (aimsAt r α c t) V ∨
    Coming (placesAt r α c t) (aimsAt r α c t) (V - 1 / 10) ∨ ∃ Ξ ≤ V - 1 / 10, Now r α c Ξ t

/-- **Every event keeps the four phases.** -/
theorem sunk_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {V L b₀ : ℝ} {l₀ f₀ : Fin w.1.n}
    (hV : V = L - 2 * ((palette w.1.col).card : ℝ) - 2)
    (h3 : ∃ f g, Inner w.1.n (placesAt r α c t f).1 ∧ Inner w.1.n (placesAt r α c t g).1 ∧ w.1.col f ≠ w.1.col g)
    (h : Sunk r α c V L b₀ l₀ f₀ t) : Sunk r α c V L b₀ l₀ f₀ (t + 1) := by
  have hV' : V < L := by linarith [Nat.cast_nonneg (α := ℝ) (palette w.1.col).card]
  have now : (∃ Ξ ≤ V - 1 / 10, Now r α c Ξ t) → Sunk r α c V L b₀ l₀ f₀ (t + 1) := fun ⟨Ξ, h1, hN⟩ =>
    .inr (.inr (.inr ⟨Ξ, h1, (now_event hδ hr hn h2 hN).1⟩))
  have coming : Coming (placesAt r α c t) (aimsAt r α c t) (V - 1 / 10) → Sunk r α c V L b₀ l₀ f₀ (t + 1) := fun hC => by
    by_cases hb : ∀ b l, Leads (placesAt r α c t) b l → (placesAt r α c t l).1 = b
    · exact now (now_of_coming hn h2 hFr hC hb h3)
    · push Not at hb
      exact .inr (.inr (.inl (SevenOver.coming_step hδ hr hn h2 hFr hC ⟨fun f hf => (hC.foll f hf).1, fun b l hl =>
        ⟨⟨(hC.lead b l hl).1.1.trans (hC.lead b l hl).1.2.1, (hC.lead b l hl).1.2.2⟩, (hC.lead b l hl).2.1.1⟩, hb⟩)))
  have firm : Firm (placesAt r α c t) (aimsAt r α c t) V → Sunk r α c V L b₀ l₀ f₀ (t + 1) := fun hF => by
    by_cases hH : ∃ H, HomeX (placesAt r α c t) H
    · obtain ⟨H, hH⟩ := hH
      obtain ⟨b, l, hl, e1⟩ := hF.low
      have e2 := (hH.2.1 b l hl).2
      rw [(hF.lead b l hl).1] at e2
      obtain rfl : H = V - 1 / 10 := by linarith
      exact coming (hF.coming hH)
    · exact .inr (.inl (SevenOver.firm_step hδ hr hn h2 hFr hF hH))
  rcases h with h | h | h | h
  · by_cases hW : ∃ k, WaitX (placesAt r α c t) k
    · exact firm (h.firm ho hn hV' hW)
    · exact .inl (fall_step hδ hr ho hn h2 hFr hV h hW)
  · exact firm h
  · exact coming h
  · exact now h

/-- **A state of the four phases in which the start is over has a robot on `V` or lower.** -/
theorem sunk_far (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} {V L b₀ : ℝ}
    {l₀ f₀ : Fin w.1.n} (hV : V < L) (hf : ∃ f, Inner w.1.n (placesAt r α c t f).1) (h : Sunk r α c V L b₀ l₀ f₀ t)
    (hO : Over r α c t) : ∃ i, (placesAt r α c t i).2 ≤ V := by
  obtain ⟨f, hf⟩ := hf
  rcases h with h | h | h | ⟨Ξ, h1, h⟩
  · obtain ⟨hl, a, -⟩ := h.out
    rcases hO with hO | hO | hO
    · exfalso
      have hN : |(placesAt r α c t l₀).1 - b₀| < 1 / 3 := ((Six.Service.clean_iff hn h2 w.2.2.2).1 hO).2.1 b₀ l₀ hl
      rw [← offs_abs] at hN
      linarith [le_abs_self (offs b₀ (placesAt r α c t l₀).1)]
    · exact ⟨l₀, (h.at_low (hO b₀ l₀ hl).1.1).le⟩
    · exfalso
      obtain ⟨H, hC⟩ := SevenOver.coming_of_homing hO fun l hl => absurd rfl (base_ne ho hn hl.1)
      have hC : Coming (placesAt r α c t) (aimsAt r α c t) H := hC
      obtain ⟨⟨-, -, d⟩, ⟨d', -⟩, -⟩ := hC.lead b₀ l₀ hl
      have e1 := le_antisymm d a
      have e2 := (hC.foll f₀ h.low.1).1
      rw [h.low.2.1] at e2
      rw [h.at_low e1, e1] at d'
      linarith
  · obtain ⟨b, l, -, e1⟩ := h.low
    exact ⟨l, e1.le⟩
  · exact ⟨f, by rw [(h.foll f hf).1]; linarith⟩
  · exact ⟨f, (now_le h hf).trans (by linarith)⟩

/-- **After a fall began, the start is never over above `V`**, in no continuation of the run and at no time. -/
theorem fall_far (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {V L b₀ : ℝ} {l₀ f₀ : Fin w.1.n}
    (hV : V = L - 2 * ((palette w.1.col).card : ℝ) - 2)
    (h3 : ∃ f g, Inner w.1.n (placesAt r α c s f).1 ∧ Inner w.1.n (placesAt r α c s g).1 ∧ w.1.col f ≠ w.1.col g)
    (h : Fall V L (placesAt r α c s) (aimsAt r α c s) b₀ l₀ f₀) {t : ℕ} (ht : s ≤ t) (hO : Over r α c t) :
    ∃ i, (placesAt r α c t i).2 ≤ V := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  obtain ⟨f, g, hf, hg, hfg⟩ := h3
  have inn : ∀ {f}, Inner w.1.n (placesAt r α c s f).1 → ∀ t ≥ s, Inner w.1.n (placesAt r α c t f).1 := fun hf t ht =>
    same_inner hn (hc s le_rfl) (hc t ht) hf
  have key : Sunk r α c V L b₀ l₀ f₀ t := by
    clear hO
    induction t, ht using Nat.le_induction with
    | base => exact .inl h
    | succ t ht ih => exact sunk_step hδ hr ho hn h2 (fr t ht) hV ⟨f, g, inn hf t ht, inn hg t ht, hfg⟩ ih
  exact sunk_far ho hn h2 (by linarith [Nat.cast_nonneg (α := ℝ) (palette w.1.col).card]) ⟨f, inn hf t ht⟩ key hO

/-- **A homecoming stays one until the state is clean**: if the state at time `N` is not clean, all followers are then on the
row of an earlier homecoming. -/
theorem homing_lasts (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) (hs : s ≤ N)
    (hH : Homing (placesAt r α c s) (aimsAt r α c s)) (hC : ∀ t, s ≤ t → t ≤ N → ¬ Clean α c (r.posAt t) (aimAt r t) w.1.col) :
    ∃ H, ∀ f, Inner w.1.n (placesAt r α c N f).1 → (placesAt r α c N f).2 = H := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨H, h⟩ := SevenOver.coming_of_homing hH fun l hl => absurd rfl (base_ne ho hn hl.1)
  have key : ∀ t, s ≤ t → t ≤ N → Coming (placesAt r α c t) (aimsAt r α c t) H := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro hN
      have a := ih (by omega)
      by_cases hb : ∀ b l, Leads (placesAt r α c t) b l → (placesAt r α c t l).1 = b
      · exact absurd (SevenOver.coming_clean hn h2 (fr t ht) a hb) (hC t ht (by omega))
      · push Not at hb
        exact SevenOver.coming_step hδ hr hn h2 (fr t ht) a ⟨fun f hf => (a.foll f hf).1, fun b l hl =>
          ⟨⟨(a.lead b l hl).1.1.trans (a.lead b l hl).1.2.1, (a.lead b l hl).1.2.2⟩, (a.lead b l hl).2.1.1⟩, hb⟩
  exact ⟨H, fun f hf => ((key N hs le_rfl).foll f hf).1⟩

end runs

/-! ## The run of task 7190, seen from its level row -/

open SevenLowLooks
open Dodge (foldX IsFoll)

/-- The heights of the targets at time `44`: the followers `1`, `4`, `5` have old ones. -/
def aims44 : Fin 6 → ℝ := hts (-dep - 11 / 4) (-(5 / 2)) (-dep) (-dep) (-(5 / 2)) (-(5 / 2))

/-- **The run of `SevenLowLooks.bad_run` up to time `44`**, with the targets at the times `0` and `44`. -/
theorem late_run : ∃ r : TRun, EAdmitted (axesAt dl) tw.1 r ∧ (∀ u ≤ 44, ∃ a b h, Rg a ∧ Dodge.Ok b ∧ r.posAt u = plc a b h) ∧
    (r.posAt 0 = plc (-dep) (-dep) h₀ ∧ aimAt r 0 = plc (-dep) (-dep) h₀) ∧
    r.posAt 44 = plc 0 (1 / 2) hLast ∧ aimAt r 44 = plc 0 (1 / 2) aims44 := by
  have H := t44
  have hs := glue_state run₀ 44 tailEv (fun _ => stopAdv 1)
  have hadm : EAdmitted (axesAt dl) tw.1 (glue run₀ 44 tailEv (fun _ => stopAdv 1)) := ⟨rfl, glue_fair run₀ 44 _,
    glue_adv run₀ 44 _ _ _ (fun _ => stopAdv_ok dl _) fun _ => stopAdv_ok dl 1⟩
  obtain ⟨r, hr⟩ : ∃ r : TRun, r = glue run₀ 44 tailEv (fun _ => stopAdv 1) := ⟨_, rfl⟩
  rw [← hr] at hs hadm
  have pos : ∀ t ≤ 44, ∀ p, At (run₀.state t) p → r.posAt t = p := fun t ht p hA => by
    funext i
    exact (congrArg (fun s : TState => (s.conf i).1.1) (hs t ht)).trans (congrArg (fun c => c.1.1) (hA i))
  have aim : ∀ t ≤ 44, ∀ i : Fin 6, aimAt r t i = Two.aimBy program (run₀.state t) i := fun t ht i =>
    congrArg (fun s : TState => Two.aimBy program s i) (hs t ht)
  have idle : ∀ t ≤ 44, ∀ p, At (run₀.state t) p → ∀ i : Fin 6, (run₀.state t).phase i = .idle → aimAt r t i = p i :=
    fun t ht p hA i hi => by
      rw [aim t ht]
      unfold Two.aimBy; rw [hi]
      exact congrArg (fun c => c.1.1) (hA i)
  have moving : ∀ i : Fin 6, ∀ z, (run₀.state 44).phase i = .moving z → aimAt r 44 i = z := fun i z hi => by
    rw [aim 44 le_rfl]
    unfold Two.aimBy; rw [hi]
  refine ⟨r, hadm, fun u hu => ?_, ⟨pos 0 (by norm_num) _ t0.at_, funext fun i => ?_⟩, pos 44 le_rfl _ H.at_, funext fun i => ?_⟩
  · obtain ⟨a, b, h, ha, hb, hA⟩ := H.fine u hu
    exact ⟨a, b, h, ha, hb, pos u hu _ hA⟩
  · exact idle 0 (by norm_num) _ t0.at_ i ((t0.phase i).trans (by fin_cases i <;> rfl))
  · fin_cases i
    · exact idle 44 le_rfl _ H.at_ 0 (H.phase 0)
    · exact moving 1 _ (H.phase 1)
    · exact idle 44 le_rfl _ H.at_ 2 (H.phase 2)
    · exact idle 44 le_rfl _ H.at_ 3 (H.phase 3)
    · exact moving 4 _ (H.phase 4)
    · exact moving 5 _ (H.phase 5)

/-- The state at time `44` is a fall to `-√3/6 - 35/4`. -/
theorem fall44 : Fall (-dep - 35 / 4) (-dep - 11 / 4) (fld 0 (1 / 2) hLast) (fld 0 (1 / 2) aims44) (5 / 2) 3 0 := by
  have p1 := dep_gt
  have p2 := dep_lt
  have w3 : Wide (foldX 0 (1 / 2) 3) (5 / 2) := Dodge.wide_r ok_half
  have o3 : offs (5 / 2) (foldX 0 (1 / 2) 3) = 1 / 2 := by rw [offs_r, fx3]; ring
  refine ⟨fun f hf => ?_, ⟨inner_j (s := 0) (s' := 1 / 2) f0, rfl, rfl⟩, fun b l hl => ?_, ⟨⟨base_r, w3⟩, ?_, ?_⟩, .inr ⟨?_, rfl⟩⟩
  · have hj : IsFoll f := by
      by_contra hj
      rcases Dodge.lead_cases hj with rfl | rfl
      · exact hf _ base_l (Dodge.wide_l rg0.ok)
      · exact hf _ base_r w3
    refine all_foll (p := fun f => -dep - 11 / 4 ≤ hLast f ∧ -dep - 11 / 4 ≤ aims44 f) ?_ ?_ ?_ ?_ f hj
    · exact ⟨le_refl (-dep - 11 / 4), le_refl (-dep - 11 / 4)⟩
    all_goals exact ⟨by show -dep - 11 / 4 ≤ -dep - 3 / 2; linarith, by show -dep - 11 / 4 ≤ -(5 / 2); linarith⟩
  · have hj : l = 2 ∨ l = 3 := by
      refine Dodge.lead_cases fun hj => ?_
      exact inner_j (s := 0) (s' := 1 / 2) hj b hl.1 hl.2
    refine ⟨0, by linarith, .inr (.inl ?_)⟩
    rcases hj with rfl | rfl
    all_goals exact ⟨rfl, by show -dep - 35 / 4 ≤ -dep; linarith, le_refl (-dep), by show -dep ≤ 0; linarith⟩
  · show 2 / 5 ≤ offs (5 / 2) (foldX 0 (1 / 2) 3); rw [o3]; norm_num
  · show 2 / 5 ≤ offs (5 / 2) (foldX 0 (1 / 2) 3); rw [o3]; norm_num
  · show offs (5 / 2) (foldX 0 (1 / 2) 3) ≠ 2 / 5; rw [o3]; norm_num

/-- The start is a level row in the sense of `RowPhase`: every robot is at its place. -/
theorem start_row : RowPhase (plc (-dep) (-dep) h₀) (plc (-dep) (-dep) h₀) := by
  have p1 := dep_pos
  have hx : ∀ i, plc (-dep) (-dep) h₀ i 0 = Dodge.spotX (-dep) (-dep) i := fun i => pt_zero _ _
  have hy : ∀ i, plc (-dep) (-dep) h₀ i 1 = 0 := fun i => start_height i
  have ord := Dodge.spotX_mono rgd.ok rgd.ok
  refine ⟨-(5 / 2), 5 / 2, Equiv.refl _, by norm_num, fun i j => by rw [hy, hy], fun _ => rfl, fun i j hij => ?_, fun i => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · have := ord hij
    rw [hx, hx]; exact ⟨this, this, this, this⟩
  · rw [hx]
    unfold Two.place
    fin_cases i
    · left; constructor <;> norm_num [Dodge.spotX]
    · left; constructor <;> norm_num [Dodge.spotX]
    · right; constructor <;> norm_num [Dodge.spotX]
      linarith
    · left; constructor <;> norm_num [Dodge.spotX]
      linarith
    · left; constructor <;> norm_num [Dodge.spotX]
    · left; constructor <;> norm_num [Dodge.spotX]
  · obtain rfl : i = 0 := Fin.ext hi
    exact hx 0
  · obtain rfl : i = 5 := Fin.ext hi
    exact hx 5

theorem start_wide : 2 * ((1 : ℝ) * half tw.1.n) ≤ width tw.1 + 2 * height tw.1 := by
  have e0 : tw.1.start (0 : Fin 6) 0 = -(5 / 2) := pt_zero _ _
  have e5 : tw.1.start (5 : Fin 6) 0 = 5 / 2 := pt_zero _ _
  have bd : ∀ k, BddAbove (Set.range fun i => tw.1.start i k) := fun k => (Set.finite_range _).bddAbove
  have bd' : ∀ k, BddBelow (Set.range fun i => tw.1.start i k) := fun k => (Set.finite_range _).bddBelow
  have a : tw.1.start (5 : Fin 6) 0 ≤ ⨆ i, tw.1.start i 0 := le_ciSup (bd 0) (5 : Fin 6)
  have a' : ⨅ i, tw.1.start i 0 ≤ tw.1.start (0 : Fin 6) 0 := ciInf_le (bd' 0) (0 : Fin 6)
  have c : tw.1.start (0 : Fin 6) 1 ≤ ⨆ i, tw.1.start i 1 := le_ciSup (bd 1) (0 : Fin 6)
  have c' : ⨅ i, tw.1.start i 1 ≤ tw.1.start (0 : Fin 6) 1 := ciInf_le (bd' 1) (0 : Fin 6)
  have h6 : half tw.1.n = 5 / 2 := Dodge.half_six
  unfold width height
  rw [h6]
  linarith

/-- The leaders at the start: `√3/6` inside their bases. -/
theorem start_lead {b : ℝ} {l : Fin 6} (hl : Leads (fld (-dep) (-dep) h₀) b l) : offs b (fld (-dep) (-dep) h₀ l).1 = -dep := by
  rcases lead_j rgd rgd hl.1 hl.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show offs (-(5 / 2)) (foldX (-dep) (-dep) 2) = _; rw [offs_l, fx2]; ring
  · show offs (5 / 2) (foldX (-dep) (-dep) 3) = _; rw [offs_r, fx3]; ring

/-- **One admitted run from an idle level row, both leaders inside their bases, in which the start is never over near the
row**: whenever it is over, some robot is more than `9 = 3 κ + 3` below the row. -/
theorem row_run : ∃ r : TRun, EAdmitted (axesAt dl) tw.1 r ∧ Framed 1 0 (r.posAt 0) (aimAt r 0) ∧
    RowPhase (r.posAt 0) (aimAt r 0) ∧ (∀ b l, Leads (placesAt r 1 0 0) b l →
      offs b (placesAt r 1 0 0 l).1 = -dep ∧ aimsAt r 1 0 0 l = placesAt r 1 0 0 l) ∧
    ∀ T, ¬ SevenRowRest.OverNear r 1 0 0 T := by
  obtain ⟨r, hr, hF, ⟨hp0, ha0⟩, hp, ha⟩ := late_run
  have p1 := dep_gt
  have hδ : (0 : ℝ) < dl := by norm_num
  have h5 : 5 ≤ tw.1.n := by show 5 ≤ 6; norm_num
  have ho : ¬ Odd tw.1.n := Dodge.not_odd_six
  have hFr : Framed 1 0 (r.posAt 0) (aimAt r 0) := by
    rw [hp0, ha0]
    have hc := Dodge.cell_pos rgd.ok rgd.ok h₀
    exact ⟨one_pos, Dodge.cellOf, fun j => ⟨hc j, hc j⟩⟩
  have fr : ∀ t ≥ 0, Framed 1 0 (r.posAt t) (aimAt r t) := p2_frame dl hδ tw r hr h5 team_colours 1 0 0 hFr
  have x0 : placesAt r 1 0 0 = fld (-dep) (-dep) h₀ := by
    show shape 6 1 0 (r.posAt 0) = _
    rw [hp0]; exact shape_plc rgd.ok rgd.ok _
  have y0 : aimsAt r 1 0 0 = fld (-dep) (-dep) h₀ := by
    show shape 6 1 0 (aimAt r 0) = _
    rw [ha0]; exact shape_plc rgd.ok rgd.ok _
  have x4 : placesAt r 1 0 44 = fld 0 (1 / 2) hLast := by
    show shape 6 1 0 (r.posAt 44) = _
    rw [hp]; exact shape_plc rg0.ok ok_half _
  have y4 : aimsAt r 1 0 44 = fld 0 (1 / 2) aims44 := by
    show shape 6 1 0 (aimAt r 44) = _
    rw [ha]; exact shape_plc rg0.ok ok_half _
  have i0 : Inner tw.1.n (placesAt r 1 0 44 (0 : Fin 6)).1 := by rw [x4]; exact inner_j (s := 0) (s' := 1 / 2) f0
  have i1 : Inner tw.1.n (placesAt r 1 0 44 (1 : Fin 6)).1 := by rw [x4]; exact inner_j (s := 0) (s' := 1 / 2) f1
  have hfall : Fall (-dep - 35 / 4) (-dep - 11 / 4) (placesAt r 1 0 44) (aimsAt r 1 0 44) (5 / 2) (3 : Fin 6) (0 : Fin 6) := by
    rw [x4, y4]; exact fall44
  refine ⟨r, hr, hFr, by rw [hp0, ha0]; exact start_row, fun b l hl => ?_, ?_⟩
  · rw [x0] at hl ⊢
    rw [y0]
    exact ⟨start_lead hl, rfl⟩
  rintro T ⟨u, -, -, hO, hN⟩
  rcases le_total 44 u with hu | hu
  · obtain ⟨i, hi⟩ := fall_far hδ hr ho h5 team_colours (fr 44 (Nat.zero_le _)) (by rw [team_card]; ring)
      ⟨(0 : Fin 6), (1 : Fin 6), i0, i1, by show hue 0 ≠ hue 1; decide⟩ hfall hu hO
    have hi : (r.posAt u i 1 - 0) / 1 ≤ -dep - 35 / 4 := hi
    have a := (abs_le.1 (hN i).1).1
    have e0 : r.posAt 0 i 1 = 0 := by rw [hp0]; exact start_height i
    rw [team_card, e0] at a
    linarith
  · have nc : ¬ Clean 1 0 (r.posAt 44) (aimAt r 44) tw.1.col := fun hC => by
      have hN : |(placesAt r 1 0 44 (3 : Fin 6)).1 - 5 / 2| < 1 / 3 :=
        ((Six.Service.clean_iff h5 team_colours tw.2.2.2).1 hC).2.1 _ _ hfall.out.1
      rw [← offs_abs] at hN
      linarith [le_abs_self (offs (5 / 2) (placesAt r 1 0 44 (3 : Fin 6)).1), hfall.out.2.1]
    rcases hO with hO | hO | hO
    · exact never_clean hr nc hu hO
    · obtain ⟨a, b, h, ha', hb', e⟩ := hF u hu
      have e2 : shape tw.1.n 1 0 (r.posAt u) = fld a b h := by rw [e]; exact shape_plc ha'.ok hb' _
      rw [e2] at hO
      have := (hO (-(5 / 2)) (2 : Fin 6) ⟨base_l, Dodge.wide_l ha'.ok⟩).1.1
      change offs _ (foldX a b 2) = _ at this
      rw [fx2, offs_l] at this
      linarith [ha'.2]
    · obtain ⟨H, hH⟩ := homing_lasts hδ hr ho h5 team_colours (fr u (Nat.zero_le _)) hu hO fun t _ ht => never_clean hr nc ht
      have e := (hH _ i0).trans (hH _ i1).symm
      rw [x4] at e
      have e : -dep - 11 / 4 = -dep - 3 / 2 := e
      linarith

/-! ## The refutation -/

/-- **`InsideEnds` of `SevenRowEven` is false**: the bound `3 κ + 3` on the way down is too small. -/
theorem not_insideEnds : ¬ SevenRowEven.InsideEnds := by
  rintro ⟨C, H⟩
  obtain ⟨r, hr, hFr, hR, hl, hno⟩ := row_run
  have p1 := dep_pos
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C * epochs dl tw.1) 0
  refine hno T (H dl (by norm_num) tw (by show 5 ≤ 6; norm_num) Dodge.not_odd_six team_colours r hr 1 0 0 hFr hR ?_ ?_
    start_wide T hT)
  · rintro ⟨b, l, h, a, -⟩
    linarith [(hl b l h).1]
  · intro hh
    obtain ⟨-, e, he⟩ := id hFr
    obtain ⟨b, l, h⟩ := lead_ex (x := placesAt r 1 0 0) (e := e) (by show 5 ≤ 6; norm_num) fun j => (he j).1
    linarith [(hl b l h).1, (hh b l h).1]

/-- **`RowOver` for even `n` is false** as it is stated. -/
theorem not_rowOver_even : ¬ SevenRowRest.RowOverFor fun n => ¬ Odd n := by
  rintro ⟨C, H⟩
  obtain ⟨r, hr, hFr, hR, -, hno⟩ := row_run
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C * epochs dl tw.1) 0
  exact hno T (H dl (by norm_num) tw (by show 5 ≤ 6; norm_num) Dodge.not_odd_six team_colours r hr 1 0 0 hFr hR start_wide T hT)

/-- **`RowOver` is false** as it is stated, S5 of task 7113. -/
theorem not_rowOver : ¬ RowOver := by
  rintro ⟨C, H⟩
  obtain ⟨r, hr, hFr, hR, -, hno⟩ := row_run
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C * epochs dl tw.1) 0
  exact hno T (H dl (by norm_num) tw (by show 5 ≤ 6; norm_num) team_colours r hr 1 0 0 hFr hR start_wide T hT)

end SevenRowInside

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
