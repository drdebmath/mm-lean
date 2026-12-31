module

public import MobilityMatters.Survey.Separation.Async.SevenNoSink
public import MobilityMatters.Survey.Separation.Async.SevenSeen

@[expose] public section

/-!
# Seventh revision for `separation/async`: one `Ξ` in the final phase, for `SevenSeen.InsideEnds`

Hub task 7196.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenSeen.InsideEnds` is OPEN: neither proved nor refuted here.**  Proved is the first step for even `n ≥ 8`, in a stretch
that is a final phase: after four epochs there is one `Ξ` for all places and pending targets of followers (and, in `one_xi`,
all readings), and at least
`n - 4` followers rest exactly on their rows of this `Ξ`.  It is not yet an `Over` epoch.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: its first step, with the hypotheses of `InsideEnds` | `SevenSeenInside.inside_one_xi` | PROVED (CONDITIONAL: `n ≥ 8` even, `NoService`, `NoSignal`) |
| ours: the same from the views of the leaders | `SevenSeenInside.one_xi` | PROVED (CONDITIONAL: `n ≥ 8`, `NoSignal`, `FinalViews`, four epochs) |
| ours: at least `n - 4` of the `n - 2` followers are not extreme | `SevenSeenInside.many` | PROVED, for a `SevenMixed.Duo` |
| p. 188, LAST SIGNAL: a leader's view of the final phase, any own colour | `SevenSeenInside.one_off` | PROVED, for a `Duo` |
| p. 188, LAST SIGNAL: both leaders' views | `SevenSeenInside.not_both` | PROVED, for a `Duo` |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `NoSignal`: whenever a *Look* moves a follower, both leaders are exactly on their base columns.
* `NoService`: no *Look* of a leader sees `InService`, whatever own colour it takes.
* `FinalViews`: each *Look* of a leader sees `InFinal` for some own colour, perhaps a wrong one, and some `Ξ`.  In
  `inside_one_xi` this is derived from `Seen`, `Inside` and `NoService`.

A `Duo` is an admitted run with even `n ≥ 5`, two colours and two leaders; `duo_of` gives one for each start that is a frame.

## Why

A follower is *extreme* (`SevenNoSink.Key`) if it is the closest one of the colour of a leader to the base of that leader; there
are at most two of them, one for each leader (`many`).

1. By `SevenNoSink`, each *Look* that moves a follower sees the other followers that are not extreme **exactly** on their rows, and
   a follower that is not extreme moves only if it takes a wrong colour for its own.
2. Two consecutive such *Looks* of robots that are not extreme are by the same robot (`same_next`): otherwise the reading `Ξ`
   jumps by at least `3/4`, while a third robot, exact both times, moves by at most `1/2`.  So after one epoch only one robot of
   them can move (`same_all`).
3. In a view of a leader at most one follower that is not extreme is off its row (`one_off`).  So two of three resting robots
   agree in each pair of views, and all views and *Looks* read one `Ξ`.
4. The windows of `1/4` around different rows are disjoint (`same_row`).  So after the next *Look* of a leader nobody can take a
   wrong colour, and the last robot rests too.
5. A follower that is off its row takes itself for the one that is called, by the side on which it is.  Both leaders cannot be
   called by the same resting follower (`not_both`), so the followers that are not extreme rest exactly on their rows.

## What is left for `InsideEnds` (a flat list)

1. Even `n ≥ 8`: stretches in which `NoSignal` or `NoService` fails.  By hand, not proved: a leader with a final view has its
   destination on its base column, so `NoSignal` should hold once the leaders have arrived.
2. Even `n ≥ 8`: from one `Ξ` to `Over`, that is, the at most two extreme followers and the leaders' own heights.
3. `n = 6`: there may be only two followers that are not extreme, and step 2 needs three.
4. Odd `n`: one leader on the middle column and the homecoming; `Duo` does not cover it.

No search and no simulation was run for this file; the belief that `InsideEnds` is true for even `n` is by hand only.
The file imports `SevenNoSink` (task 7195), which was submitted but not yet accepted when this was written.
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

namespace SevenSeenInside

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (Ext Read Moves ReadAt Key looks_same)

/-! ## One view of a leader in the final phase -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {p j : Fin n} {a : Fin m} {Ξ : ℝ}

/-- The `Ξ` for which robot `j` is exactly on the row of its colour. -/
def lev (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (j : Fin n) : ℝ := (x j).2 + rk (palette col) (col j) + 1 / 2

/-- The places with the true colours, but with the colour `a` for robot `p`. -/
abbrev seenBy (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (p : Fin n) (a : Fin m) : GridView m :=
  Finset.univ.image fun i => (x i, if i = p then a else col i)

theorem mem_seenBy (h : j ≠ p) : (x j, col j) ∈ seenBy col x p a :=
  Finset.mem_image.2 ⟨j, Finset.mem_univ _, by simp [h]⟩

theorem off_lev : off (palette col) Ξ (x j, col j) = lev col x j - Ξ := by
  unfold off row lev; simp only; ring

/-- Every follower is within `1/4` of its row. -/
theorem final_near (h : InFinal n (palette col) (seenBy col x p a) Ξ) (hj : Inner n (x j).1) (hp : j ≠ p) :
    |lev col x j - Ξ| ≤ 1 / 4 := by
  have := (h.1 _ (mem_seenBy hp) hj.foll).1
  rwa [off_lev] at this

/-- Who is off its row calls a leader of its own colour, and is the closest one of this colour. -/
theorem final_off (h : InFinal n (palette col) (seenBy col x p a) Ξ) (hj : Inner n (x j).1) (hp : j ≠ p)
    (hne : lev col x j ≠ Ξ) : ∃ β q, Leads x β q ∧ (if q = p then a else col q) = col j ∧
      (∀ k, k ≠ p → Inner n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|) ∧
      ((lev col x j < Ξ ∧ Own β (x j).1) ∨ (Ξ < lev col x j ∧ ¬ Own β (x j).1)) := by
  obtain ⟨-, ⟨β, q, hq, hw, hc, hC⟩, -⟩ := (h.1 _ (mem_seenBy hp) hj.foll).2 (by rw [off_lev]; exact sub_ne_zero.2 hne)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
  refine ⟨β, q, ⟨hC.1, hw⟩, hc, fun k hk hi e => hC.2.1 _ (mem_seenBy hk) hi.foll e, ?_⟩
  have hs := hC.2.2
  rw [off_lev, sub_neg, sub_pos] at hs
  exact hs

/-- The windows of `1/4` around two different rows are disjoint. -/
theorem same_row {i k : ℕ} {y : ℝ} (h : |y + i + 1 / 2 - Ξ| ≤ 1 / 4) (h' : |y + k + 1 / 2 - Ξ| ≤ 1 / 4) : i = k := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 h'
  rcases Nat.lt_trichotomy i k with hlt | rfl | hlt
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    linarith
  · rfl
  · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    linarith

theorem way_rest (q : ℝ × ℝ) (β : ℝ) : partWay q q β = q := by unfold partWay; simp

end views

/-! ## The followers in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n}

theorem read_swap {n m : ℕ} {F : Fin n → Prop} {ξ : Fin n → ℝ} {col : Fin n → Fin m} {b b' : ℝ} {l l' : Fin n}
    {x : Fin n → ℝ × ℝ} {i : Fin n} {z : ℝ × ℝ} {Ξ : ℝ} {c : Fin m} (R : Read F ξ col b' b l' l x i z Ξ c) :
    Read F ξ col b b' l l' x i z Ξ c :=
  ⟨R.mem, R.near, R.goal, Or.symm R.me, fun j hj h => ⟨(R.ext j hj h).1, Or.symm (R.ext j hj h).2⟩,
    fun h => ⟨(R.full h).1.symm, fun k hk e => ((R.full h).2 k hk e).symm⟩⟩

/-- **No signal is obeyed** from time `s` to `T`: whenever a *Look* moves a follower, both leaders are on their base columns. -/
def NoSignal (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ u, s ≤ u → u < T → ∀ g, Inner w.1.n (plc r α c u g).1 → Moves r α c u g →
    ∀ β p, Leads (plc r α c u) β p → (plc r α c u p).1 = β

/-- **All leaders see a final phase** from time `s` to `T`, each for some own colour and some `Ξ`. -/
def FinalViews (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ u, s ≤ u → u < T → ∀ β p, Leads (plc r α c u) β p → r.Looks u p →
    ∃ a Ξ, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) p a) Ξ

variable (D : Duo r α c e b b' l l')

include D

theorem ne_lead {t : ℕ} {g : Fin w.1.n} (h : Inner w.1.n (plc r α c t g).1) : l ≠ g ∧ l' ≠ g :=
  ⟨fun e => h b (D.lead t).1 (e ▸ (D.lead t).2), fun e => h b' (D.lead' t).1 (e ▸ (D.lead' t).2)⟩

/-- Every *Look* that moves a follower while no signal is obeyed is a `Read`, for both halves. -/
theorem read_any {s T u : ℕ} {g : Fin w.1.n} (hB : NoSignal r α c s T) (h1 : s ≤ u) (h2 : u < T)
    (hg : Inner w.1.n (plc r α c 0 g).1) (h : Moves r α c u g) : ∃ Ξ a, ReadAt r α c b b' l l' u g Ξ a := by
  have hc := hB u h1 h2 g (D.inner u hg) h
  by_cases ho : Own b (plc r α c 0 g).1
  · exact SevenNoSink.read_at D (hc b l (D.lead u)) ⟨hg, ho⟩ h
  · have hbb : b' = -b := by
      have hne := D.ne
      rcases (base_even D.even).1 (D.lead 0).1 with h3 | h3 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h4 | h4
      · exact absurd (h3.trans h4.symm) hne
      · rw [h3, h4]
      · rw [h3, h4, neg_neg]
      · exact absurd (h3.trans h4.symm) hne
    have ho' : Own b' (plc r α c 0 g).1 := by
      unfold Own at ho ⊢
      rw [hbb, mul_neg]
      linarith [not_le.1 ho]
    obtain ⟨Ξ, a, R⟩ := SevenNoSink.read_at D.symm (hc b' l' (D.lead' u)) ⟨hg, ho'⟩ h
    exact ⟨Ξ, a, read_swap R⟩

/-- **At least `n - 4` followers are not extreme.** -/
theorem many : ∃ N : Finset (Fin w.1.n), w.1.n ≤ N.card + 4 ∧
    ∀ g, g ∈ N ↔ Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g := by
  have C := SevenNoSink.cols D
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin w.1.n), T = Finset.univ.filter fun g => Inner w.1.n (plc r α c 0 g).1 := ⟨_, rfl⟩
  have mT : ∀ g, g ∈ T ↔ Inner w.1.n (plc r α c 0 g).1 := fun g => by rw [hT, Finset.mem_filter]; simp
  have h1 : w.1.n ≤ T.card + 2 := by
    have hs : (Finset.univ : Finset (Fin w.1.n)) ⊆ T ∪ {l, l'} := fun g _ => by
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hg : Inner w.1.n (plc r α c 0 g).1
      · exact .inl ((mT g).2 hg)
      · obtain ⟨β, hb, hw⟩ := base_of_not_inner hg
        exact .inr ((D.third (t := 0) ⟨hb, hw⟩).imp And.right And.right)
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (Nat.add_le_add_left Finset.card_le_two _)
  have side : ∀ {β : ℝ} {j : Fin w.1.n}, (∀ p q, Inner w.1.n (plc r α c 0 p).1 → Inner w.1.n (plc r α c 0 q).1 →
      |(plc r α c 0 p).1 - β| = |(plc r α c 0 q).1 - β| → p = q) →
      (T.filter fun g => w.1.col j = w.1.col g ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
        |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|).card ≤ 1 := by
    intro β j h
    refine Finset.card_le_one.2 fun g hg g' hg' => ?_
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 hg
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hg'
    have a1 := (mT _).1 a1
    have b1 := (mT _).1 b1
    exact h g g' a1 b1 (le_antisymm (a3 g' b1 (b2.symm.trans a2)) (b3 g a1 (a2.symm.trans b2)))
  have s1 := side (β := b) (j := l) fun p q hp hq h => C.inj p q hp hq (C.far p q hp hq h)
  have s2 := side (β := b') (j := l') fun p q hp hq h => C.inj p q hp hq (C.far' p q hp hq h)
  refine ⟨T.filter fun g => ¬ Key r α c b b' l l' g, ?_, fun g => by rw [Finset.mem_filter, mT]⟩
  · have hsub : T ⊆ (T.filter fun g => ¬ Key r α c b b' l l' g) ∪ ((T.filter fun g => w.1.col l = w.1.col g ∧
        ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
          |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|) ∪
        T.filter fun g => w.1.col l' = w.1.col g ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
          |(plc r α c 0 g).1 - b'| ≤ |(plc r α c 0 k).1 - b'|) := by
      intro g hg
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      by_cases h : Key r α c b b' l l' g
      · rcases id h with h | h
        · exact .inr (.inl ⟨hg, h⟩)
        · exact .inr (.inr ⟨hg, h⟩)
      · exact .inl ⟨hg, h⟩
    have h5 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega

/-- **In a view of a leader, also with a wrong own colour, at most one follower that is not extreme is off its row.** -/
theorem one_off {t : ℕ} {β₀ : ℝ} {p g g' : Fin w.1.n} {a : Fin w.1.m} {Ξ : ℝ} (hp : Leads (plc r α c t) β₀ p)
    (h : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ)
    (hg : Inner w.1.n (plc r α c 0 g).1) (hg' : Inner w.1.n (plc r α c 0 g').1) (kg : ¬ Key r α c b b' l l' g)
    (kg' : ¬ Key r α c b b' l l' g') (hne : g ≠ g') :
    lev w.1.col (plc r α c t) g = Ξ ∨ lev w.1.col (plc r α c t) g' = Ξ := by
  have C := SevenNoSink.cols D
  have np : ∀ {k}, Inner w.1.n (plc r α c 0 k).1 → k ≠ p := fun hk e => D.inner t hk β₀ hp.1 (e ▸ hp.2)
  have key : ∀ {k}, Inner w.1.n (plc r α c 0 k).1 → ¬ Key r α c b b' l l' k → lev w.1.col (plc r α c t) k ≠ Ξ →
      a = w.1.col k ∧ ∀ k', Inner w.1.n (plc r α c 0 k').1 → w.1.col k' = w.1.col k →
        |(plc r α c 0 k).1 - β₀| ≤ |(plc r α c 0 k').1 - β₀| := by
    intro k hk kk hoff
    obtain ⟨β, q, hl, hc, hcl, -⟩ := final_off h (D.inner t hk) (np hk) hoff
    have hcl' : ∀ k', Inner w.1.n (plc r α c 0 k').1 → w.1.col k' = w.1.col k →
        |(plc r α c 0 k).1 - β| ≤ |(plc r α c 0 k').1 - β| := fun k' hk' e => by
      have := hcl k' (np hk') (D.inner t hk') e
      rwa [D.column t hk, D.column t hk'] at this
    by_cases hq : q = p
    · subst hq
      rw [wide_unique D.n5 hp.1 hl.1 hp.2 hl.2]
      exact ⟨by simpa using hc, hcl'⟩
    · exfalso
      have hc : w.1.col q = w.1.col k := by simpa [hq] using hc
      rcases D.third hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact kk (.inl ⟨hc, hcl'⟩)
      · exact kk (.inr ⟨hc, hcl'⟩)
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, d1⟩ := key hg kg hcon.1
  obtain ⟨c2, d2⟩ := key hg' kg' hcon.2
  have hd := le_antisymm (d1 g' hg' (c2.symm.trans c1)) (d2 g hg (c1.symm.trans c2))
  rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hne (C.inj g g' hg hg' (C.far g g' hg hg' hd))
  · exact hne (C.inj g g' hg hg' (C.far' g g' hg hg' hd))

/-- **A follower that is not extreme and is off its row cannot be seen in a final phase of one `Ξ` by both leaders**: each of them
takes itself for the leader that this follower calls. -/
theorem not_both {t t' : ℕ} {g : Fin w.1.n} {a a' : Fin w.1.m} {Ξ : ℝ}
    (h : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ)
    (h' : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t') l' a') Ξ)
    (hg : Inner w.1.n (plc r α c 0 g).1) (kg : ¬ Key r α c b b' l l' g) (e1 : plc r α c t' g = plc r α c t g) :
    lev w.1.col (plc r α c t) g = Ξ := by
  by_contra hoff
  have hcol : OnCol w.1.n (plc r α c 0 g).1 := ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells 0) hg⟩
  have key : ∀ {t p β₀ a}, (p = l ∨ p = l') → Leads (plc r α c t) β₀ p →
      InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ → lev w.1.col (plc r α c t) g ≠ Ξ →
      (lev w.1.col (plc r α c t) g < Ξ ∧ Own β₀ (plc r α c 0 g).1) ∨
        (Ξ < lev w.1.col (plc r α c t) g ∧ ¬ Own β₀ (plc r α c 0 g).1) := by
    intro t p β₀ a hp hl₀ h hoff
    have np : ∀ {k}, Inner w.1.n (plc r α c 0 k).1 → k ≠ p := fun hk e => by
      rcases hp with rfl | rfl
      · exact (ne_lead D hk).1 e.symm
      · exact (ne_lead D hk).2 e.symm
    obtain ⟨β, q, hl, hc, hcl, hs⟩ := final_off h (D.inner t hg) (np hg) hoff
    rw [D.column t hg] at hs
    by_cases hq : q = p
    · subst hq
      rwa [wide_unique D.n5 hl₀.1 hl.1 hl₀.2 hl.2]
    · exfalso
      have hc : w.1.col q = w.1.col g := by simpa [hq] using hc
      have hcl' : ∀ k', Inner w.1.n (plc r α c 0 k').1 → w.1.col k' = w.1.col g →
          |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k').1 - β| := fun k' hk' e => by
        have := hcl k' (np hk') (D.inner t hk') e
        rwa [D.column t hg, D.column t hk'] at this
      rcases D.third hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact kg (.inl ⟨hc, hcl'⟩)
      · exact kg (.inr ⟨hc, hcl'⟩)
  have e2 : lev w.1.col (plc r α c t') g = lev w.1.col (plc r α c t) g := by unfold lev; rw [e1]
  have k1 := key (.inl rfl) (D.lead t) h hoff
  have k2 := key (.inr rfl) (D.lead' t') h' (by rwa [e2])
  rw [e2] at k2
  rcases k1 with ⟨s1, o1⟩ | ⟨s1, o1⟩ <;> rcases k2 with ⟨s2, o2⟩ | ⟨s2, o2⟩
  · exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 hcol o1 o2)
  · linarith
  · linarith
  · exact D.ne (not_own_one (D.lead 0).1 (D.lead' 0).1 o1 o2)

/-- A robot that has looked, and since then never got a target that is not its place, rests. -/
theorem stuck {g : Fin w.1.n} {a t : ℕ} (hl : r.Looks a g) (hat : a < t) (h : ∀ u, a ≤ u → u < t → ¬ Moves r α c u g) :
    plc r α c t g = plc r α c a g ∧ tgt r α c t g = plc r α c a g := by
  induction t, (show a + 1 ≤ t from hat) using Nat.le_induction with
  | base =>
    refine ⟨by rw [(D.look hl).2.1], ?_⟩
    by_contra h'
    exact h a le_rfl (by omega) ⟨hl, h'⟩
  | succ t ht ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun u h1 h2 => h u h1 (by omega)
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | hk
    · rw [e1, e2, i1, i2, way_rest]; exact ⟨rfl, rfl⟩
    · have hk : r.Looks t g := hk.1
      have : tgt r α c (t + 1) g = plc r α c t g := by
        by_contra h'; exact h t (by omega) (by omega) ⟨hk, h'⟩
      rw [this, (D.look hk).2.1, i1]; exact ⟨rfl, rfl⟩

/-- **Without a new target a follower moves by at most `1/2`**, if it has looked since time `s`. -/
theorem shift {s T u v a : ℕ} {g : Fin w.1.n} (hB : NoSignal r α c s T) (hg : Inner w.1.n (plc r α c 0 g).1)
    (hl : r.Looks a g) (sa : s ≤ a) (au : a < u) (uv : u ≤ v) (vT : v ≤ T) (h : ∀ k, u ≤ k → k < v → ¬ Moves r α c k g) :
    |(plc r α c v g).2 - (plc r α c u g).2| ≤ 1 / 2 := by
  rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s ≤ u by omega) with h0 | ⟨k, h1, h2, h3, h4⟩
  · have e1 := (stuck D hl au fun k h1 h2 => h0 k (by omega) h2).1
    have e2 := (stuck D hl (au.trans_le uv) fun k h1 h2 => by
      rcases Nat.lt_or_ge k u with h3 | h3
      · exact h0 k (by omega) h3
      · exact h k h3 h2).1
    rw [e1, e2, sub_self, abs_zero]; norm_num
  · obtain ⟨Ξ, a', R⟩ := read_any D hB h1 (by omega) hg h3
    have k1 := (SevenNoSink.after D h3 h2 h4).1
    have k2 := (SevenNoSink.after D h3 (h2.trans_le uv) fun j h5 h6 => by
      rcases Nat.lt_or_ge j u with h7 | h7
      · exact h4 j h5 h7
      · exact h j h7 h6).1
    have k3 := abs_le.1 (R.way hg k1)
    have k4 := abs_le.1 (R.way hg k2)
    rw [abs_le]; constructor <;> linarith [k3.1, k3.2, k4.1, k4.2]

/-- **Two consecutive *Looks* that move robots that are not extreme are by the same robot.** -/
theorem same_next {s s₁ T u v : ℕ} {N : Finset (Fin w.1.n)} {f f' : Fin w.1.n} (hB : NoSignal r α c s T) (E : r.Epoch s s₁)
    (hN : 3 ≤ N.card) (hK : ∀ g ∈ N, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g) (h1 : s₁ ≤ u) (uv : u < v)
    (vT : v < T) (hf : f ∈ N) (hf' : f' ∈ N) (m1 : Moves r α c u f) (m2 : Moves r α c v f')
    (hno : ∀ k, u < k → k < v → ∀ g ∈ N, ¬ Moves r α c k g) : f = f' := by
  by_contra hne
  have s1 := E.1
  obtain ⟨g, hg⟩ : ((N.erase f).erase f').Nonempty := by
    rw [← Finset.card_pos]
    have h6 := Finset.pred_card_le_card_erase (s := N) (a := f)
    have h7 := Finset.pred_card_le_card_erase (s := N.erase f) (a := f')
    omega
  rw [Finset.mem_erase, Finset.mem_erase] at hg
  obtain ⟨gf', gf, hg⟩ := hg
  obtain ⟨a, d, h3, h4, h5, hl, -⟩ := E.2 g
  have sh := abs_le.1 (shift D hB (hK g hg).1 hl h3 (by omega : a < u) uv.le vT.le fun k h6 h7 => by
    rcases h6.eq_or_lt with rfl | h6
    · exact fun h => gf (looks_same h.1 m1.1)
    · exact hno k h6 h7 g hg)
  obtain ⟨Ξ, c₁, R⟩ := read_any D hB (by omega) (by omega) (hK f hf).1 m1
  obtain ⟨Ξ', c₂, R'⟩ := read_any D hB (by omega) vT (hK f' hf').1 m2
  have lf := ne_lead D (hK f hf).1
  have lf' := ne_lead D (hK f' hf').1
  have x1 := R.exact (hK g hg).1 gf lf.1 lf.2 (hK g hg).2
  have x2 := R'.exact (hK g hg).1 gf' lf'.1 lf'.2 (hK g hg).2
  have x3 := R'.exact (hK f hf).1 hne lf'.1 lf'.2 (hK f hf).2
  have x4 := abs_le.1 (R.way (hK f hf).1 (SevenNoSink.after D m1 uv fun k h6 h7 => hno k h6 h7 f hf).1)
  rcases le_abs.1 (R.false_colour (hK f hf).2) with h | h <;> linarith [x4.1, x4.2, sh.1, sh.2]

/-- **After one epoch all *Looks* that move robots that are not extreme are by one robot.** -/
theorem same_all {s s₁ T : ℕ} {N : Finset (Fin w.1.n)} (hB : NoSignal r α c s T) (E : r.Epoch s s₁) (hN : 3 ≤ N.card)
    (hK : ∀ g ∈ N, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g) : ∀ d u, s₁ ≤ u → u + d < T →
      ∀ f ∈ N, ∀ f' ∈ N, Moves r α c u f → Moves r α c (u + d) f' → f = f' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro u h1 h2 f hf f' hf' m1 m2
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact looks_same m1.1 m2.1
    by_cases h : ∃ k, 0 < k ∧ k < d ∧ ∃ g ∈ N, Moves r α c (u + k) g
    · obtain ⟨k, k0, k1, g, hg, m⟩ := h
      exact (ih k k1 u h1 (by omega) f hf g hg m1 m).trans
        (ih (d - k) (by omega) (u + k) (by omega) (by omega) g hg f' hf' m
          (by rwa [show u + k + (d - k) = u + d by omega]))
    · refine same_next D hB E hN hK h1 (by omega) h2 hf hf' m1 m2 fun k h3 h4 g hg m => h ⟨k - u, by omega, by omega, g, hg, ?_⟩
      rwa [show u + (k - u) = k by omega]

/-- **One `Ξ`**, `n ≥ 8`: a stretch in which no signal is obeyed and all leaders see a final phase, each for some own colour.
After four epochs there is one `Ξ` for all: every place and every target of a follower is within `1/4` of the row of its **true**
colour; since the end of the second epoch every leader and every follower that moves reads this `Ξ`; and every follower that is
not extreme rests **exactly** on its row (at least `n - 4` of them, `many`). -/
theorem one_xi (hn : 8 ≤ w.1.n) {s s₁ s₂ s₃ s₄ T : ℕ} (hB : NoSignal r α c s T) (hV : FinalViews r α c s T)
    (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (hT : s₄ ≤ T) : ∃ Ξ,
    (∀ t, s₄ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 →
      |lev w.1.col (plc r α c t) g - Ξ| ≤ 1 / 4 ∧ |lev w.1.col (tgt r α c t) g - Ξ| ≤ 1 / 4) ∧
    (∀ t, s₂ ≤ t → t ≤ T → ∀ β p a Ξ', Leads (plc r α c t) β p →
      InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ' → Ξ' = Ξ) ∧
    (∀ t, s₂ ≤ t → t < T → ∀ g a Ξ', Inner w.1.n (plc r α c 0 g).1 → ReadAt r α c b b' l l' t g Ξ' a → Ξ' = Ξ) ∧
    ∀ g, Inner w.1.n (plc r α c 0 g).1 → ¬ Key r α c b b' l l' g → ∀ t, s₃ ≤ t → t ≤ T →
      tgt r α c t g = plc r α c t g ∧ lev w.1.col (plc r α c t) g = Ξ := by
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  obtain ⟨N, hN, hNK⟩ := many D
  have hK : ∀ g ∈ N, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key r α c b b' l l' g := fun g hg => (hNK g).1 hg
  -- only one robot `f` of `N` gets new targets after the first epoch
  obtain ⟨f, hf⟩ : ∃ f, ∀ u g, s₁ ≤ u → u < T → g ∈ N → Moves r α c u g → g = f := by
    by_cases h : ∃ u g, s₁ ≤ u ∧ u < T ∧ g ∈ N ∧ Moves r α c u g
    · obtain ⟨u, f, h1, h2, h3, h4⟩ := h
      refine ⟨f, fun v g k1 k2 k3 k4 => ?_⟩
      rcases Nat.le_total u v with h5 | h5
      · exact (same_all D hB E₁ (by omega) hK (v - u) u h1 (by omega) f h3 g k3 h4
          (by rwa [show u + (v - u) = v by omega])).symm
      · exact same_all D hB E₁ (by omega) hK (u - v) v k1 (by omega) g k3 f h3 k4
          (by rwa [show v + (u - v) = u by omega])
    · exact ⟨l, fun u g h1 h2 h3 h4 => absurd ⟨u, g, h1, h2, h3, h4⟩ h⟩
  -- three others, which rest after the second epoch
  obtain ⟨M, hM⟩ : ∃ M, M = N.erase f := ⟨_, rfl⟩
  have hM3 : 3 ≤ M.card := by
    have := Finset.pred_card_le_card_erase (s := N) (a := f)
    rw [hM]; omega
  have mM : ∀ {g}, g ∈ M → g ∈ N ∧ g ≠ f := fun hg => by
    rw [hM, Finset.mem_erase] at hg; exact hg.symm
  have frozen : ∀ {g}, g ∈ M → ∀ t, s₂ ≤ t → t ≤ T → plc r α c t g = plc r α c s₂ g := by
    intro g hg t h1 h2
    obtain ⟨a, d, h3, h4, h5, hl, -⟩ := E₂.2 g
    have no : ∀ u, a ≤ u → u < T → ¬ Moves r α c u g := fun u h6 h7 h8 => (mM hg).2 (hf u g (by omega) h7 (mM hg).1 h8)
    rw [(stuck D hl (by omega : a < t) fun u h6 h7 => no u h6 (by omega)).1,
      (stuck D hl (by omega : a < s₂) fun u h6 h7 => no u h6 (by omega)).1]
  obtain ⟨g₁, hg₁⟩ : M.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨g₂, hg₂, g₃, hg₃, h23⟩ := Finset.one_lt_card.1 (show 1 < (M.erase g₁).card by
    have := Finset.pred_card_le_card_erase (s := M) (a := g₁); omega)
  rw [Finset.mem_erase] at hg₂ hg₃
  obtain ⟨h12, hg₂⟩ := hg₂
  obtain ⟨h13, hg₃⟩ := hg₃
  obtain ⟨Fix, hFix⟩ : ∃ Fix : ℝ → Prop, Fix = fun Ξ => ∀ g ∈ M, ∀ g' ∈ M, g ≠ g' →
      lev w.1.col (plc r α c s₂) g = Ξ ∨ lev w.1.col (plc r α c s₂) g' = Ξ := ⟨_, rfl⟩
  have uniq : ∀ {Ξ Ξ'}, Fix Ξ → Fix Ξ' → Ξ = Ξ' := by
    intro Ξ Ξ' h h'
    rw [hFix] at h h'
    rcases h g₂ hg₂ g₁ hg₁ h12 with a1 | a1 <;> rcases h g₃ hg₃ g₁ hg₁ h13 with a2 | a2 <;>
      rcases h g₂ hg₂ g₃ hg₃ h23 with a3 | a3 <;> rcases h' g₂ hg₂ g₁ hg₁ h12 with b1 | b1 <;>
      rcases h' g₃ hg₃ g₁ hg₁ h13 with b2 | b2 <;> rcases h' g₂ hg₂ g₃ hg₃ h23 with b3 | b3 <;> linarith
  have same : ∀ {g}, g ∈ M → ∀ t, s₂ ≤ t → t ≤ T → lev w.1.col (plc r α c t) g = lev w.1.col (plc r α c s₂) g :=
    fun hg t h1 h2 => by unfold lev; rw [frozen hg t h1 h2]
  have view : ∀ t, s₂ ≤ t → t ≤ T → ∀ β p a Ξ', Leads (plc r α c t) β p →
      InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ' → Fix Ξ' := by
    intro t h1 h2 β p a Ξ' hp h
    rw [hFix]
    intro g hg g' hg' hne
    have := one_off D hp h (hK g (mM hg).1).1 (hK g' (mM hg').1).1 (hK g (mM hg).1).2 (hK g' (mM hg').1).2 hne
    rwa [same hg t h1 h2, same hg' t h1 h2] at this
  have read : ∀ t, s₂ ≤ t → t < T → ∀ g a Ξ', Inner w.1.n (plc r α c 0 g).1 → ReadAt r α c b b' l l' t g Ξ' a → Fix Ξ' := by
    intro t h1 h2 g₀ a Ξ' h0 R
    rw [hFix]
    have ex : ∀ g ∈ M, g ≠ g₀ → lev w.1.col (plc r α c s₂) g = Ξ' := fun g hg hne => by
      rw [← same hg t h1 h2.le]
      exact R.exact (hK g (mM hg).1).1 hne (ne_lead D h0).1 (ne_lead D h0).2 (hK g (mM hg).1).2
    intro g hg g' hg' hne
    by_cases h : g = g₀
    · exact .inr (ex g' hg' fun h' => hne (h.trans h'.symm))
    · exact .inl (ex g hg h)
  -- the `Ξ` of a leader in the fourth epoch
  obtain ⟨t₀, d, h1, h2, h3, hl, -⟩ := E₄.2 l
  obtain ⟨a₀, Ξ, hF⟩ := hV t₀ (by omega) (by omega) b l (D.lead t₀) hl
  have fΞ := view t₀ (by omega) (by omega) b l a₀ Ξ (D.lead t₀) hF
  have rd : ∀ {u g}, s₂ ≤ u → u < T → Inner w.1.n (plc r α c 0 g).1 → Moves r α c u g → ∃ a, ReadAt r α c b b' l l' u g Ξ a := by
    intro u g h5 h6 h7 h8
    obtain ⟨Ξ', a, R⟩ := read_any D hB (by omega) h6 h7 h8
    obtain rfl := uniq (read u h5 h6 g a Ξ' h7 R) fΞ
    exact ⟨a, R⟩
  have near₀ : ∀ g, Inner w.1.n (plc r α c 0 g).1 → |lev w.1.col (plc r α c t₀) g - Ξ| ≤ 1 / 4 := fun g hg =>
    final_near hF (D.inner t₀ hg) (ne_lead D hg).1.symm
  -- one window for place and target
  have win : ∀ {g a y z}, |y + rk (palette w.1.col) (w.1.col g) + 1 / 2 - Ξ| ≤ 1 / 4 →
      |y + rk (palette w.1.col) a + 1 / 2 - Ξ| ≤ 1 / 4 → |z + rk (palette w.1.col) a + 1 / 2 - Ξ| ≤ 1 / 4 →
      |z + rk (palette w.1.col) (w.1.col g) + 1 / 2 - Ξ| ≤ 1 / 4 := fun h h' h'' => by
    rwa [same_row h h']
  have inv : ∀ t, t₀ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c 0 g).1 →
      |lev w.1.col (plc r α c t) g - Ξ| ≤ 1 / 4 ∧ |lev w.1.col (tgt r α c t) g - Ξ| ≤ 1 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _ g hg
      refine ⟨near₀ g hg, ?_⟩
      rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s₂ ≤ t₀ by omega) with h | ⟨u, h5, h6, h7, h8⟩
      · obtain ⟨a, d', k1, k2, k3, hk, -⟩ := E₃.2 g
        obtain ⟨j1, j2⟩ := stuck D hk (by omega : a < t₀) fun u h5 h6 => h u (by omega) h6
        have : lev w.1.col (tgt r α c t₀) g = lev w.1.col (plc r α c t₀) g := by unfold lev; rw [j1, j2]
        rw [this]; exact near₀ g hg
      · obtain ⟨a, R⟩ := rd h5 (by omega) hg h7
        obtain ⟨j1, j2⟩ := SevenNoSink.after D h7 h6 h8
        exact win (near₀ g hg) (R.way hg j1) (R.way hg j2)
    | succ t ht ih =>
      intro hT' g hg
      obtain ⟨i1, i2⟩ := ih (by omega) g hg
      rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | hk
      · refine ⟨?_, by unfold lev; rw [x2]; exact i2⟩
        have x3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [x1]; rfl
        unfold lev at i1 i2 ⊢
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
        · obtain ⟨a, R⟩ := rd (by omega) (by omega) hg hm
          exact win i1 (R.way hg Set.left_mem_uIcc) (R.way hg Set.right_mem_uIcc)
        · have : tgt r α c (t + 1) g = plc r α c t g := by
            by_contra h'; exact hm ⟨hk, h'⟩
          unfold lev at i1 ⊢
          rw [this]; exact i1
  -- nobody of `N` gets a new target any more
  have wrong : ∀ {g a y}, ¬ Key r α c b b' l l' g → ∀ u, ReadAt r α c b b' l l' u g Ξ a →
      |y + rk (palette w.1.col) (w.1.col g) + 1 / 2 - Ξ| ≤ 1 / 4 → |y + rk (palette w.1.col) a + 1 / 2 - Ξ| ≤ 1 / 4 → False := by
    intro g a y hk u R h h'
    have := R.false_colour hk
    rw [same_row h h', sub_self, abs_zero] at this
    linarith
  have rest : ∀ g ∈ N, ∀ u, s₂ ≤ u → u < T → ¬ Moves r α c u g := by
    intro g hg u h5 h6 h7
    have hi := (hK g hg).1
    rcases Nat.lt_or_ge u t₀ with h8 | h8
    · rcases SevenNoSink.last_move (r := r) (α := α) (c := c) g (show s₂ ≤ t₀ by omega) with h | ⟨v, k1, k2, k3, k4⟩
      · exact h u h5 h8 h7
      · obtain ⟨a, R⟩ := rd k1 (by omega) hi k3
        exact wrong (hK g hg).2 v R (near₀ g hi) (R.way hi (SevenNoSink.after D k3 k2 k4).1)
    · obtain ⟨a, R⟩ := rd h5 h6 hi h7
      exact wrong (hK g hg).2 u R (inv u h8 h6.le g hi).1 (R.way hi Set.left_mem_uIcc)
  refine ⟨Ξ, fun t h5 h6 g hg => inv t (by omega) h6 g (D.inner 0 hg), fun t h5 h6 β p a Ξ' hp h =>
    uniq (view t h5 h6 β p a Ξ' hp h) fΞ, fun t h5 h6 g a Ξ' hg R => uniq (read t h5 h6 g a Ξ' hg R) fΞ,
    fun g hi hk t h5 h6 => ?_⟩
  have hg : g ∈ N := (hNK g).2 ⟨hi, hk⟩
  obtain ⟨a, d', k1, k2, k3, hk', -⟩ := E₃.2 g
  have st : ∀ t, s₃ ≤ t → t ≤ T → plc r α c t g = plc r α c a g ∧ tgt r α c t g = plc r α c a g := fun t h7 h8 =>
    stuck D hk' (by omega : a < t) fun u h9 h10 => rest g hg u (by omega) (by omega)
  refine ⟨by rw [(st t h5 h6).1, (st t h5 h6).2], ?_⟩
  obtain ⟨t₁, d₁, m1, m2, m3, hl', -⟩ := E₄.2 l'
  obtain ⟨a₁, Ξ₁, hF₁⟩ := hV t₁ (by omega) (by omega) b' l' (D.lead' t₁) hl'
  obtain rfl := uniq (view t₁ (by omega) (by omega) b' l' a₁ Ξ₁ (D.lead' t₁) hF₁) fΞ
  have := not_both D hF hF₁ hi hk (by rw [(st t₁ m1 (by omega)).1, (st t₀ h1 (by omega)).1])
  unfold lev at this ⊢
  rwa [(st t h5 h6).1, ← (st t₀ h1 (by omega)).1]

omit D in
/-- **No leader sees a service** from time `s` to `T`, whatever own colour it takes. -/
def NoService (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ u, s ≤ u → u < T → ∀ β p, Leads (plc r α c u) β p → r.Looks u p → ∀ a Ξ,
    ¬ InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) p a) Ξ

omit D in
/-- In a run from a start that is a frame, with an even number of robots, there are two leaders. -/
theorem duo_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    ∃ e b b' l l', SevenSeen.Team r α c e ∧ Duo r α c e b b' l l' := by
  obtain ⟨e, T⟩ := SevenSeen.team_of hδ hr hn h2 hF
  obtain ⟨b, l, hl⟩ := Settle.lead_ex hn (T.cells 0)
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hr5 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  obtain ⟨b', hb', hne⟩ : ∃ b', Base w.1.n b' ∧ b ≠ b' := by
    rcases (base_even ho).1 hl.1 with h | h
    · exact ⟨-half w.1.n, (base_even ho).2 (.inr rfl), by rw [h, hh]; intro h'; linarith⟩
    · exact ⟨half w.1.n, (base_even ho).2 (.inl rfl), by rw [h, hh]; intro h'; linarith⟩
  obtain ⟨j, hj, hj', -⟩ := fcol_of_wide hn hb' (wide_of_near (u := b') (by unfold Near; rw [sub_self, abs_zero]; norm_num))
  have hl' : Leads (plc r α c 0) b' (e.symm ⟨j, hj⟩) := by
    have h := T.cells 0 (e.symm ⟨j, hj⟩)
    rw [Equiv.apply_symm_apply] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · refine ⟨hb', ?_⟩
      rw [hj']; exact h
    · exact absurd (hj' ▸ hb') h
  exact ⟨e, b, b', l, _, T, hδ, hr, hn, h2, ho, T.stay, fun t => T.lead t hl, fun t => T.lead t hl', hne,
    SevenSeen.base_ne hn ho hl.1, SevenSeen.base_ne hn ho hb'⟩

omit D in
/-- **Item (1) for `SevenSeen.InsideEnds` in the final phase, even `n ≥ 8`.**  The hypotheses `hS` and `hI` are those of
`InsideEnds`; `hN` and `hB` say that the stretch is a final phase.  After four epochs all places **and pending targets** of
followers belong to one `Ξ`, and at least `n - 4` followers rest exactly on their rows. -/
theorem inside_one_xi (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s u T : ℕ}
    (hE : r.EpochsBetween 4 s u) (hT : u ≤ T) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hN : NoService r α c s T) (hB : NoSignal r α c s T) :
    ∃ Ξ, (∀ t, u ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 →
      |lev w.1.col (plc r α c t) g - Ξ| ≤ 1 / 4 ∧ |lev w.1.col (tgt r α c t) g - Ξ| ≤ 1 / 4) ∧
      ∃ N : Finset (Fin w.1.n), w.1.n ≤ N.card + 4 ∧ ∀ g ∈ N, ∀ t, u ≤ t → t ≤ T → Inner w.1.n (plc r α c t g).1 ∧
        tgt r α c t g = plc r α c t g ∧ lev w.1.col (plc r α c t) g = Ξ := by
  obtain ⟨e, b, b', l, l', Te, D⟩ := duo_of hδ hr (by omega) ho h2 hF
  obtain ⟨t₁, E₁, t₂, E₂, t₃, E₃, t₄, E₄, h⟩ := hE
  have h : t₄ ≤ u := h
  have e4 := E₄.1
  have hV : FinalViews r α c s T := fun v h1 h3 β p hp hk => by
    obtain ⟨g1, g2⟩ := Te.inside_view (hI v h1 h3.le)
    have hL : LeadLooks r α c v p := ⟨hk, ⟨β, hp⟩, fun h => g1 (SevenSeen.wait_iff.1 h)⟩
    obtain ⟨a, -, -, Ξ, h | h⟩ := (hS p v h1 h3 hL).resolve_left fun h => g2 ho (SevenSeen.home_iff.1 h)
    · exact absurd h (hN v h1 h3 β p hp hk a Ξ)
    · exact ⟨a, Ξ, h⟩
  obtain ⟨Ξ, h3, -, -, h5⟩ := one_xi D hn hB hV E₁ E₂ E₃ E₄ (h.trans hT)
  obtain ⟨N, hN4, hNK⟩ := many D
  exact ⟨Ξ, fun t k1 k2 => h3 t (h.trans k1) k2, N, hN4, fun g hg t k1 k2 =>
    ⟨D.inner t ((hNK g).1 hg).1, h5 g ((hNK g).1 hg).1 ((hNK g).1 hg).2 t (by omega) k2⟩⟩

end runs

end SevenSeenInside

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
