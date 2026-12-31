module

public import MobilityMatters.Survey.Separation.Async.SevenStartEnds

@[expose] public section

/-!
# Seventh revision for `separation/async`: slow returns in place of `FewReturns`, and the repaired assembly

Hub task 7178.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`FewReturns` is false (`not_fewReturns`, `Async/SevenFewReturns.lean`, task 7173), so `StartEnds` (`Async/SevenStartEnds.lean`)
is vacuous.  Here its conclusion, `StartOver`, is proved from `StretchEnds` and a count of **slow** returns only: returns with
a whole stretch of the run between the bad and the good *Look*.  `FewReturns`, `PhiDrops`, `StartLength` and `StartEnds` are
not used.

| source | Lean | status |
|---|---|---|
| ours: a slow return, with `E` epochs between its two *Looks* | `SevenSlowReturns.Slow` | DEFINED |
| ours: ... and `E` epochs between two returns | `SevenSlowReturns.Spaced` | DEFINED |
| ours, S3 repaired, on pp. 187-189: at most `D n` slow returns, for stretches of `E (⌈height / δ⌉ + ⌈width / δ⌉)` epochs | `SevenSlowReturns.SlowReturns` | STATED ONLY, searched |
| ours: the same for one epoch, which is more to prove | `SevenSlowReturns.SlowReturnsOne` | STATED ONLY, searched |
| ours: the weakest count, for spaced returns | `SevenSlowReturns.SpacedReturns` | STATED ONLY |
| ours: one epoch gives stretches, and slow returns give spaced ones | `SevenSlowReturns.slowReturns_of_one`, `SevenSlowReturns.spacedReturns_of_slow` | PROVED |
| ours, S4 repaired: the start is over within `C` times `epochs` epochs | `SevenSlowReturns.StartOver` | STATED ONLY |
| ours: ... from the length of one stretch and the count | `SevenSlowReturns.startOver_of_spaced`, `SevenSlowReturns.startOver_of_stretch` | PROVED (CONDITIONAL: `Span`, `StretchEnds` that may use `Span`, and `SpacedReturns` or `SlowReturns`) |
| ours: ... from the three cases of a stretch | `SevenSlowReturns.startOver_of` | PROVED (CONDITIONAL: `Span`, `SlowReturns`, and `QuietEnds`, `SeenEnds`, `MixedEnds`, which may use `Span`) |
| ours: a clean state in time, any start, `n ≥ 5`, two colours | `SevenSlowReturns.cleanInTime_of_startOver`, `SevenSlowReturns.cleanInTime_of_slow` | PROVED (CONDITIONAL: `Span`, `RowOver`, `OverClean`, and `StartOver` or `StretchEnds` with `SlowReturns`); `Span` and `RowOver` are false |
| Theorem 2, p. 189, as an existence statement | `SevenSlowReturns.theorem2_of_startOver`, `SevenSlowReturns.theorem2_of_slow` | PROVED (CONDITIONAL: the same, two of them false) |

`Span`, `RowOver`, `OverClean` (`Async/RevisedSeven.lean`) and `StretchEnds`, `QuietEnds`, `SeenEnds`, `MixedEnds`
(`Async/SevenStartEnds.lean`) occur here only as explicit hypotheses.  `Span` and `RowOver` are false
(`SevenLowLooks.not_span`,
`SevenRowInside.not_rowOver`), `OverClean` is proved (`SevenEvenClimb.overClean`), the others are open.  So nothing here that
assumes `Span` or `RowOver` gives a result as it stands.

## The count

Let `C` be the constant of `StretchEnds` and `D`, `E` those of the count.  Cut the run into `8 (D n + 1)` stretches of
`(C + E) (⌈height / δ⌉ + ⌈width / δ⌉)` epochs.  If the start is not over, then in every stretch one of the at most two leaders
has a bad and a good view, so one leader has both in `4 (D n + 1)` stretches.  Of four such stretches take the bad *Look* in
the first and the good one in the third.  The second lies between the two *Looks*, the fourth between this return and the
next.  That makes `D n + 1` returns, one too many.  The constant of `StartOver` is `(8 D + 2) (C + E)`.

So the assembly bears any count that is linear in `n`, of returns with as long a pause as one likes, as long as the pause is
a constant times `⌈height / δ⌉ + ⌈width / δ⌉` epochs.

## Attack on the count: evidence, not a proof

Own C++ programs with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 23 CPU-minutes.

* **The runs of `many_returns` (task 7173) have no slow return**, by hand: all returns lie inside one epoch, since the other
  leader does not end its move.  Control: the program finds this loop, and only the *Look* of that leader is missing in it.
* **For one epoch the slow returns grow with `n`.**  The run of task 7162 on the rays can be slowed down: all followers are on
  their rows, leader `A` is between two rays and looks (bad); `B` goes to its next ray, looks (bad, since `A` is off its
  rays) and goes on; the followers look and stay; `A` looks again and stops on its next ray, where its view is sound while the
  move of `B` is pending.  Replayed with every view and stop checked: `n/2 - 2` slow returns of `A` for `n = 6, 8, 10, 12, 16,
  24`.  So no bound that is independent of `n` holds for one epoch in this replay (no Lean proof).  A linear bound is not hurt.
* **For whole stretches this run gives no growth**, by hand: between two rays `B` has less than `1/3` of a grid unit to go,
  at least `δ` in every epoch, and `width / δ` is larger than that.
* **No loop.**  State graphs from starts with leaders low in their base columns, near rows and rays, one follower off its row,
  stops at special points: `n = 5` (2 colours, 1022 starts, 4 cut off), `n = 6` (2 and 3 colours, 104 starts, 62 cut off).
  No fair strong component was found.  Most graphs for `n = 6` were cut off, so this says little there.
* **The start of `SevenPhi.bad_run` (task 7160), its neighbours, and planted old targets** of leaders and followers: no fair
  component either (`n = 6`: 18 starts, 17 cut off; `n = 5`: 18, 4), at most `1` slow return.  Control: the rise of `phi` by
  `2` of task 7160 is found.
* **Search scored by slow returns** (one epoch), `n = 5, 6, 7, 8, 10`: at most `1`, also for odd `n = 5`.  It misses the
  replayed runs with `2` and more, so it is weak.

## What is left (a flat list)

1. `SlowReturns`.  By hand, end bases: a leader that is outside comes back only by a homecoming
   (`SevenReturns.outer_return`); on the rays every return needs a steeper ray (`SevenReturns.ray_returns`).  Open: returns
   in the base column with a whole stretch between, the number of homecomings, and odd `n`.
2. `StretchEnds` from its three cases; `Span`, `RowOver`, `OverClean`.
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

namespace SevenSlowReturns

open SevenStartEnds (size Seen Unseen StretchEnds QuietEnds SeenEnds MixedEnds stretchEnds_of two_leaders cuts Both)

section runs

variable {δ : ℝ} {w : SepWorld}

/-! ## The statements -/

/-- `k` returns of the leader `l` with at least `E` epochs between the bad and the good *Look* of each. -/
def Slow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (E k : ℕ) (a b : ℕ → ℕ) : Prop :=
  Returns r α c l k a b ∧ ∀ i < k, r.EpochsBetween E (a i) (b i)

/-- `k` slow returns with at least `E` epochs also between a return and the next one. -/
def Spaced (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (E k : ℕ) (a b : ℕ → ℕ) : Prop :=
  Slow r α c l E k a b ∧ ∀ i, i + 1 < k → r.EpochsBetween E (b i) (a (i + 1))

/-- **Task S3, repaired: few slow returns**, STATED ONLY: for some constants `D` and `E` a leader has at most `D n` returns
with a stretch of `E (⌈height / δ⌉ + ⌈width / δ⌉)` epochs between their two *Looks*, before the start is over. -/
def SlowReturns : Prop := ∃ D E : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ l k a b, Slow r α c l (E * size δ w.1) k a b → k ≤ D * w.1.n

/-- The same count for returns with one epoch between their two *Looks*, STATED ONLY.  There are more such returns, so this
says more than `SlowReturns`. -/
def SlowReturnsOne : Prop := ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ l k a b, Slow r α c l 1 k a b → k ≤ D * w.1.n

/-- The weakest count that the assembly bears, STATED ONLY: only returns with a stretch between any two *Looks* count. -/
def SpacedReturns : Prop := ∃ D E : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ l k a b, Spaced r α c l (E * size δ w.1) k a b → k ≤ D * w.1.n

/-- **Task S4, repaired: the length of the start**, STATED ONLY: the start is over within `C` times `epochs` epochs.  This is
the conclusion of `StartEnds`, word by word, with no hypothesis. -/
def StartOver : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-! ## The three counts compared -/

theorem epochs_size (δ : ℝ) (w : SepWorld) : epochs δ w.1 = w.1.n * size δ w.1 := by unfold epochs size; ring

/-- A stretch has at least one epoch. -/
theorem size_pos (hδ : 0 < δ) (w : SepWorld) : 1 ≤ size δ w.1 := by
  by_contra h
  have h0 : size δ w.1 = 0 := by omega
  have h1 := n_le_epochs hδ w
  rw [epochs_size, h0, Nat.mul_zero] at h1
  have := w.2.1
  omega

/-- A count for one epoch is a count for stretches. -/
theorem slowReturns_of_one (h : SlowReturnsOne) : SlowReturns := by
  obtain ⟨D, h⟩ := h
  refine ⟨D, 1, fun δ hδ w hn h2 r hr α c hF l k a b hR => h δ hδ w hn h2 r hr α c hF l k a b ⟨hR.1, fun i hi => ?_⟩⟩
  exact epochs_fewer (hR.2 i hi) (by rw [one_mul]; exact size_pos hδ w)

/-- A count of slow returns is a count of spaced ones. -/
theorem spacedReturns_of_slow (h : SlowReturns) : SpacedReturns := by
  obtain ⟨D, E, h⟩ := h
  exact ⟨D, E, fun δ hδ w hn h2 r hr α c hF l k a b hR => h δ hδ w hn h2 r hr α c hF l k a b hR.1⟩

/-! ## The count -/

variable {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **Four stretches with both kinds of views give a spaced return**: `4 k` such stretches of `E` epochs before the end of the
start give `k` of them. -/
theorem spaced_of_both {α c : ℝ} {l : Fin w.1.n} {g : ℕ → ℕ} {E M k : ℕ} (hg : ∀ i j, i ≤ j → j ≤ M → g i ≤ g j)
    (hE : ∀ j < M, r.EpochsBetween E (g j) (g (j + 1)))
    (hO : ∀ u ≤ g M, ¬ Over r α c u) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < M ∧ Both r α c (g j) (g (j + 1)) l)
    (hk : 4 * k ≤ J.card) : ∃ a b, Spaced r α c l E k a b := by
  have hq := fun i => hJ _ (J.orderEmbOfCardLe_mem hk i)
  have hm : ∀ i j : Fin (4 * k), i < j → J.orderEmbOfCardLe hk i < J.orderEmbOfCardLe hk j := fun i j h =>
    (J.orderEmbOfCardLe hk).strictMono h
  generalize (J.orderEmbOfCardLe hk : Fin (4 * k) → ℕ) = q at hq hm
  choose A a1 a2 a3 a4 using fun i => (hq i).2.1
  choose B b1 b2 b3 b4 using fun i => (hq i).2.2
  -- the stretch `y` lies between a time of the stretch `x` and one of the stretch `z`
  have gap : ∀ x y z : Fin (4 * k), x < y → y < z → ∀ s t, s < g (q x + 1) → g (q z) ≤ t → r.EpochsBetween E s t :=
    fun x y z hxy hyz s t hs ht => epochs_later (epochs_earlier (hs.le.trans (hg _ _ (hm x y hxy) (hq y).1.le))
      (hE _ (hq y).1)) ((hg _ _ (hm y z hyz) (hq z).1.le).trans ht)
  have before : ∀ x z : Fin (4 * k), x < z → ∀ s t, s < g (q x + 1) → g (q z) ≤ t → s < t :=
    fun x z hxz s t hs ht => (hs.trans_le (hg _ _ (hm x z hxz) (hq z).1.le)).trans_le ht
  refine ⟨fun i => if h : 4 * i < 4 * k then A ⟨4 * i, h⟩ else 0,
    fun i => if h : 4 * i + 2 < 4 * k then B ⟨4 * i + 2, h⟩ else 0, ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩,
    fun i hi => ?_⟩
  · have e1 : 4 * i < 4 * k := by omega
    have e2 : 4 * i + 2 < 4 * k := by omega
    simp only [dite_eq_left e1, dite_eq_left e2]
    refine ⟨before ⟨4 * i, e1⟩ ⟨4 * i + 2, e2⟩ (by show 4 * i < 4 * i + 2; omega) _ _ (a2 _) (b1 _), ⟨a3 _, a4 _⟩, b3 _,
      b4 _, fun s hs => hO s ?_⟩
    exact hs.trans ((b2 _).le.trans (hg _ _ (hq _).1 le_rfl))
  · have e1 : 4 * (i + 1) < 4 * k := by omega
    have e2 : 4 * i + 2 < 4 * k := by omega
    simp only [dite_eq_left e1, dite_eq_left e2]
    exact (before ⟨4 * i + 2, e2⟩ ⟨4 * (i + 1), e1⟩ (by show 4 * i + 2 < 4 * (i + 1); omega) _ _ (b2 _) (a1 _)).le
  · have e1 : 4 * i < 4 * k := by omega
    have e2 : 4 * i + 2 < 4 * k := by omega
    simp only [dite_eq_left e1, dite_eq_left e2]
    exact gap ⟨4 * i, e1⟩ ⟨4 * i + 1, by omega⟩ ⟨4 * i + 2, e2⟩ (by show 4 * i < 4 * i + 1; omega)
      (by show 4 * i + 1 < 4 * i + 2; omega) _ _ (a2 _) (b1 _)
  · have e1 : 4 * (i + 1) < 4 * k := by omega
    have e2 : 4 * i + 2 < 4 * k := by omega
    simp only [dite_eq_left e1, dite_eq_left e2]
    exact gap ⟨4 * i + 2, e2⟩ ⟨4 * i + 3, by omega⟩ ⟨4 * (i + 1), e1⟩ (by show 4 * i + 2 < 4 * i + 3; omega)
      (by show 4 * i + 3 < 4 * (i + 1); omega) _ _ (b2 _) (a1 _)

/-- **The start is over in time, from the length of one stretch and the weakest count**, with the constant
`(8 D + 2) (C + E)`. -/
theorem startOver_of_spaced (h : Span → StretchEnds) (hs : Span) (hf : SpacedReturns) : StartOver := by
  obtain ⟨C, hC⟩ := h hs
  obtain ⟨D, E, hf⟩ := hf
  refine ⟨(8 * D + 2) * (C + E), fun δ hδ w hn h2 r hr α c hF T hE => ?_⟩
  by_contra hcon
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u hu ho => hcon ⟨u, hu, ho⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = 8 * (D * w.1.n + 1) := ⟨_, rfl⟩
  have hM : M * ((C + E) * size δ w.1) ≤ (8 * D + 2) * (C + E) * epochs δ w.1 := by
    have e1 : (8 * D + 2) * (C + E) * epochs δ w.1 = (8 * (D * w.1.n) + 2 * w.1.n) * ((C + E) * size δ w.1) := by
      rw [epochs_size]; ring
    rw [e1]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g, -, g1, g2⟩ := cuts _ (epochs_fewer hE hM)
  have hg : ∀ i j, i ≤ j → j ≤ M → g i ≤ g j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (epochs_le (g1 j (by omega)))
  have both : ∀ j < M, ∃ l, Both r α c (g j) (g (j + 1)) l := by
    intro j hj
    by_contra hno
    obtain ⟨u, hu, ho⟩ := hC δ hδ w hn h2 r hr α c hF _ _
      (epochs_fewer (g1 j hj) (Nat.mul_le_mul_right _ (Nat.le_add_right C E))) fun l => by
        by_contra hl
        obtain ⟨k1, k2⟩ := not_or.1 hl
        refine hno ⟨l, ?_, ?_⟩
        · by_contra hx
          exact k1 fun t a b d => by_contra fun e => hx ⟨t, a, b, d, e⟩
        · by_contra hx
          exact k2 fun t a b d e => hx ⟨t, a, b, d, e⟩
    exact hO u (hu.trans ((hg _ _ hj le_rfl).trans g2)) ho
  obtain ⟨l₁, l₂, -, hl⟩ := two_leaders hδ hr hn h2 hF
  have two : ∀ j < M, Both r α c (g j) (g (j + 1)) l₁ ∨ Both r α c (g j) (g (j + 1)) l₂ := by
    intro j hj
    obtain ⟨l, hb⟩ := both j hj
    obtain ⟨⟨t, -, -, ⟨-, ⟨b, k⟩, -⟩, -⟩, -⟩ := id hb
    rcases hl t b l k with e | e
    · exact .inl (e ▸ hb)
    · exact .inr (e ▸ hb)
  -- no leader has both kinds of views in `4 (D n + 1)` stretches
  have few : ∀ l, ((Finset.range M).filter fun j => Both r α c (g j) (g (j + 1)) l).card < 4 * (D * w.1.n + 1) := by
    intro l
    by_contra hge
    obtain ⟨a, b, hR⟩ := spaced_of_both (E := E * size δ w.1) (k := D * w.1.n + 1) hg
      (fun j hj => epochs_fewer (g1 j hj) (Nat.mul_le_mul_right _ (Nat.le_add_left E C))) (fun u hu => hO u (hu.trans g2))
      (fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩) (not_lt.1 hge)
    have := hf δ hδ w hn h2 r hr α c hF l _ a b hR
    omega
  have hc := Finset.card_le_card (s := Finset.range M)
    (t := ((Finset.range M).filter fun j => Both r α c (g j) (g (j + 1)) l₁) ∪
      (Finset.range M).filter fun j => Both r α c (g j) (g (j + 1)) l₂) fun j hj => by
    rcases two j (Finset.mem_range.1 hj) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, h⟩)
  have := hc.trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at this
  have a1 := few l₁
  have a2 := few l₂
  omega

/-- **The start is over in time**, from `Span`, the length of one stretch and few slow returns. -/
theorem startOver_of_stretch (h : Span → StretchEnds) (hs : Span) (hf : SlowReturns) : StartOver :=
  startOver_of_spaced h hs (spacedReturns_of_slow hf)

/-- The same from the three cases of a stretch, each of which may use `Span`. -/
theorem startOver_of (h1 : Span → QuietEnds) (h2 : Span → SeenEnds) (h3 : Span → MixedEnds) (hs : Span)
    (hf : SlowReturns) : StartOver :=
  startOver_of_stretch (fun hs => stretchEnds_of (h1 hs) (h2 hs) (h3 hs)) hs hf

/-! ## The assembly -/

/-- **`CleanInTime` from `Span`, `StartOver`, `RowOver` and `OverClean`.**  The proof is that of `cleanInTime_of_startEnds`: the
start is a frame (`StartOver`), or the first frame is a level row (`RowOver`); then `OverClean`. -/
theorem cleanInTime_of_startOver (hs : Span) (hl : StartOver) (ho : RowOver) (hc : OverClean) : CleanInTime := by
  obtain ⟨C₁, h5⟩ := p5_frame
  obtain ⟨C₂, hl⟩ := hl
  obtain ⟨C₃, ho⟩ := ho
  obtain ⟨C₄, hc⟩ := hc
  refine ⟨(1 + C₁) + ((C₂ + C₃) + 27 * C₄), fun δ hδ w hn h2 r hr T hE => ?_⟩
  rw [add_mul, add_mul, add_mul] at hE
  obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
  have hκ := two_colours_le w
  have hH := height_nonneg w
  -- a frame, and the first one
  obtain ⟨T₀, d₁, d₂⟩ := epochs_add _ e₁
  have hd : ∀ t ≥ T₀, Function.Injective (fun i => r.posAt t i 0) := by
    obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2
      (epochs_fewer d₁ (by rw [one_mul]; exact n_le_epochs hδ w))
    exact fun t ht => distinct_after p2_order hδ hr hinj (by omega)
  obtain ⟨α', c', hF'⟩ := h5 δ hδ w hn h2 r hr T₀ hd T₁ d₂
  obtain ⟨t₀, ht₀, ⟨α, c, hF₀⟩, hmin⟩ := first_frame (r := r) ⟨α', c', hF' T₁ le_rfl⟩
  have hfr := p2_frame δ hδ w r hr hn h2 α c t₀ (p2_enter δ hδ w r hr hn h2 α c t₀ hF₀)
  have hα := spacing δ hδ w r hr hn h2 α c t₀ hmin hF₀
  have hα0 : 0 < α := hF₀.1
  have hb := spacing_budget (κ := (palette w.1.col).card) hα0 hn hκ hα
  have l₂ := epochs_le e₂
  have l₃ := epochs_le e₃
  have hκ0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hκα := mul_nonneg hκ0 hα0.le
  rcases Nat.eq_zero_or_pos t₀ with h0 | h0
  · -- the start is a frame
    subst h0
    have hst : IsFrame w.1.n α c (Finset.univ.image w.1.start) := by rw [← start_at hr]; exact hF₀
    obtain ⟨u, hu, hO⟩ := hl δ hδ w hn h2 r hr α c hst T₂
      (epochs_earlier (Nat.zero_le _) (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    by_cases hcl : ∃ v ≤ u, Clean α c (r.posAt v) (aimAt r v) w.1.col
    · obtain ⟨v, hv, h⟩ := hcl
      exact ⟨v, by omega, α, c, h, hα⟩
    have hB := height_bounds w
    have ha : ∀ v ≤ u, ∀ i, (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r v i 1 ∧
        aimAt r v i 1 ≤ (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α := fun v hv =>
      hs δ hδ w hn h2 r hr α c hst _ _ hB v fun s hs h => hcl ⟨s, by omega, h⟩
    have hpos := band hδ hr (A := (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α)
      (B := (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α)
      (fun i => ⟨by nlinarith [(hB i).1], by nlinarith [(hB i).2]⟩) u fun s hs => ha s hs.le
    obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (hfr u (Nat.zero_le _)) hO (ha u le_rfl) hpos (by
      have e : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
      nlinarith) (epochs_earlier hu e₃)
    exact ⟨v, hv, α, c, h, hα⟩
  · -- the first frame is a level row
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hrow := enterRow δ hδ w r hr hn h2 α c d (fun u hu => hmin u (by omega)) hF₀
    obtain ⟨u, hu1, hu2, hO, hnear⟩ := ho δ hδ w hn h2 r hr α c (d + 1) (hfr _ le_rfl) hrow hα T₂
      (epochs_earlier ht₀ (epochs_fewer e₂ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    obtain ⟨L, R, k, hk⟩ := hrow
    have hlev : ∀ i, r.posAt (d + 1) i 1 = r.posAt (d + 1) ⟨0, w.2.1⟩ 1 := fun i => hk.row _ _
    set Y := r.posAt (d + 1) ⟨0, w.2.1⟩ 1 with hY
    obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr (hfr u hu1) hO
      (A := Y - (3 * (palette w.1.col).card + 3) * α) (B := Y + (3 * (palette w.1.col).card + 3) * α)
      (fun i => by
        have := abs_le.1 (hnear i).2
        rw [hlev i] at this
        constructor <;> linarith [this.1, this.2])
      (fun i => by
        have := abs_le.1 (hnear i).1
        rw [hlev i] at this
        constructor <;> linarith [this.1, this.2])
      (by nlinarith) (epochs_earlier hu2 e₃)
    exact ⟨v, hv, α, c, h, hα⟩

/-- **A clean state in time**, from the five open statements `Span`, `StretchEnds`, `SlowReturns`, `RowOver`, `OverClean`. -/
theorem cleanInTime_of_slow (hs : Span) (h : Span → StretchEnds) (hf : SlowReturns) (ho : RowOver) (hc : OverClean) :
    CleanInTime :=
  cleanInTime_of_startOver hs (startOver_of_stretch h hs hf) ho hc

/-- **Theorem 2 (p. 189) as an existence statement**, from the length of the start. -/
theorem theorem2_of_startOver (hs : Span) (hl : StartOver) (ho : RowOver) (hc : OverClean) : Theorem2 :=
  theorem2_of_P7 (main_of (cleanInTime_of_startOver hs hl ho hc) cleanServes)

/-- **Theorem 2 (p. 189) as an existence statement**, from the five open statements about the start. -/
theorem theorem2_of_slow (hs : Span) (h : Span → StretchEnds) (hf : SlowReturns) (ho : RowOver) (hc : OverClean) :
    Theorem2 :=
  theorem2_of_startOver hs (startOver_of_stretch h hs hf) ho hc

end runs

end SevenSlowReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
