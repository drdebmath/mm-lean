module

public import MobilityMatters.Survey.Separation.Async.SevenLateLooks

@[expose] public section

/-!
# Seventh revision for `separation/async`: the common level cannot rise without end

Hub task 7226, item 1 of the list of task 7218 (`Async/SevenRise.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the last signals:
p. 188).  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here
says that the paper is right or wrong.  No survey row is booked.

`SevenRise.rise_total` bounds the rise as long as at each time some leader is neither on its base column nor at `2/5`.  Here **no
premise on the leaders is left**: they may all be on their base columns, dive, come home or complete a break, and the state may
be clean.  `κ` is the number of colours; heights are in grid units.  A run is taken from a time `T` at which the places are framed
and no follower has a target above its place (`Flat`).

| source | Lean | status |
|---|---|---|
| ours: a *Look* that raises a follower sees no complete break, so rule W raises nobody | `SevenRiseBase.no_wait` | PROVED |
| ours: from `T` on, **for ever**, no follower and no target of a follower is more than `1/2` above the highest follower of the time `T`; all `n ≥ 5` | `SevenRiseBase.rise_top` | PROVED; premises: `Framed` and `Flat` at `T` |
| item 1 of task 7218, all `n ≥ 5`: from **any** time `s ≥ T` on, for ever, the followers rise by at most `κ - 1/4` in total | `SevenRiseBase.rise_any` | PROVED; same premises |
| item 1 for the common `Ξ`: if a follower is at most `1/4` below a row of `Ξ` at a time `t ≥ s` (as for a live signal, and for each follower in a last phase), then `Ξ ≤ Ξ₀ + 2 κ + 1/2` | `SevenRiseBase.level_any` | PROVED; same premises |
| the same against the time `T`: `Ξ` is at most `κ + 5/4` above the highest follower of the time `T` | `SevenRiseBase.level_top` | PROVED; same premises |
| the premises hold at time `0` of a run from a frame | `SevenRiseBase.flat_start` | PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

`Ξ₀` is any height that is not below a place or a target of a follower at the time `s`.

All theorems about runs also ask for `0 < δ`, an admitted run (`EAdmitted`), `n ≥ 5` and two colours.  In `level_any` and `level_top`
the row at most `1/4` above a follower is a hypothesis; that a live signal or a last phase gives it is said by hand, no lemma here
derives it.

## Why

`SevenLateLooks` replaces every signal by "the follower goes down by any amount, at any time" and shows that the last signals alone
raise a follower by at most `1/2` above the start.  Two remarks give the rest.

* A complete break sends a follower only down (`no_wait`), so the invariants of that file hold for ever, not only up to the first
  complete break.
* The clauses of `InvOne`, `InvTwo` and `InvMid` about pending rises say little about the level of the start, and the other clauses
  are empty if no place and no target is above the level.  So the invariants **begin again at every time `s`**.  For leaders of one
  colour the level `Ξ₀` of the time `s` would do (`one_again`).  A clause of `InvTwo.pend` and one of `InvMid.pair` mention the level;
  they hold for the level `Ξ₀ + κ - 3/4` (`two_again`, `mid_low`), and this costs `κ - 3/4`.

## What this says, and what it does not

* There is no run in which the rise goes on without end.  The program does not fall this way.
* The bounds are for the followers and for every `Ξ` that a follower can still obey or read.  They say nothing about how deep the
  followers go, or how often a leader returns: `LowWide`, `ColumnFixed` and the length of the start are not touched.
* The constant `κ - 1/4` is not claimed to be best.
* A first frame in which a follower has an old target **above** its place is not covered by `Flat`.

## Search: evidence, not a proof

Own C++ program, integers on a lattice of `1/4`, no tolerance.  It runs the **abstract** last signals of `SevenLateLooks`, which allow
more than the program does, in a window from `4` (three colours: `5`) grid units below to `2` above: all states reachable from idle starts, then a new
start from each of them.  `n = 5` with two colours and `n = 6` with two and three colours: never more than `1/2` above the new
start.  Control: if any rank may be read, the same program climbs to the top of the window for all 50 teams.  The control on the
run of task 7160 was not made: the system has no places of leaders.  Larger `n` were not searched.

## What is left (a flat list)

1. `1/2` in place of `κ - 1/4` in `rise_any`; the search suggests it.
2. The same bounds from a frame with old targets above their places.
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

namespace SevenRiseBase

open SevenSpan (Look plc tgt)
open SevenLateLooks

/-! ## A complete break raises no follower -/

/-- **A *Look* that raises a follower sees no complete break.** -/
theorem no_wait {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {z : ℝ × ℝ} (hi : Inner n (x i).1)
    (hL : Look col x i z) (hz : (x i).2 < z.2) : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [ez] at hz
  have down : t.2 ≤ 0 → False := fun h => by linarith [mul_nonpos_of_nonneg_of_nonpos b0 h]
  rintro ⟨h, hW⟩
  obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h', hW', ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨hn, -⟩⟩
  · exact down (by rw [ht])
  · exact hu hi
  · have := ((SevenSpan.wait_iff hA).1 hW').2 i hi
    refine down ?_
    rw [ht]; simp only; linarith
  · exact hu hi
  · refine hn ⟨h - (x i).2, (SevenSpan.wait_iff hA).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]

/-! ## The abstract invariants begin again -/

section again

variable {ι : Type*} {p g d u v : ι → ℝ} {Φ : ι → Prop} {c B B' : ℝ}

/-- Leaders of one colour, no rise pending. -/
theorem one_flat (h : ∀ j, g j ≤ p j) (h0 : ∀ j, p j ≤ 0) : InvOne d Φ c p g :=
  (InvOne.mk (fun j _ _ _ _ q => absurd q (not_lt.2 (h j))) (fun i _ _ _ _ q => absurd q (not_lt.2 (h i)))
    (fun _ i _ _ => ⟨h0 i, (h i).trans (h0 i)⟩)
    (fun f _ _ _ _ q => absurd (q.elim id fun q => q.trans_le (h f)) (not_lt.2 (h0 f)))
    (fun j _ q => absurd (q.elim id fun q => q.trans_le (h j)) (not_lt.2 (h0 j)))
    (fun f _ _ _ _ _ _ _ _ q => absurd (q.elim id fun q => q.trans_le (h f)) (not_lt.2 (h0 f)))
    fun j => ⟨by linarith [h0 j], by linarith [h0 j, h j]⟩)

/-- Leaders of two colours, no rise pending. -/
theorem two_flat (h : ∀ j, g j ≤ p j) (h0 : ∀ j, p j ≤ 0) : InvTwo d u v Φ p g :=
  (InvTwo.mk (fun j => by linarith [h j]) (fun j => ⟨by linarith [h0 j], by linarith [h0 j, h j]⟩)
    (fun j q => absurd q (not_lt.2 (h j))) (fun j _ _ q => absurd q (not_lt.2 (h j)))
    (fun f q => absurd (q.elim id fun q => q.trans_le (h f)) (not_lt.2 (h0 f)))
    fun f q => absurd (q.elim id fun q => q.trans_le (h f)) (not_lt.2 (by linarith [h0 f])))

/-- One leader in the middle: all places and targets are so low that no robot shows more than `3/2`. -/
theorem mid_low {D : ι → ℕ} (hs : ∀ j, g j ≤ p j + 1 / 4) (h0 : ∀ j, p j ≤ 0 ∧ g j ≤ 0) (h : ∀ j, g j + D j ≤ 3 / 2) :
    InvMid D p g :=
  (InvMid.mk hs (fun j => ⟨by linarith [(h0 j).1], by linarith [(h0 j).2]⟩)
    (fun i _ _ _ _ q => absurd q (not_lt.2 (h i)))
    (fun f q => absurd q (not_or.2 ⟨not_lt.2 (h0 f).1, not_lt.2 (h0 f).2⟩))
    fun f q => absurd q (not_or.2 ⟨not_lt.2 (by linarith [(h0 f).1]), not_lt.2 (by linarith [(h0 f).2])⟩))

/-- One leader in the middle, no rise pending. -/
theorem mid_flat {D : ι → ℕ} (h : ∀ j, g j ≤ p j) (h0 : ∀ j, p j ≤ 0) : InvMid D p g :=
  (InvMid.mk (fun j => by linarith [h j]) (fun j => ⟨by linarith [h0 j], by linarith [h0 j, h j]⟩)
    (fun i _ _ q => absurd q (not_lt.2 (h i)))
    (fun f q => absurd (q.elim id fun q => q.trans_le (h f)) (not_lt.2 (h0 f)))
    fun f q => absurd (q.elim id fun q => q.trans_le (h f)) (not_lt.2 (by linarith [h0 f])))

/-- **Leaders of one colour: the invariant begins again** at any level that no place and no target exceeds. -/
theorem one_again (I : InvOne d Φ c (fun j => p j - B) fun j => g j - B) (h : ∀ j, p j ≤ B' ∧ g j ≤ B') :
    InvOne d Φ c (fun j => p j - B') fun j => g j - B' where
  mis j i hij hj hi q := by
    have := I.mis j i hij hj hi (by linarith)
    constructor <;> linarith [this.1, this.2]
  own i j hij hi hj q := by
    have := I.own i j hij hi hj (by linarith)
    linarith
  low _ i _ _ := ⟨sub_nonpos.2 (h i).1, sub_nonpos.2 (h i).2⟩
  cap f _ _ _ _ q := absurd q (not_or.2 ⟨not_lt.2 (sub_nonpos.2 (h f).1), not_lt.2 (sub_nonpos.2 (h f).2)⟩)
  call f _ q := absurd q (not_or.2 ⟨not_lt.2 (sub_nonpos.2 (h f).1), not_lt.2 (sub_nonpos.2 (h f).2)⟩)
  two f _ _ _ _ _ _ _ _ q := absurd q (not_or.2 ⟨not_lt.2 (sub_nonpos.2 (h f).1), not_lt.2 (sub_nonpos.2 (h f).2)⟩)
  top j := by constructor <;> linarith [(h j).1, (h j).2]

/-- **Leaders of two colours: the invariant begins again** at any level that is high enough for the ranks. -/
theorem two_again (I : InvTwo d u v Φ (fun j => p j - B) fun j => g j - B) (h : ∀ j, p j ≤ B' ∧ g j ≤ B')
    (hd : ∀ i j, g j + d j ≤ B' + d i - 1 / 4) :
    InvTwo d u v Φ (fun j => p j - B') fun j => g j - B' := by
  have C : ∀ {X Y : ℝ} {j : ι}, Cap d (fun j => p j - B) (fun j => g j - B) X j → X + B = Y + B' →
      Cap d (fun j => p j - B') (fun j => g j - B') Y j := fun {X Y j} q e => by
    unfold Cap at q ⊢
    simp only at q ⊢
    constructor <;> linarith [q.1, q.2]
  have R : ∀ {j : ι}, Reads d Φ (fun j => p j - B) (fun j => g j - B) j → Reads d Φ (fun j => p j - B') (fun j => g j - B') j :=
    fun {j} q => ⟨q.1, fun i hi => C (q.2 i hi) (by simp only; ring)⟩
  refine ⟨fun j => ?_, fun j => ?_, fun j q => ?_, fun j l hjl q1 q2 q3 q4 => ?_, fun f q => ?_, fun f q => ?_⟩
  · have := I.step j; linarith
  · constructor <;> linarith [(h j).1, (h j).2]
  · rcases I.pend j (by linarith) with a | a | a
    · exact .inl (R a)
    · exact .inr (.inl fun i hi => C (a i hi) (by ring))
    · refine .inr (.inr fun i hi => ?_)
      linarith [hd i j]
  · have := I.pair j l hjl (by linarith) (by linarith) (fun a => q3 (R a)) fun a => q4 (R a)
    exact this.imp (fun a => by linarith) fun a => by linarith
  · exact absurd q (not_or.2 ⟨not_lt.2 (sub_nonpos.2 (h f).1), not_lt.2 (sub_nonpos.2 (h f).2)⟩)
  · exact absurd q (not_or.2 ⟨not_lt.2 (by linarith [(h f).1]), not_lt.2 (by linarith [(h f).2])⟩)

end again

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- No follower has a target above its place at the time `T`. -/
def Flat (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (T : ℕ) : Prop :=
  ∀ f, Inner w.1.n (plc r α c T f).1 → (tgt r α c T f).2 ≤ (plc r α c T f).2

/-- A run from a frame: the premises hold at time `0`. -/
theorem flat_start (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    Framed α c (r.posAt 0) (aimAt r 0) ∧ Flat r α c 0 := by
  obtain ⟨h1, h2⟩ := SevenFirstTargets.start_framed hr hn hF
  exact ⟨h1, fun f _ => by unfold tgt plc; rw [h2]⟩

/-- The cells of a run stay, from any framed time. -/
theorem cells_from (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) :
    ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t ≥ T, ∀ j, FCol w.1.n (e j) (plc r α c t j).1 := by
  obtain ⟨-, e, he⟩ := id hF
  refine ⟨e, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun j => (he j).1
  | succ t ht ih =>
    have hFr := p2_frame δ hδ w r hr hn h2 α c T hF t ht
    obtain ⟨-, e', he'⟩ := id hFr
    have : e' = e := Equiv.ext fun j => Fin.ext ((he' j).1.index hn (ih j))
    subst this
    exact SevenSpan.cells_succ hr hn hFr he'

/-- **Any invariant of the abstract last signals holds from any time on, for ever**: complete breaks need not be excluded. -/
theorem induct_from (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) {e : Fin w.1.n ≃ Fin w.1.n} (hc : ∀ t ≥ T, ∀ j, FCol w.1.n (e j) (plc r α c t j).1)
    {B : ℝ} {I : (Fo e → ℝ) → (Fo e → ℝ) → Prop}
    (hm : ∀ {p g p' : Fo e → ℝ}, I p g → Moves p g p' → I p' g)
    (hl : ∀ {p g g' : Fo e → ℝ} {i : Fo e}, I p g → (∀ j, j ≠ i → g' j = g j) → g' i ≤ p i → I p g')
    (hu : ∀ {t : ℕ} {g g' : Fo e → ℝ} {i : Fo e} {z : ℝ × ℝ}, T ≤ t → I (fun j => (plc r α c t j.1).2 - B) g →
      (∀ j, j ≠ i → g' j = g j) → Look w.1.col (plc r α c t) i.1 z →
      (¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h) →
      (plc r α c t i.1).2 < z.2 → g' i = z.2 - B → I (fun j => (plc r α c t j.1).2 - B) g') {s : ℕ} (hs : T ≤ s)
    (h0 : I (fun j => (plc r α c s j.1).2 - B) fun j => (tgt r α c s j.1).2 - B) :
    ∀ t ≥ s, I (fun j => (plc r α c t j.1).2 - B) fun j => (tgt r α c t j.1).2 - B := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h0
  | succ t ht a =>
    have hFr := p2_frame δ hδ w r hr hn h2 α c T hF t (hs.trans ht)
    rcases SevenSpan.run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hK⟩
    · rw [hx, hy]; exact a
    · rw [hy]
      refine hm a fun j => ?_
      by_cases hji : j.1 = i
      · have : (plc r α c (t + 1) j.1).2 = (plc r α c t j.1).2 + β * ((tgt r α c t j.1).2 - (plc r α c t j.1).2) := by
          rw [hji, hx]; rfl
        simp only [this]
        rcases le_total (plc r α c t j.1).2 (tgt r α c t j.1).2 with h | h
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
      · simp only [hj j.1 hji]
        exact (le_total (plc r α c t j.1).2 (tgt r α c t j.1).2).imp (fun h => ⟨le_rfl, by linarith⟩)
          fun h => ⟨by linarith, le_rfl⟩
    · rw [hx]
      by_cases hb : Base w.1.n (slot e i)
      · have : (fun j : Fo e => (tgt r α c (t + 1) j.1).2 - B) = fun j => (tgt r α c t j.1).2 - B :=
          funext fun j => by rw [hy j.1 fun h => j.2 (h ▸ hb)]
        rw [this]; exact a
      · have hj : ∀ j : Fo e, j ≠ ⟨i, hb⟩ → (tgt r α c (t + 1) j.1).2 - B = (tgt r α c t j.1).2 - B :=
          fun j hj => by rw [hy j.1 fun h => hj (Subtype.ext h)]
        rcases le_or_gt (tgt r α c (t + 1) i).2 (plc r α c t i).2 with h | h
        · exact hl a hj (by simp only; linarith)
        · exact hu (hs.trans ht) a hj hK (no_wait (fo_inner hn (hc t (hs.trans ht)) ⟨i, hb⟩).1 hK h) h rfl

/-- The rank of a colour is between `1` and `κ`. -/
theorem rank_mem (e : Fin w.1.n ≃ Fin w.1.n) (j : Fo e) :
    1 ≤ rankOf e w.1.col j ∧ rankOf e w.1.col j ≤ (palette w.1.col).card := by
  unfold rankOf
  exact ⟨by exact_mod_cast rk_pos (mem_palette w.1.col j.1), by exact_mod_cast rk_le _ _⟩

/-- **Both bounds in one**: from `T` on with the level `A` of the time `T`; and from `s` on with the level `Ξ₀` of the time `s`. -/
theorem rise_both (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {A : ℝ}
    (hA : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ A) :
    (∀ t ≥ T, ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ A + 1 / 2 ∧ (tgt r α c t f).2 ≤ A + 1 / 2) ∧
    ∀ s ≥ T, ∀ Ξ₀ : ℝ, (∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) →
      ∀ t ≥ s, ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ Ξ₀ + (palette w.1.col).card - 1 / 4 ∧
        (tgt r α c t f).2 ≤ Ξ₀ + (palette w.1.col).card - 1 / 4 := by
  obtain ⟨e, hc⟩ := cells_from hδ hr hn h2 hF
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ2 : 2 ≤ κ := by
    obtain ⟨i, j, hij⟩ := h2
    have : 2 ≤ (palette w.1.col).card := Finset.one_lt_card.2 ⟨_, mem_palette _ i, _, mem_palette _ j, hij⟩
    rw [hκ]; exact_mod_cast this
  have rk1 : ∀ j : Fo e, 1 ≤ rankOf e w.1.col j ∧ rankOf e w.1.col j ≤ κ := fun j => hκ ▸ rank_mem e j
  rw [← hκ]
  -- it is enough to have an invariant with a bound, which begins at `T` and again at every `s`
  have main : ∀ J : ℝ → (Fo e → ℝ) → (Fo e → ℝ) → Prop, (∀ B p g, J B p g → ∀ j, p j ≤ 1 / 2 ∧ g j ≤ 1 / 2) →
      (∀ B, ∀ s ≥ T, J B (fun j => (plc r α c s j.1).2 - B) (fun j => (tgt r α c s j.1).2 - B) →
        ∀ t ≥ s, J B (fun j => (plc r α c t j.1).2 - B) fun j => (tgt r α c t j.1).2 - B) →
      J A (fun j => (plc r α c T j.1).2 - A) (fun j => (tgt r α c T j.1).2 - A) →
      (∀ s ≥ T, ∀ Ξ₀, J A (fun j => (plc r α c s j.1).2 - A) (fun j => (tgt r α c s j.1).2 - A) →
        (∀ j : Fo e, (plc r α c s j.1).2 ≤ Ξ₀ ∧ (tgt r α c s j.1).2 ≤ Ξ₀) →
        J (Ξ₀ + κ - 3 / 4) (fun j => (plc r α c s j.1).2 - (Ξ₀ + κ - 3 / 4)) fun j => (tgt r α c s j.1).2 - (Ξ₀ + κ - 3 / 4)) →
      (∀ t ≥ T, ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ A + 1 / 2 ∧ (tgt r α c t f).2 ≤ A + 1 / 2) ∧
      ∀ s ≥ T, ∀ Ξ₀ : ℝ, (∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) →
        ∀ t ≥ s, ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 ≤ Ξ₀ + κ - 1 / 4 ∧
          (tgt r α c t f).2 ≤ Ξ₀ + κ - 1 / 4 := by
    intro J top go j0 again
    constructor
    · intro t ht f hf
      have := top _ _ _ (go A T le_rfl j0 t ht) ⟨f, inner_fo (hc t ht) hf⟩
      simp only at this
      constructor <;> linarith [this.1, this.2]
    · intro s hs Ξ₀ h0 t ht f hf
      have a := again s hs Ξ₀ (go A T le_rfl j0 s hs) fun j => h0 j.1 (fo_inner hn (hc s hs) j).1
      have := top _ _ _ (go _ s hs a t ht) ⟨f, inner_fo (hc t (hs.trans ht)) hf⟩
      simp only at this
      constructor <;> linarith [this.1, this.2]
  have t1 : ∀ j : Fo e, (tgt r α c T j.1).2 - A ≤ (plc r α c T j.1).2 - A := fun j =>
    sub_le_sub_right (hT j.1 (fo_inner hn (hc T le_rfl) j).1) A
  have t2 : ∀ j : Fo e, (plc r α c T j.1).2 - A ≤ 0 := fun j => sub_nonpos.2 (hA j.1 (fo_inner hn (hc T le_rfl) j).1)
  by_cases ho : Odd w.1.n
  · refine main (fun _ => InvMid (rankN e w.1.col)) (fun _ _ _ I => I.top) (fun B s hs h0 => ?_) (mid_flat t1 t2)
      fun s hs Ξ₀ I h => ?_
    · refine induct_from hδ hr hn h2 hF hc (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ hs h0
      intro t g g' i z ht I hj hL hW hz hg
      have R := rise_mid ho hn (hc t ht) i hL hW hz B
      rw [← hg] at R
      exact I.rise (rank_one hn ho w.2.2.2) (rank_two ho w.2.2.2 h2) (fo_four_odd hn ho) hj (by rw [hg]; linarith) R
    · refine mid_low (fun j => ?_) (fun j => ?_) fun j => ?_
      · have := I.step j; linarith
      · constructor <;> linarith [(h j).1, (h j).2]
      · have : (rankN e w.1.col j : ℝ) ≤ κ := (rk1 j).2
        linarith [(h j).2]
  obtain ⟨lp, hp⟩ := leader_at hn (hc T le_rfl) ((base_even ho).2 (.inl rfl))
  obtain ⟨lm, hm⟩ := leader_at hn (hc T le_rfl) ((base_even ho).2 (.inr rfl))
  have ep := (leads_slot hn (hc T le_rfl) hp).symm
  have em := (leads_slot hn (hc T le_rfl) hm).symm
  by_cases hcc : w.1.col lp = w.1.col lm
  · have hall : ∀ l, Base w.1.n (slot e l) → w.1.col l = w.1.col lp := fun l hb => by
      rcases (base_even ho).1 hb with h | h
      · rw [slot_inj (e := e) (h.trans ep.symm)]
      · rw [slot_inj (e := e) (h.trans em.symm), hcc]
    refine main (fun _ => InvOne (rankOf e w.1.col) (Callee e w.1.col) (rk (palette w.1.col) (w.1.col lp) : ℕ))
      (fun _ _ _ I => I.top) (fun B s hs h0 => ?_) (one_flat t1 t2)
      fun s hs Ξ₀ I h => one_again I fun j => by constructor <;> linarith [(h j).1, (h j).2]
    refine induct_from hδ hr hn h2 hF hc (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ hs h0
    intro t g g' i z ht I hj hL hW hz hg
    have R := rise_one ho hn (hc t ht) i hL hW hz hall B
    rw [← hg] at R
    exact I.rise (fun j => nat_gap _ _) (callee_three hn ho) (fo_four hn ho) hj (by rw [hg]; linarith) R
  · have gap : ∀ σ : ℝ, ∀ j k : Fo e, rankOf e w.1.col j = halfRank e w.1.col lp lm σ k ∨
        halfRank e w.1.col lp lm σ k + 1 ≤ rankOf e w.1.col j ∨ rankOf e w.1.col j ≤ halfRank e w.1.col lp lm σ k - 1 :=
      fun σ j k => by unfold halfRank; split_ifs <;> exact nat_gap _ _
    have uv : ∀ k : Fo e, halfRank e w.1.col lp lm 1 k + 1 ≤ halfRank e w.1.col lp lm (-1) k ∨
        halfRank e w.1.col lp lm (-1) k + 1 ≤ halfRank e w.1.col lp lm 1 k := fun k => by
      have hne : (rk (palette w.1.col) (w.1.col lp) : ℕ) ≠ rk (palette w.1.col) (w.1.col lm) := fun h =>
        hcc (rk_inj (mem_palette _ _) (mem_palette _ _) h)
      have s := (slot_mem hn ho k).2.2
      have hne' : (rk (palette w.1.col) (w.1.col lp) : ℝ) ≠ rk (palette w.1.col) (w.1.col lm) := by exact_mod_cast hne
      have q := (nat_gap (rk (palette w.1.col) (w.1.col lp)) (rk (palette w.1.col) (w.1.col lm))).resolve_left hne'
      unfold halfRank
      rcases lt_or_gt_of_ne s with s | s
      · rw [ite_eq_right (by rw [one_mul]; linarith), ite_eq_left (by linarith)]
        exact q.imp id fun q => by linarith
      · rw [ite_eq_left (by rw [one_mul]; exact s), ite_eq_right (by linarith)]
        exact (q.imp id fun q => by linarith).symm
    refine main (fun _ => InvTwo (rankOf e w.1.col) (halfRank e w.1.col lp lm 1) (halfRank e w.1.col lp lm (-1))
      (Callee e w.1.col)) (fun _ _ _ I => I.top) (fun B s hs h0 => ?_) (two_flat t1 t2)
      fun s hs Ξ₀ I h => two_again I (fun j => by constructor <;> linarith [(h j).1, (h j).2])
        fun i j => by linarith [(h j).2, (rk1 j).2, (rk1 i).1]
    refine induct_from hδ hr hn h2 hF hc (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ hs h0
    intro t g g' i z ht I hj hL hW hz hg
    have R := rise_two ho hn (hc t ht) i hL hW hz ep em hcc B
    rw [← hg] at R
    exact I.rise (gap 1) (gap (-1)) uv (callee_three hn ho) (fo_four hn ho) hj (by rw [hg]; linarith) R

/-- **From `T` on, for ever**, no follower and no target of a follower is more than `1/2` above the highest follower of the
time `T`.  Nothing is assumed about the leaders, complete breaks or clean states. -/
theorem rise_top (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {A : ℝ}
    (hA : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ A) {t : ℕ} (ht : T ≤ t) {f : Fin w.1.n}
    (hf : Inner w.1.n (plc r α c t f).1) : (plc r α c t f).2 ≤ A + 1 / 2 ∧ (tgt r α c t f).2 ≤ A + 1 / 2 :=
  (rise_both hδ hr hn h2 hF hT hA).1 t ht f hf

/-- **The total rise from any time `s` on is at most `κ - 1/4`**, for ever: whatever the leaders do, also if all of them are on
their base columns. -/
theorem rise_any (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {s : ℕ} (hs : T ≤ s) {Ξ₀ : ℝ}
    (h0 : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) :
    (plc r α c t f).2 ≤ Ξ₀ + (palette w.1.col).card - 1 / 4 ∧ (tgt r α c t f).2 ≤ Ξ₀ + (palette w.1.col).card - 1 / 4 := by
  obtain ⟨A, hA⟩ := (Set.finite_range fun i => (plc r α c T i).2).bddAbove
  exact (rise_both hδ hr hn h2 hF hT fun f _ => hA ⟨f, rfl⟩).2 s hs Ξ₀ h0 t ht f hf

/-- **The common `Ξ` cannot rise without end**: every `Ξ` that has a row at most `1/4` above a follower at a time `t ≥ s` is at most
`2 κ + 1/2` above `Ξ₀`. -/
theorem level_any (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {s : ℕ} (hs : T ≤ s) {Ξ₀ : ℝ}
    (h0 : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) {Ξ : ℝ} {k : ℕ} (hk : k ≤ (palette w.1.col).card)
    (hrow : row Ξ k ≤ (plc r α c t f).2 + 1 / 4) : Ξ ≤ Ξ₀ + 2 * (palette w.1.col).card + 1 / 2 := by
  have a := (rise_any hδ hr hn h2 hF hT hs h0 ht hf).1
  have : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast hk
  unfold row at hrow
  linarith

/-- The same against the time `T`: at most `κ + 5/4` above the highest follower of that time. -/
theorem level_top (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {A : ℝ}
    (hA : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ A) {t : ℕ} (ht : T ≤ t) {f : Fin w.1.n}
    (hf : Inner w.1.n (plc r α c t f).1) {Ξ : ℝ} {k : ℕ} (hk : k ≤ (palette w.1.col).card)
    (hrow : row Ξ k ≤ (plc r α c t f).2 + 1 / 4) : Ξ ≤ A + (palette w.1.col).card + 5 / 4 := by
  have a := (rise_top hδ hr hn h2 hF hT hA ht hf).1
  have : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast hk
  unfold row at hrow
  linarith

end runs

end SevenRiseBase

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
