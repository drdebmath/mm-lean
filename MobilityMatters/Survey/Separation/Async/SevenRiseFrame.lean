module

public import MobilityMatters.Survey.Separation.Async.SevenRiseBase

@[expose] public section

/-!
# Seventh revision for `separation/async`: the rise bound with old targets above, and for every `Ξ` that is read

Hub task 7234, after task 7226 (`Async/SevenRiseBase.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals and the last signals: p. 188).
**The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

`κ` is the number of colours; heights are in grid units.  `U` is any height that is not below a place **or a target** of a follower
at the framed time `T`.

| source | Lean | status |
|---|---|---|
| ours, item (1): a live signal, a pattern of the final phase, a service and a last phase under `Ξ` show a follower at most `1/4` below a row of `Ξ` | `SevenRiseFrame.names_row` | PROVED |
| ours: the followers of the tidied view, of a sound view of a leader and of an open gate are true followers | `SevenRiseFrame.of_tidy`, `of_self`, `of_lead`, `of_gate` | PROVED; `n ≥ 5` for `of_tidy` |
| item (1): every `Ξ` that a view names is at most `Ξ₀ + 2 κ + 1/2`, and at most `κ + 5/4` above the highest follower of the time `T` | `SevenRiseFrame.read_any`, `SevenRiseFrame.read_top` | PROVED; `Framed` and `Flat` at `T`, `Of` for the view |
| ours: a rising *Look* ends at most `κ - 3/4` above every **other** follower | `SevenRiseFrame.rise_over` | PROVED |
| item (2), all `n ≥ 5`: as long as one follower still has its target of the time `T`, no follower and no target is above `U + κ - 3/4` | `SevenRiseFrame.old_rest` | PROVED; `Framed` at `T`, no `Flat` |
| item (2), **odd `n`**: from `T` on, for ever, no follower and no target is above `U + 2 κ - 7/4` | `SevenRiseFrame.rise_old_odd` | PROVED; `Framed` at `T`, no `Flat` |
| both for every `Ξ` that a view names: `U + 2 κ`, and for odd `n` for ever `U + 3 κ - 1` | `SevenRiseFrame.read_old`, `SevenRiseFrame.read_old_odd` | PROVED; the same, and `Of` for the view |
| item (2), **even `n`**, after every follower has a new target | | **OPEN**, not stated in Lean |
| item (3): `1/2` in place of `κ - 1/4` in `rise_any` | | **OPEN**, not tried |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

All theorems about runs also ask for `0 < δ`, an admitted run (`EAdmitted`), `n ≥ 5` and two colours.  `Names` lists what counts as
reading a `Ξ`; the view `S` shows heights from `v`, so `Ξ + v` is the level in the frame.  `Of` says that whoever looks like a follower
in `S` is one; the four lemmas above give it for the views of the program (no theorem here puts them together with a *Look* of a run).  A signal that a follower obeys itself is
`obeyed_level`.

## Why

1. A *Look* that raises the robot `i` reads a `Ξ` under which every other follower is on its row, or within `1/4` of the row that
   `i` takes for its own.  So the new target is not much above **any** other follower.
2. A follower that still has its target of the time `T` is not above `U`.  So it holds down all others.
3. For odd `n` a rise is at most `1/4`.  Once every follower has a new target, the clauses of `InvMid` about pending rises are empty at the
   level `U + 2 κ - 9/4`, and the invariant begins there (`SevenRiseBase.mid_low`).
4. For even `n` this last step fails: `InvTwo.pair`, `InvOne.mis` and `InvOne.own` compare two pending rises at any level.

## Which starts reach such a frame (read off the rules, by hand, not proved)

At time `0` of a run from a frame every robot is at its target (`SevenRiseBase.flat_start`).
From a start that is no frame, rule `Rise` of `Step` sends a robot straight up to the height of the highest robot.  If the places and
targets become framed while such a rise is pending, it is an old target above.  Whether a run really does this was **not** decided
here, neither by a proof nor by a search.
**Decided later (task 7239, `Async/SevenRiseEven.lean`, `flat_before`): no admitted run does this.**

## Search: evidence, not a proof

Own C++ program, integers in units of `1/4`, no tolerance: the **abstract** last signals of `SevenLateLooks` (`RiseMid`, `RiseOne`,
`RiseTwo`, and down by any amount at any time) from random states with old targets above the places; four followers, `κ = 2` and `3`,
each start cut at 150000 states, so not exhaustive.  Never more than `1/2` above the highest place or target of the start.  Control: if
any rank may be read, the same program climbs `13/4` to `15/4`.  Not run: the control on the fault of task 7160 and the starts of
`SevenPhi.bad_run`, since this system has no places of leaders.

## What is left (a flat list)

1. Even `n`: a bound for ever from a framed time with old targets above.
2. `1/2` in place of `κ - 1/4` in `SevenRiseBase.rise_any`, and in place of `2 κ - 7/4` and `κ - 3/4` here; the searches suggest it.
3. A run that reaches a frame with old targets of followers above their places, or a proof that there is none.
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

namespace SevenRiseFrame

open SevenSpan (Look plc tgt)
open SevenLateLooks
open SevenRiseBase

/-! ## What a view that names `Ξ` shows -/

section views

variable {n m : ℕ} {K : Finset (Fin m)} {S Q : GridView m} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n}
  {Ξ v M : ℝ} {a : Fin m}

/-- **The view `S` names `Ξ`**: a live signal, a pattern of the final phase, a service, or a last phase with a follower. -/
def Names (n : ℕ) (K : Finset (Fin m)) (S : GridView m) (Ξ : ℝ) : Prop :=
  (∃ b l, Two.Live n K S b l Ξ) ∨ Pattern n K S Ξ ∨ InService n K S Ξ ∨ (InFinal n K S Ξ ∧ ∃ q ∈ S, Foll n q.1.1)

/-- **Item (1): some follower is at most `1/4` below a row of `Ξ`.** -/
theorem names_row (h : Names n K S Ξ) : ∃ q ∈ S, Foll n q.1.1 ∧ ∃ k ≤ K.card, row Ξ k ≤ q.1.2 + 1 / 4 := by
  rcases h with ⟨b, l, q, hq, k, ⟨-, -, k2, -, hf, -⟩, h1, -⟩ | ⟨⟨q, hq, hf, h1⟩, -⟩ | ⟨⟨q, hq, -, -, hf, -, -⟩, hg, -⟩ |
    ⟨⟨hg, -⟩, q, hq, hf⟩
  · exact ⟨q, hq, hf, k, k2, by linarith⟩
  · have h1 : q.1.2 = row Ξ (rk K q.2) := h1
    exact ⟨q, hq, hf, _, rk_le K q.2, by linarith⟩
  · refine ⟨q, hq, hf, _, rk_le K q.2, ?_⟩
    rcases hg q hq hf with (h | h) | ⟨-, -, -, ⟨h, -⟩, -⟩
    · have : (0 : ℝ) ≤ (rk K q.2 : ℕ) := Nat.cast_nonneg _
      rw [h]; unfold row; linarith
    · have h : q.1.2 = row Ξ (rk K q.2) := h
      linarith
    · linarith
  · have h := (abs_le.1 (hg q hq hf).1).1
    unfold off at h
    exact ⟨q, hq, hf, _, rk_le K q.2, by linarith⟩

/-- Whoever looks like a follower in `S` is a follower of the places `x`, seen from the height `v`. -/
def Of (x : Fin n → ℝ × ℝ) (v : ℝ) (S : GridView m) : Prop :=
  ∀ q ∈ S, Foll n q.1.1 → ∃ f, Inner n (x f).1 ∧ q.1.2 = (x f).2 - v

/-- The tidied view of a robot. -/
theorem of_tidy (hn : 5 ≤ n) (hQ : Sight (lower (x i).2 x) col i Q) : Of x (x i).2 (tidy n Q) := fun q hq hf => by
  obtain ⟨hq, hu⟩ := tidy_inner hn hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  exact ⟨j, hu, rfl⟩

/-- With the follower that looks itself, whatever colour it takes for its own. -/
theorem of_self (h : Of x (x i).2 S) (hi : Inner n (x i).1) (a : Fin m) : Of x (x i).2 (insert (((x i).1, 0), a) S) :=
  fun q hq hf => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, hi, (sub_self _).symm⟩
    · exact h q hq hf

/-- A sound view of the places `x`. -/
theorem of_sound (hS : Sound n K S) (hb : ∀ q ∈ S, ∃ j, q.1 = ((x j).1, (x j).2 - v)) : Of x v S := fun q hq hf => by
  obtain ⟨j, hj⟩ := hb q hq
  refine ⟨j, ?_, by rw [hj]⟩
  by_contra hno
  obtain ⟨b, hb, hw⟩ := base_of_not_inner hno
  have e1 : q.1.1 = (x j).1 := by rw [hj]
  exact hf b hb (hS.1 b hb q hq (by rw [e1]; exact hw)).1

/-- The view of a leader that is sound for an own colour. -/
theorem of_lead (hQ : Sight (lower (x i).2 x) col i Q) (hS : Sound n K (insert (((x i).1, 0), a) Q)) :
    Of x (x i).2 (insert (((x i).1, 0), a) Q) := of_sound hS fun q hq => by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact ⟨i, by rw [sub_self]⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact ⟨j, rfl⟩

/-- The view behind an open gate of a follower. -/
theorem of_gate (hQ : Sight (lower (x i).2 x) col i Q) {f : ℝ × ℝ → Fin m}
    (hS : Sound n K (Paint n f (insert (((x i).1, 0), a) Q))) : Of x (x i).2 (Paint n f (insert (((x i).1, 0), a) Q)) :=
  of_sound hS fun q hq => by
    obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨i, by rw [sub_self]⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
      exact ⟨j, rfl⟩

/-- If no follower is above `M`, no `Ξ` that a view names is above `M + κ + 3/4`. -/
theorem names_level (hS : Of x v S) (h : Names n K S Ξ) (hM : ∀ f, Inner n (x f).1 → (x f).2 ≤ M) :
    Ξ + v ≤ M + K.card + 3 / 4 := by
  obtain ⟨q, hq, hf, k, hk, h1⟩ := names_row h
  obtain ⟨f, hfi, e1⟩ := hS q hq hf
  have h2 := hM f hfi
  have h3 : (k : ℝ) ≤ K.card := by exact_mod_cast hk
  unfold row at h1
  linarith

/-- The same for a signal that the follower `i` obeys itself (`Two.Heed`: the row of the signal is not above it). -/
theorem obeyed_level {b : ℝ} {l : ℝ × ℝ} {k : ℕ} (h : Signals n K S b l Ξ ((x i).1, 0) k) (h0 : row Ξ k ≤ 0)
    (hM : (x i).2 ≤ M) : Ξ + (x i).2 ≤ M + K.card + 1 / 2 := by
  have h3 : (k : ℝ) ≤ K.card := by exact_mod_cast h.2.2.1
  unfold row at h0
  linarith

end views

/-! ## A rising *Look* does not leave the other followers behind -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j : Fin n} {z : ℝ × ℝ}

theorem two_le (h2 : ∃ i j, col i ≠ col j) : (2 : ℝ) ≤ (palette col).card := by
  obtain ⟨i, j, hij⟩ := h2
  have : 2 ≤ (palette col).card := Finset.one_lt_card.2 ⟨_, mem_palette _ i, _, mem_palette _ j, hij⟩
  exact_mod_cast this

/-- **A *Look* that raises a follower ends at most `κ - 3/4` above every other follower**, all `n ≥ 5`. -/
theorem rise_over (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (h2 : ∃ i j, col i ≠ col j) (hi : Inner n (x i).1)
    (hL : Look col x i z) (hz : (x i).2 < z.2) (hji : j ≠ i) (hj : Inner n (x j).1) :
    z.2 ≤ (x j).2 + (palette col).card - 3 / 4 := by
  have hW := no_wait hi hL hz
  have hκ := two_le h2
  have fin : ∀ k ∈ palette col, ∀ Ξ, z.2 ≤ row Ξ (rk (palette col) k) + 1 / 4 →
      ((x j).2 = row Ξ (rk (palette col) (col j)) ∨ row Ξ (rk (palette col) k) - 1 / 4 ≤ (x j).2) →
      z.2 ≤ (x j).2 + (palette col).card - 3 / 4 := by
    intro k hk Ξ h1 h3
    have a1 : (1 : ℝ) ≤ (rk (palette col) k : ℕ) := by exact_mod_cast rk_pos hk
    have a2 : ((rk (palette col) (col j) : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    unfold row at h1 h3
    rcases h3 with h3 | h3 <;> linarith
  by_cases ho : Odd n
  · obtain ⟨k, hk, Ξ, -, h1, h3⟩ := rise_look_odd ho hi hL hW hz
    exact fin k hk Ξ (by linarith) ((h3 j hji hj).imp id fun h => h.2.1.1)
  · obtain ⟨k, hk, Ξ, -, ⟨_, _, _, _, _, h1⟩, h3⟩ := rise_look ho hn hc hi hL hW hz
    exact fin k hk Ξ (by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩ <;> linarith) ((h3 j hji hj).imp id fun h => h.2.1.1)

/-- For odd `n` a rise is at most `1/4`. -/
theorem rise_quarter (ho : Odd n) (hi : Inner n (x i).1) (hL : Look col x i z) (hz : (x i).2 < z.2) :
    z.2 ≤ (x i).2 + 1 / 4 := by
  obtain ⟨k, -, Ξ, h0, h1, -⟩ := rise_look_odd ho hi hL (no_wait hi hL hz) hz
  linarith

end look

/-! ## Places and targets while an old target is left -/

section mixed

variable {ι : Type*} {p g p' g' : ι → ℝ} {U C : ℝ} {i : ι}

/-- Some followers, `O`, still have old targets: they are not above `U`.  No other target is more than `1/4` above its place, and
nothing is above `C`. -/
def Mixed (U C : ℝ) (p g : ι → ℝ) : Prop :=
  ∃ O : ι → Prop, (∃ j, O j) ∧ (∀ j, O j → p j ≤ U ∧ g j ≤ U) ∧ (∀ j, ¬ O j → g j ≤ p j + 1 / 4) ∧ ∀ j, p j ≤ C ∧ g j ≤ C

theorem Mixed.moves (h : Mixed U C p g) (M : Moves p g p') : Mixed U C p' g := by
  obtain ⟨O, h1, h2, h3, h4⟩ := h
  refine ⟨O, h1, fun j hj => ⟨M.le (h2 j hj).1 (h2 j hj).2, (h2 j hj).2⟩, fun j hj => ?_,
    fun j => ⟨M.le (h4 j).1 (h4 j).2, (h4 j).2⟩⟩
  have := h3 j hj
  rcases M j with h | h <;> linarith [h.1, h.2]

/-- One *Look*: old targets are left, or there are none any more. -/
theorem Mixed.look (h : Mixed U C p g) (hC : U + 1 / 4 ≤ C) (hj : ∀ j, j ≠ i → g' j = g j) (h1 : g' i ≤ p i + 1 / 4)
    (h2 : g' i ≤ p i ∨ ∀ j, j ≠ i → p j ≤ U → g' i ≤ C) :
    Mixed U C p g' ∨ ((∀ j, g' j ≤ p j + 1 / 4) ∧ ∀ j, p j ≤ C ∧ g' j ≤ C) := by
  obtain ⟨O, ⟨a, ha⟩, h3, h4, h5⟩ := h
  have hi : g' i ≤ C := by
    rcases h2 with h2 | h2
    · exact h2.trans (h5 i).1
    · by_cases hai : a = i
      · subst hai; linarith [(h3 a ha).1]
      · exact h2 a hai (h3 a ha).1
  have top : ∀ j, p j ≤ C ∧ g' j ≤ C := fun j => by
    by_cases hji : j = i
    · subst hji; exact ⟨(h5 j).1, hi⟩
    · rw [hj j hji]; exact h5 j
  have near : ∀ j, ¬ (O j ∧ j ≠ i) → g' j ≤ p j + 1 / 4 := fun j hn => by
    by_cases hji : j = i
    · subst hji; exact h1
    · rw [hj j hji]; exact h4 j fun h => hn ⟨h, hji⟩
  by_cases hO : ∃ j, O j ∧ j ≠ i
  · exact .inl ⟨fun j => O j ∧ j ≠ i, hO, fun j h => ⟨(h3 j h.1).1, by rw [hj j h.2]; exact (h3 j h.1).2⟩, near, top⟩
  · exact .inr ⟨fun j => near j fun h => hO ⟨j, h⟩, top⟩

end mixed

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- One event for the followers: the places move and the targets stay, or one follower looks. -/
theorem event_cases (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (e : Fin w.1.n ≃ Fin w.1.n) {t : ℕ} (ht : T ≤ t) :
    (Moves (fun j : Fo e => (plc r α c t j.1).2) (fun j => (tgt r α c t j.1).2) (fun j => (plc r α c (t + 1) j.1).2) ∧
      ∀ j : Fo e, tgt r α c (t + 1) j.1 = tgt r α c t j.1) ∨
    (plc r α c (t + 1) = plc r α c t ∧ ∃ i : Fo e, (∀ j : Fo e, j ≠ i → tgt r α c (t + 1) j.1 = tgt r α c t j.1) ∧
      ((tgt r α c (t + 1) i.1).2 ≤ (plc r α c t i.1).2 ∨
        Look w.1.col (plc r α c t) i.1 (tgt r α c (t + 1) i.1) ∧ (plc r α c t i.1).2 < (tgt r α c (t + 1) i.1).2)) := by
  have hFr := p2_frame δ hδ w r hr hn h2 α c T hF t ht
  have still : ∀ {a b : ℝ}, (a ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ a) := fun {a b} =>
    (le_total a b).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩
  rcases SevenSpan.run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hK⟩
  · refine .inl ⟨fun j => ?_, fun j => by rw [hy]⟩
    simp only [hx]
    exact still
  · refine .inl ⟨fun j => ?_, fun j => by rw [hy]⟩
    by_cases hji : j.1 = i
    · have : (plc r α c (t + 1) j.1).2 = (plc r α c t j.1).2 + β * ((tgt r α c t j.1).2 - (plc r α c t j.1).2) := by
        rw [hji, hx]; rfl
      simp only [this]
      rcases le_total (plc r α c t j.1).2 (tgt r α c t j.1).2 with h | h
      · left; constructor <;> nlinarith
      · right; constructor <;> nlinarith
    · simp only [hj j.1 hji]
      exact still
  · by_cases hb : Base w.1.n (slot e i)
    · refine .inl ⟨fun j => ?_, fun j => hy j.1 fun h => j.2 (h ▸ hb)⟩
      simp only [hx]
      exact still
    · refine .inr ⟨hx, ⟨i, hb⟩, fun j hj => hy j.1 fun h => hj (Subtype.ext h), ?_⟩
      exact (le_or_gt (tgt r α c (t + 1) i).2 (plc r α c t i).2).imp id fun h => ⟨hK, h⟩

/-- **As long as one follower has its target of the time `T`**, no follower and no target of a follower is above `U + κ - 3/4`.
All `n ≥ 5`; the targets of the time `T` may be above the places. -/
theorem old_rest (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) {U : ℝ}
    (hU : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ U ∧ (tgt r α c T f).2 ≤ U) {t : ℕ} (ht : T ≤ t)
    {j : Fin w.1.n} (hj : Inner w.1.n (plc r α c T j).1) (hold : ∀ u, T ≤ u → u ≤ t → tgt r α c u j = tgt r α c T j)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) :
    (plc r α c t f).2 ≤ U + (palette w.1.col).card - 3 / 4 ∧ (tgt r α c t f).2 ≤ U + (palette w.1.col).card - 3 / 4 := by
  obtain ⟨e, hc⟩ := cells_from hδ hr hn h2 hF
  have hκ := two_le h2
  have hjb := inner_fo (hc T le_rfl) hj
  have main : ∀ t, T ≤ t → (∀ u, T ≤ u → u ≤ t → tgt r α c u j = tgt r α c T j) → (plc r α c t j).2 ≤ U ∧
      ∀ f : Fo e, (plc r α c t f.1).2 ≤ U + (palette w.1.col).card - 3 / 4 ∧
        (tgt r α c t f.1).2 ≤ U + (palette w.1.col).card - 3 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine fun _ => ⟨(hU j hj).1, fun f => ?_⟩
      have := hU f.1 (fo_inner hn (hc T le_rfl) f).1
      constructor <;> linarith [this.1, this.2]
    | succ t ht ih =>
      intro hold
      obtain ⟨a1, a2⟩ := ih fun u u1 u2 => hold u u1 (by omega)
      rcases event_cases hδ hr hn h2 hF e ht with ⟨hM, hg⟩ | ⟨hp, i, hg, hL⟩
      · refine ⟨hM.le (j := ⟨j, hjb⟩) a1 ?_, fun f => ⟨hM.le (a2 f).1 (a2 f).2, by rw [hg f]; exact (a2 f).2⟩⟩
        show (tgt r α c t j).2 ≤ U
        rw [hold t ht (by omega)]; exact (hU j hj).2
      · rw [hp]
        refine ⟨a1, fun f => ⟨(a2 f).1, ?_⟩⟩
        by_cases hfi : f = i
        swap
        · rw [hg f hfi]; exact (a2 f).2
        subst hfi
        rcases hL with hL | ⟨hL, hz⟩
        · exact hL.trans (a2 f).1
        by_cases hfj : f.1 = j
        · rw [hfj, hold (t + 1) (by omega) le_rfl]
          linarith [(hU j hj).2]
        · have := rise_over hn (hc t ht) h2 (fo_inner hn (hc t ht) f).1 hL hz (fun h => hfj h.symm)
            (fo_inner hn (hc t ht) ⟨j, hjb⟩).1
          linarith
  exact (main t ht hold).2 ⟨f, inner_fo (hc t ht) hf⟩

/-- **Odd `n`: the bound from any framed time**, for ever.  The targets of the time `T` may be above the places. -/
theorem rise_old_odd (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (ho : Odd w.1.n) {T : ℕ} (hF : Framed α c (r.posAt T) (aimAt r T)) {U : ℝ}
    (hU : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ U ∧ (tgt r α c T f).2 ≤ U) {t : ℕ} (ht : T ≤ t)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) :
    (plc r α c t f).2 ≤ U + 2 * (palette w.1.col).card - 7 / 4 ∧
      (tgt r α c t f).2 ≤ U + 2 * (palette w.1.col).card - 7 / 4 := by
  obtain ⟨e, hc⟩ := cells_from hδ hr hn h2 hF
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ2 : 2 ≤ κ := hκ ▸ two_le h2
  rw [← hκ]
  have main : ∀ t, T ≤ t → Mixed U (U + κ - 3 / 4) (fun j : Fo e => (plc r α c t j.1).2) (fun j => (tgt r α c t j.1).2) ∨
      InvMid (rankN e w.1.col) (fun j => (plc r α c t j.1).2 - (U + 2 * κ - 9 / 4))
        fun j => (tgt r α c t j.1).2 - (U + 2 * κ - 9 / 4) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have h0 : ∀ j : Fo e, (plc r α c T j.1).2 ≤ U ∧ (tgt r α c T j.1).2 ≤ U := fun j => hU j.1 (fo_inner hn (hc T le_rfl) j).1
      obtain ⟨q, -⟩ := rank_one (e := e) hn ho w.2.2.2
      exact .inl ⟨fun _ => True, ⟨q, trivial⟩, fun j _ => h0 j, fun j h => absurd trivial h,
        fun j => by constructor <;> linarith [(h0 j).1, (h0 j).2]⟩
    | succ t ht ih =>
      rcases ih with ih | ih
      swap
      · refine .inr (induct_from hδ hr hn h2 hF hc (fun I M => I.moves M) (fun I h1 h2 => I.lower h1 h2) ?_ ht ih (t + 1)
          (Nat.le_succ t))
        intro t g g' i z ht I hj hL hW hz hg
        have R := rise_mid ho hn (hc t ht) i hL hW hz (U + 2 * κ - 9 / 4)
        rw [← hg] at R
        exact I.rise (rank_one hn ho w.2.2.2) (rank_two ho w.2.2.2 h2) (fo_four_odd hn ho) hj (by rw [hg]; linarith) R
      rcases event_cases hδ hr hn h2 hF e ht with ⟨hM, hg⟩ | ⟨hp, i, hg, hL⟩
      · left
        simp only [hg]
        exact ih.moves hM
      · rw [hp]
        have hi := (fo_inner hn (hc t ht) i).1
        have key := ih.look (i := i) (g' := fun j : Fo e => (tgt r α c (t + 1) j.1).2) (by linarith)
          (fun j hj => by simp only [hg j hj])
          (by
            rcases hL with hL | ⟨hL, hz⟩
            · linarith
            · exact rise_quarter ho hi hL hz)
          (hL.imp id fun ⟨hL, hz⟩ j hj hjU => by
            have := rise_over hn (hc t ht) h2 hi hL hz (fun h => hj (Subtype.ext h)) (fo_inner hn (hc t ht) j).1
            rw [← hκ] at this
            linarith)
        refine key.imp id fun ⟨k1, k2⟩ => mid_low (fun j => ?_) (fun j => ?_) fun j => ?_
        · have := k1 j
          linarith
        · have := k2 j
          constructor <;> linarith [this.1, this.2]
        · have h3 : (rankN e w.1.col j : ℝ) ≤ κ := by rw [hκ]; exact (rank_mem e j).2
          have := (k2 j).2
          linarith
  rcases main t ht with ⟨O, -, -, -, h⟩ | h
  · have := h ⟨f, inner_fo (hc t ht) hf⟩
    constructor <;> linarith [this.1, this.2]
  · have := h.top ⟨f, inner_fo (hc t ht) hf⟩
    constructor <;> linarith [this.1, this.2]

/-! ### Every `Ξ` that is read -/

variable {S : GridView w.1.m} {Ξ v : ℝ}

/-- **The bound of `level_any` for every `Ξ` that a view names**, with no premise on `Ξ`. -/
theorem read_any (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {s : ℕ} (hs : T ≤ s) {Ξ₀ : ℝ}
    (h0 : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    (hS : Of (plc r α c t) v S) (h : Names w.1.n (palette w.1.col) S Ξ) :
    Ξ + v ≤ Ξ₀ + 2 * (palette w.1.col).card + 1 / 2 := by
  have := names_level hS h fun f hf => (rise_any hδ hr hn h2 hF hT hs h0 ht hf).1
  linarith

/-- The same against the highest follower of the time `T`. -/
theorem read_top (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) (hT : Flat r α c T) {A : ℝ}
    (hA : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ A) {t : ℕ} (ht : T ≤ t)
    (hS : Of (plc r α c t) v S) (h : Names w.1.n (palette w.1.col) S Ξ) : Ξ + v ≤ A + (palette w.1.col).card + 5 / 4 := by
  have := names_level hS h fun f hf => (rise_top hδ hr hn h2 hF hT hA ht hf).1
  linarith

/-- All `n`, old targets above allowed: while one follower has its target of the time `T`. -/
theorem read_old (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hF : Framed α c (r.posAt T) (aimAt r T)) {U : ℝ}
    (hU : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ U ∧ (tgt r α c T f).2 ≤ U) {t : ℕ} (ht : T ≤ t)
    {j : Fin w.1.n} (hj : Inner w.1.n (plc r α c T j).1) (hold : ∀ u, T ≤ u → u ≤ t → tgt r α c u j = tgt r α c T j)
    (hS : Of (plc r α c t) v S) (h : Names w.1.n (palette w.1.col) S Ξ) : Ξ + v ≤ U + 2 * (palette w.1.col).card := by
  have := names_level hS h fun f hf => (old_rest hδ hr hn h2 hF hU ht hj hold hf).1
  linarith

/-- Odd `n`, old targets above allowed: for ever. -/
theorem read_old_odd (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (ho : Odd w.1.n) {T : ℕ} (hF : Framed α c (r.posAt T) (aimAt r T)) {U : ℝ}
    (hU : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ U ∧ (tgt r α c T f).2 ≤ U) {t : ℕ} (ht : T ≤ t)
    (hS : Of (plc r α c t) v S) (h : Names w.1.n (palette w.1.col) S Ξ) : Ξ + v ≤ U + 3 * (palette w.1.col).card - 1 := by
  have := names_level hS h fun f hf => (rise_old_odd hδ hr hn h2 ho hF hU ht hf).1
  linarith

end runs

end SevenRiseFrame

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
