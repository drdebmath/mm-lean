module

public import MobilityMatters.Survey.Separation.Async.ThreeEarly
public import MobilityMatters.Survey.Separation.Shared.PosOfCompletes

@[expose] public section

/-!
# Third revision for `separation/async`: the clean states of a grid, and `P5_settle` from three statements

Hub task 6969.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own third revision**
(`Async/RevisedThree.lean`, task 6925; for even `n` the two middle robots lead), never the printed one, and the
statements are ours about it.  No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| pp. 187-188, a state of the service on a grid, places and targets (ours) | `Serve` | DEFINED |
| p. 188, a state of the final phase, places and targets (ours) | `Finish` | DEFINED |
| the two together, with the frame invariant (ours) | `Clean` | DEFINED |
| a clean state is a grid (ours) | `Clean.isGrid` | PROVED |
| an equidistant level row is clean (ours; p. 187, rule C) | `clean_of_row` | PROVED |
| the spacing of the first frame is at most `(w + 2 h) / (n - 1)` (ours) | `spacing_le` | PROVED, for an admitted run, `5 ≤ n`, two colours |
| a frame that is not there at time `0` is entered on a level row (ours) | `enter_row` | PROVED, for an admitted run, `5 ≤ n`, two colours |
| a level row in a frame becomes clean within `3 epochs` epochs (ours) | `row_clean` | PROVED, for an admitted run, `0 < δ`, `5 ≤ n`, two colours |
| every event keeps a clean state clean | `CleanKeeps` | DEFINED here; PROVED as `clean_keeps` in `Async/ThreeKeep.lean` |
| from a start that is a frame: clean, a level row, or a break begins, in `O(epochs)` epochs | `StartLeads` | STATED ONLY, not proved and not refuted; a part is in `Async/ThreeStart.lean` |
| a break ends in a clean state or on a level row, in `O(epochs)` epochs | `BreakEnds` | **REFUTED**: `not_break_ends` in `Async/ThreeBreakRefuted.lean` |
| `P5_settle` from the three statements | `settle_of` | PROVED (CONDITIONAL: `CleanKeeps`, `StartLeads`, `BreakEnds`), but **vacuous**: `BreakEnds` is false |
| `P5_settle` | `not_P5_settle` in `Async/ThreeBreakRefuted.lean` | **REFUTED** for this third revision |

## The argument that was planned

It fails at one step: a break need not end.  The other steps stand, except `StartLeads`, which is open.

A frame is there at time `0`, when all robots wait, or it is entered on a level row (`enter_row`): before the first
row only rules A and B are used, and they form no frame.  On a level row rule C brings the leaders to their
equidistant places, and then the state is clean (`row_clean`).  A start that is a frame can be anything, for
instance signals and rows that belong together only in part; it becomes clean, or a leader begins a break
(`StartLeads`, open).  A break should end on a level row (`BreakEnds`); this is false.  A clean state stays clean, and no leader of a clean
state is `α/3` or more from its base.

`Clean` is the predicate that P7 needs too: a run stops only in clean states.

## Test before the proof: evidence only

**This test missed the run that refutes `BreakEnds`.**  In that run the heights grow for ever and no state occurs twice,
so a search for cycles of states does not find it.

The search program of task 6925 with more stop points (a leader is stopped at every signal abscissa, a robot
at `Ξ`, at the rows and at `1/4` and `1/8` from them, for every reading of the view); integers of size `10⁻¹²`
with tolerance `2·10⁻⁸`, so **not exact arithmetic**; `n = 5, …, 8`, two to four colours.  Many state spaces were cut
off at 20000 to 200000 states.

* No order violation, no meeting, no stuck state, no fair cycle; the state graphs have no cycle at all.
* `Clean` with the targets of pending moves: kept by every event, also with a move that will stop on its way;
  true in every state in which nobody moves any more, and in every equidistant level row.  Two earlier versions of
  `Finish` were refuted by the same test (a leader on its row whose colour no follower has; a follower that calls the
  leader of the other half before its own).
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## Clean states, in folded grid units

`x` are the places and `y` the targets of the robots, `col` their colours; the height `0` is any fixed height. -/

section clean

variable {n m : ℕ}

/-- The points `p` in folded grid units, heights from `0`. -/
def shape (n : ℕ) (α c : ℝ) (p : Fin n → P) (i : Fin n) : ℝ × ℝ := spot n α c 0 (p i)

/-- The present colours. -/
def palette (col : Fin n → Fin m) : Finset (Fin m) := Finset.univ.image col

/-- The height of the row of the colour of robot `i`. -/
def rowOf (col : Fin n → Fin m) (Ξ : ℝ) (i : Fin n) : ℝ := row Ξ (rk (palette col) (col i))

/-- `l` is the leader with base `b`. -/
def Leads (x : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop := Base n b ∧ Wide (x l).1 b

/-- The signal point of the leader with base `b` for the follower `f` and its right row. -/
def signalFor (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (f : Fin n) : ℝ × ℝ :=
  sig n (palette col).card b Ξ (x f).1 (rk (palette col) (col f))

/-- The point at the fraction `s` of the way from `(b, Ξ)` to `S`. -/
def onWay (b Ξ : ℝ) (S : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (b + s * (S.1 - b), Ξ + s * (S.2 - Ξ))

/-- **The service**, places and targets.  A follower waits on `Ξ` or on its row, or it is on the way down to its row
and its leader holds the signal.  A leader is on the ray from `(b, Ξ)` to the signal point of one follower: outwards
only if this follower is not on its row, inwards only if it is. -/
structure Serve (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop where
  two : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f'
  foll : ∀ f, Foll n (x f).1 → (y f).1 = (x f).1 ∧
    ((y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)) ∨
      (rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ Ξ ∧
        ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f ∧ y l = x l))
  lead : ∀ b l, Leads x b l → ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ,
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ x l = onWay b Ξ (signalFor col x b Ξ f) s ∧
      y l = onWay b Ξ (signalFor col x b Ξ f) s' ∧
      (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f)

/-- The height of robot `f` above its row. -/
def gap (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (f : Fin n) : ℝ := (x f).2 - rowOf col Ξ f

/-- `f` is the follower that calls the leader `l` with base `b`: the closest one of the colour of `l`. -/
def Caller (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (l f : Fin n) : Prop :=
  Foll n (x f).1 ∧ col f = col l ∧
    ∀ f', Foll n (x f').1 → col f' = col l → |(x f).1 - b| ≤ |(x f').1 - b|

/-- The offset `v` of the follower `f` is a call for the base `b`: down in the own half, up in the other. -/
def Towards (x : Fin n → ℝ × ℝ) (b : ℝ) (f : Fin n) (v : ℝ) : Prop :=
  (v < 0 ∧ Own b (x f).1) ∨ (0 < v ∧ ¬ Own b (x f).1)

/-- The leader `l` waits on the row of its colour, and a follower has this colour. -/
def LeadDone (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  (∃ f, Foll n (x f).1 ∧ col f = col l) ∧ x l = (b, rowOf col Ξ l) ∧ y l = x l

/-- The leader `l` waits at `(b, Ξ)`. -/
def LeadWaits (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop := x l = (b, Ξ) ∧ y l = x l

/-- The leader `l` is on its base column on the way down to its row, and its caller holds the call. -/
def LeadMoves (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  (x l).1 = b ∧ (y l).1 = b ∧ rowOf col Ξ l ≤ (y l).2 ∧ (y l).2 ≤ (x l).2 ∧ (x l).2 ≤ Ξ ∧
    ∃ f, Caller col x b l f ∧ y f = x f ∧ |gap col x Ξ f| = 1 / 4 ∧ Towards x b f (gap col x Ξ f)

/-- The leader `l` comes home to `(b, Ξ)`, and all followers wait on their rows: along the ray of the last signal
or, if no follower has its colour, up its base column. -/
def LeadHome (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  (∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f ∧ y f = x f) ∧
    ((∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s' ∧ s' ≤ s ∧ s ≤ 1 ∧
        x l = onWay b Ξ (signalFor col x b Ξ f) s ∧ y l = onWay b Ξ (signalFor col x b Ξ f) s') ∨
      ((∀ f, Foll n (x f).1 → col f ≠ col l) ∧ (x l).1 = b ∧ (y l).1 = b ∧ (x l).2 ≤ (y l).2 ∧ (y l).2 ≤ Ξ))

/-- **The final phase**, places and targets.  Every follower is on its row up to a call of at most `1/4`, and only one
colour calls; a call grows only while its leader waits, and it is taken back only when its leader is on its row. -/
structure Finish (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop where
  foll : ∀ f, Foll n (x f).1 → (y f).1 = (x f).1 ∧ |gap col x Ξ f| ≤ 1 / 4 ∧ |gap col y Ξ f| ≤ 1 / 4
  back : ∀ f, Foll n (x f).1 → gap col x Ξ f ≠ 0 → ∃ b l, Leads x b l ∧ Caller col x b l f ∧
    Towards x b f (gap col x Ξ f) ∧
      (gap col x Ξ f * gap col y Ξ f < gap col x Ξ f ^ 2 → LeadDone col x y Ξ b l)
  out : ∀ f, Foll n (x f).1 → gap col y Ξ f ≠ 0 → ∃ b l, Leads x b l ∧ Caller col x b l f ∧
    Towards x b f (gap col y Ξ f) ∧
      (gap col x Ξ f * gap col y Ξ f < gap col y Ξ f ^ 2 → Odd n ∨ LeadWaits x y Ξ b l)
  own : ∀ f, Foll n (x f).1 → (0 < gap col x Ξ f ∨ 0 < gap col y Ξ f) → ∀ b l, Leads x b l →
    Own b (x f).1 → Caller col x b l f → LeadDone col x y Ξ b l
  lead : ∀ b l, Leads x b l → LeadDone col x y Ξ b l ∨ LeadWaits x y Ξ b l ∨ LeadMoves col x y Ξ b l ∨
    LeadHome col x y Ξ b l
  order : ∀ f, Foll n (x f).1 → (gap col x Ξ f ≠ 0 ∨ gap col y Ξ f ≠ 0) →
    (∀ f', Foll n (x f').1 → (gap col x Ξ f' ≠ 0 ∨ gap col y Ξ f' ≠ 0) → col f' = col f) ∧
    ∀ b l, Leads x b l → (col l < col f → LeadDone col x y Ξ b l) ∧
      (col f < col l → LeadWaits x y Ξ b l ∨ LeadDone col x y Ξ b l)

/-- **A clean state** of the frame with spacing `α` and line of symmetry `x = c`: places `p` and targets `g`. -/
def Clean (α c : ℝ) (p g : Fin n → P) (col : Fin n → Fin m) : Prop :=
  Framed α c p g ∧ (∀ b l, Leads (shape n α c p) b l → Near (shape n α c p l).1 b) ∧
    ∃ Ξ, Serve col (shape n α c p) (shape n α c g) Ξ ∨ Finish col (shape n α c p) (shape n α c g) Ξ

/-- **A break has begun**: a leader is outside its base, and the followers have different heights. -/
def Breaking (α c : ℝ) (p : Fin n → P) : Prop :=
  (∃ b l, Leads (shape n α c p) b l ∧ Outside b (shape n α c p l).1) ∧
    ∃ f f', Inner n (shape n α c p f).1 ∧ Inner n (shape n α c p f').1 ∧ p f 1 ≠ p f' 1

/-- All robots are on one row, and every robot is on the way to its equidistant place. -/
def RowPhase (p g : Fin n → P) : Prop := ∃ L R k, Two.OnRow p g L R k

/-- In a clean state every leader is less than `α/3` from its base. -/
theorem Clean.isGrid {α c : ℝ} {p g : Fin n → P} {col : Fin n → Fin m} (h : Clean α c p g col) :
    IsGrid n α c (Finset.univ.image p) := by
  obtain ⟨hF, hN, -⟩ := h
  have hI := hF.isFrame
  refine ⟨hI.1, fun i hi => ?_⟩
  obtain ⟨q, hq, hc⟩ := hI.2 i hi
  refine ⟨q, hq, ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  rcases hc with ⟨hb, hw⟩ | ⟨hb, e⟩
  · exact .inl ⟨hb, hN _ j ⟨hb, hw⟩⟩
  · exact .inr ⟨hb, e⟩

/-! ## The equidistant row is clean -/

/-- On an equidistant place a leader is exactly on its base column. -/
theorem lead_centre (hn : 5 ≤ n) {j : ℕ} {b : ℝ} (hb : Base n b)
    (hw : Wide (fold n ((j : ℝ) - half n)) b) : fold n ((j : ℝ) - half n) = b := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  by_cases ho : Odd n
  · rw [fold_odd ho] at hw ⊢
    obtain ⟨k, hk⟩ := ho
    have hk' : (n : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    rw [(base_odd ⟨k, hk⟩).1 hb] at hw ⊢
    unfold Wide at hw
    rw [ite_eq_left rfl, abs_le] at hw
    have h1 : (j : ℝ) < k + 1 := by linarith [hw.2]
    have h2 : (k : ℝ) < j + 1 := by linarith [hw.1]
    have h1' : j < k + 1 := by exact_mod_cast h1
    have h2' : k < j + 1 := by exact_mod_cast h2
    have : j = k := by omega
    subst this
    rw [hh, hk']; ring
  · obtain ⟨i, hi, e⟩ := base_index (by omega : 0 < n) hb
    have hc : FCol n i (fold n ((j : ℝ) - half n)) := .inl ⟨e ▸ hb, e ▸ hw⟩
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    have hk' : (n : ℝ) = k + k := by exact_mod_cast hk
    have hs : ∀ u : ℝ, u = -(1 / 2) ∨ u = 1 / 2 → fold n u = Real.sign u * half n := by
      rintro u (rfl | rfl)
      · unfold fold
        rw [ite_eq_right ho, ite_eq_left (by rw [abs_le]; constructor <;> norm_num),
          Real.sign_of_neg (by norm_num), hh]; ring
      · unfold fold
        rw [ite_eq_right ho, ite_eq_left (by rw [abs_le]; constructor <;> norm_num),
          Real.sign_of_pos (by norm_num), hh]; ring
    have hb' := (base_even ho).1 hb
    rcases fcol_even hn ho hi hc with ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩
    · have h1 : (j : ℝ) < k := by linarith
      have h2 : (k : ℝ) < j + 2 := by linarith
      have h1' : j < k := by exact_mod_cast h1
      have h2' : k < j + 2 := by exact_mod_cast h2
      have h3 : (j : ℝ) + 1 = k := by exact_mod_cast (by omega : j + 1 = k)
      have eu : (j : ℝ) - half n = -(1 / 2) := by rw [hh]; linarith
      rw [hs _ (.inl eu), eu, Real.sign_of_neg (by norm_num), e, a]; push_cast; ring
    · have h1 : (k : ℝ) < j + 1 := by linarith
      have h2 : (j : ℝ) < k + 1 := by linarith
      have h1' : k < j + 1 := by exact_mod_cast h1
      have h2' : j < k + 1 := by exact_mod_cast h2
      have h3 : (j : ℝ) = k := by exact_mod_cast (by omega : j = k)
      have eu : (j : ℝ) - half n = 1 / 2 := by rw [hh]; linarith
      have ha : (i : ℝ) + 1 = n := by exact_mod_cast a
      rw [hs _ (.inr eu), eu, Real.sign_of_pos (by norm_num), e, hh]; linarith
    · exfalso
      have ha : (1 : ℝ) ≤ i := by exact_mod_cast a
      have hi1 : (2 : ℝ) * i < n := by exact_mod_cast a1
      rcases hb' with h | h <;> rw [hh] at h <;> rw [hh] at e <;> linarith
    · exfalso
      have ha : (n : ℝ) ≤ 2 * i := by exact_mod_cast a
      have hi1 : (i : ℝ) + 2 ≤ n := by exact_mod_cast a1
      rcases hb' with h | h <;> rw [hh] at h <;> rw [hh] at e <;> linarith

/-- Every base serves a column of a follower. -/
theorem own_column (hn : 5 ≤ n) {b : ℝ} (hb : Base n b) :
    ∃ i < n, ¬ Base n ((i : ℝ) - half n) ∧ Own b ((i : ℝ) - half n) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  unfold Own
  by_cases ho : Odd n
  · refine ⟨0, by omega, ?_, by rw [(base_odd ho).1 hb, mul_zero]⟩
    rw [base_odd ho, hh]; push_cast; intro h; linarith
  · rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨n - 2, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega)]
      · rw [base_even ho, hh]; push_cast; rintro (h | h) <;> linarith
      · rw [hh]; push_cast; nlinarith
    · refine ⟨1, by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; push_cast; rintro (h | h) <;> linarith
      · rw [hh]; push_cast; nlinarith

theorem clean_of_row {α c L R : ℝ} {p g : Fin n → P} {k : Fin n ≃ Fin n} {col : Fin n → Fin m} (hn : 5 ≤ n)
    (h2 : ∃ i j, col i ≠ col j) (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : Two.OnRow p g L R k)
    (he : Equi n α c (Finset.univ.image p)) : Clean α c p g col := by
  obtain rfl := h.equi_idle hn he
  have hF := equi_frame hn he
  have hfr : Framed α c g g := framed_of_vert hn hF fun _ => rfl
  obtain ⟨hα, e, hcell⟩ := id hfr
  -- every robot is on an equidistant place
  have centre : ∀ i, ∃ j < n, (g i 0 - c) / α = (j : ℝ) - half n := by
    intro i
    obtain ⟨j, hj, hjc⟩ := cell_centre hn (e i).isLt (hcell i).1
    obtain ⟨q, hq, eq⟩ := he.2 j hj
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hq
    rw [← eq] at hjc
    have : i' = i := e.injective (Fin.ext (((hcell i').1.index hn hjc)))
    exact ⟨j, hj, this ▸ eq⟩
  set x := shape n α c g with hx
  have hx1 : ∀ i, (x i).1 = fold n ((g i 0 - c) / α) := fun _ => rfl
  have hx2 : ∀ i j, (x i).2 = (x j).2 := fun i j => by
    show (g i 1 - 0) / α = (g j 1 - 0) / α
    rw [h.row i j]
  have lead0 : ∀ b l, Leads x b l → (x l).1 = b := by
    rintro b l ⟨hb, hw⟩
    obtain ⟨j, -, e'⟩ := centre l
    rw [hx1, e'] at hw ⊢
    exact lead_centre hn hb hw
  have uniq : ∀ i j, (x i).1 = (x j).1 → i = j := by
    intro i j hij
    have h1 := (hcell i).1
    rw [← hx1, hij, hx1] at h1
    exact e.injective (Fin.ext (h1.index hn (hcell j).1))
  have inner : ∀ b, Base n b → ∃ f, Foll n (x f).1 ∧ Own b (x f).1 := by
    intro b hb
    obtain ⟨i, hi, hnb, ho⟩ := own_column hn hb
    have hf := (hcell (e.symm ⟨i, hi⟩)).1
    rw [Equiv.apply_symm_apply] at hf
    have hv : (x (e.symm ⟨i, hi⟩)).1 = (i : ℝ) - half n := by
      rcases hf with ⟨hb', -⟩ | ⟨-, e'⟩
      · exact absurd hb' hnb
      · exact e'
    exact ⟨_, foll_of_col (by omega) hnb (.inr ⟨hnb, hv⟩), by rw [hv]; exact ho⟩
  have near0 : ∀ b l, Leads x b l → Near (x l).1 b := fun b l hl => by
    unfold Near; rw [lead0 b l hl, sub_self, abs_zero]; norm_num
  refine ⟨hfr, near0, ?_⟩
  by_cases htwo : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f'
  · -- two colours of followers: the service with `Ξ` at the height of the row
    obtain ⟨f0, -⟩ := id htwo
    refine ⟨(x f0).2, .inl ⟨htwo, fun f _ => ⟨rfl, .inl ⟨rfl, .inl (hx2 _ _)⟩⟩, fun b l hl => ?_⟩⟩
    obtain ⟨f, hf, ho⟩ := inner b hl.1
    have ex : x l = onWay b (x f0).2 (signalFor col x b (x f0).2 f) 0 := by
      unfold onWay
      refine Prod.ext ?_ ?_
      · simp only [zero_mul, add_zero]; exact lead0 b l hl
      · simp only [zero_mul, add_zero]; exact hx2 _ _
    exact ⟨f, hf, ho, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ex, ex,
      fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  -- one colour of followers: they are on their row already, and no leader has their colour
  push Not at htwo
  obtain ⟨b0, hb0⟩ : ∃ b, Base n b := by
    by_cases ho : Odd n
    · exact ⟨0, (base_odd ho).2 rfl⟩
    · exact ⟨half n, (base_even ho).2 (.inl rfl)⟩
  obtain ⟨f0, hf0, -⟩ := inner b0 hb0
  have isLead : ∀ j, col j ≠ col f0 → ∃ b, Leads x b j := by
    intro j hj
    have hnf : ¬ Foll n (x j).1 := fun hf => hj (htwo j f0 hf hf0)
    unfold Foll at hnf
    push Not at hnf
    obtain ⟨b, hb, hw⟩ := hnf
    exact ⟨b, hb, wide_of_near hw⟩
  have absent : ∀ b l, Leads x b l → col f0 ≠ col l := by
    intro b l hl hcol
    obtain ⟨j0, hj0⟩ : ∃ j, col j ≠ col f0 := by
      by_contra hno
      push Not at hno
      obtain ⟨i, j, hij⟩ := h2
      exact hij ((hno i).trans (hno j).symm)
    obtain ⟨j1, hne, hj1⟩ := hc j0
    obtain ⟨b1, hb1⟩ := isLead j0 hj0
    obtain ⟨b2, hb2⟩ := isLead j1 (by rw [hj1]; exact hj0)
    have n1 : b ≠ b1 := fun e' => hj0 (by
      rw [← uniq l j0 (by rw [lead0 b l hl, lead0 b1 j0 hb1, e']), hcol])
    have n2 : b ≠ b2 := fun e' => hj0 (by
      rw [← hj1, ← uniq l j1 (by rw [lead0 b l hl, lead0 b2 j1 hb2, e']), hcol])
    have n3 : b1 ≠ b2 := fun e' => hne (uniq j1 j0 (by rw [lead0 b1 j0 hb1, lead0 b2 j1 hb2, e']))
    by_cases ho : Odd n
    · exact n1 (((base_odd ho).1 hl.1).trans ((base_odd ho).1 hb1.1).symm)
    · rcases (base_even ho).1 hl.1 with a | a <;> rcases (base_even ho).1 hb1.1 with a' | a' <;>
        rcases (base_even ho).1 hb2.1 with a'' | a'' <;>
        first
          | exact n1 (a.trans a'.symm)
          | exact n2 (a.trans a''.symm)
          | exact n3 (a'.trans a''.symm)
  set Ξ : ℝ := (x f0).2 + ((rk (palette col) (col f0) : ℝ) + 1 / 2) with hΞ
  have hrow : ∀ f, Foll n (x f).1 → (x f).2 = rowOf col Ξ f := by
    intro f hf
    unfold rowOf row
    rw [htwo f f0 hf hf0, hx2 f f0, hΞ]; ring
  have hgap : ∀ f, Foll n (x f).1 → gap col x Ξ f = 0 := fun f hf => by
    unfold gap; rw [← hrow f hf, sub_self]
  refine ⟨Ξ, .inr ⟨fun f hf => ⟨rfl, ?_, ?_⟩, fun f hf h' => absurd (hgap f hf) h',
    fun f hf h' => absurd (hgap f hf) h', fun f hf h' => ?_, fun b l hl => ?_, fun f hf h' => ?_⟩⟩
  · rw [hgap f hf, abs_zero]; norm_num
  · rw [hgap f hf, abs_zero]; norm_num
  · rw [hgap f hf] at h'; rcases h' with h' | h' <;> exact absurd h' (lt_irrefl _)
  · refine .inr (.inr (.inr ⟨fun f hf => ⟨hrow f hf, rfl⟩, .inr ⟨fun f hf => ?_, lead0 b l hl,
      lead0 b l hl, le_rfl, ?_⟩⟩))
    · rw [htwo f f0 hf hf0]; exact absent b l hl
    · rw [hx2 l f0, hΞ]
      have : (0 : ℝ) ≤ rk (palette col) (col f0) := Nat.cast_nonneg _
      linarith
  · rw [hgap f hf] at h'; rcases h' with h' | h' <;> exact absurd rfl h'

/-! ## The width of a frame -/

theorem cell_abs (hn : 5 ≤ n) {i : ℕ} (hi : i < n) {u : ℝ} (h : FCol n i (fold n u)) : |u| ≤ half n := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hi1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [abs_le, hh]
  by_cases ho : Odd n
  · rw [fold_odd ho] at h
    rcases h with ⟨hb, hw⟩ | ⟨-, e⟩
    · rw [(base_odd ho).1 hb] at hw
      unfold Wide at hw
      rw [ite_eq_left rfl, abs_le] at hw
      constructor <;> linarith [hw.1, hw.2]
    · rw [e, hh]; constructor <;> linarith
  · rcases fcol_even hn ho hi h with ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
      have a1' : (2 : ℝ) * i + 2 ≤ n := by exact_mod_cast (by omega : 2 * i + 2 ≤ n)
      constructor <;> linarith
    · have a0' : (n : ℝ) ≤ 2 * i := by exact_mod_cast a
      have a1' : (i : ℝ) + 2 ≤ n := by exact_mod_cast a1
      constructor <;> linarith

/-- The end columns belong to cells. -/
theorem end_cells (hn : 5 ≤ n) :
    (∃ i < n, FCol n i (fold n (-half n))) ∧ ∃ i < n, FCol n i (fold n (half n)) := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  by_cases ho : Odd n
  · rw [fold_odd ho, fold_odd ho]
    refine ⟨⟨0, by omega, .inr ⟨?_, by push_cast; ring⟩⟩, n - 1, by omega, .inr ⟨?_, ?_⟩⟩
    · rw [base_odd ho, hh]; push_cast; intro h; linarith
    · rw [base_odd ho, hh, Nat.cast_sub (by omega)]; push_cast; intro h; linarith
    · rw [hh, Nat.cast_sub (by omega)]; push_cast; ring
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    have hk' : (n : ℝ) = k + k := by exact_mod_cast hk
    have hp : 0 < half n := by rw [hh]; linarith
    have ef : fold n (half n) = 1 / 2 := by
      unfold fold
      rw [ite_eq_right ho, ite_eq_right (by rw [abs_of_pos hp, hh]; linarith),
        ite_eq_left (by rw [abs_of_pos hp, hh]; linarith), Real.sign_of_pos hp, hh]; ring
    rw [fold_neg, ef]
    refine ⟨⟨k - 1, by omega, .inr ⟨?_, ?_⟩⟩, k, by omega, .inr ⟨?_, ?_⟩⟩
    · rw [base_even ho, hh, Nat.cast_sub (by omega)]; push_cast; rintro (h | h) <;> linarith
    · rw [hh, Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [base_even ho, hh]; rintro (h | h) <;> linarith
    · rw [hh]; linarith

/-- A frame reaches exactly from `c - α half n` to `c + α half n`. -/
theorem frame_span {α c : ℝ} {p : Fin n → P} (hn : 5 ≤ n) (hF : IsFrame n α c (Finset.univ.image p)) :
    (∃ i, p i 0 = c - α * half n) ∧ (∃ i, p i 0 = c + α * half n) ∧
      ∀ i, c - α * half n ≤ p i 0 ∧ p i 0 ≤ c + α * half n := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hα := hF.1
  obtain ⟨e, he⟩ := frame_cells hn hF
  have at_ : ∀ v : ℝ, 1 < |v| → (∃ i < n, FCol n i (fold n v)) → ∃ i, p i 0 = c + α * v := by
    rintro v hv ⟨i, hi, hc⟩
    have h1 := he (e.symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply] at h1
    have := cell_exact hn hi h1 hc hv
    rw [div_eq_iff hα.ne'] at this
    exact ⟨_, by linarith⟩
  have h1 : 1 < |half n| := by rw [lt_abs]; left; rw [hh]; linarith
  refine ⟨?_, at_ _ h1 (end_cells hn).2, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := at_ (-half n) (by rwa [abs_neg]) (end_cells hn).1
    exact ⟨i, by rw [hi]; ring⟩
  · have := abs_le.1 (cell_abs hn (e i).isLt (he i))
    rw [le_div_iff₀ hα, div_le_iff₀ hα] at this
    constructor <;> nlinarith [this.1, this.2]

end clean

/-! ## The run up to the first frame -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- Being a frame depends on the abscissae only. -/
theorem isFrame_congr {n : ℕ} {α c : ℝ} {p q : Fin n → P} (h : ∀ i, p i 0 = q i 0)
    (hF : IsFrame n α c (Finset.univ.image p)) : IsFrame n α c (Finset.univ.image q) := by
  refine ⟨hF.1, fun i hi => ?_⟩
  obtain ⟨a, ha, hc⟩ := hF.2 i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨q j, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rwa [← h j]⟩

/-- Before the first row, robots of distinct starting columns stand on their starting columns. -/
theorem pre_home {n : ℕ} {S p g : Fin n → P} (h : Two.Pre S p g) (hs : ¬ SharedIn S) (i : Fin n) :
    p i 0 = S i 0 := by
  have hg : Two.flatten S g i 0 = S i 0 := by
    by_contra hne
    obtain ⟨j, hj, hlt⟩ := h.inv.top i hne
    exact hs ⟨j, i, fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hj⟩
  have hp := h.inv.target_home hg
  rwa [Two.Pre.fl0] at hp

variable (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)

include hr hn h2

/-- **A frame that is new is a level row.** -/
theorem enter_row {t : ℕ} {α c : ℝ} (h0 : ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt t)))
    (h1 : IsFrame w.1.n α c (Finset.univ.image (r.posAt (t + 1)))) :
    RowPhase (r.posAt (t + 1)) (aimAt r (t + 1)) := by
  cases phase_all hr hn h2 t with
  | framed α' c' h => exact absurd h.isFrame (h0 _ _)
  | early h _ _ =>
    exfalso
    rcases run_event hr (h.injective w.2.2.1) with ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ |
      ⟨i, z, σ, D, β, O, -, hp, -⟩
    · rw [hp] at h1; exact h0 _ _ h1
    · rw [hp] at h1
      have hm := h.move w.2.2.1 hq
      by_cases hs : SharedIn w.1.start
      · exact pre_not_frame hm hn w.2.2.1 hs _ _ h1
      · exact h0 α c (isFrame_congr (fun j => by rw [pre_home hm hs j, pre_home h hs j]) h1)
    · rw [hp] at h1; exact h0 _ _ h1
  | row L R k h _ =>
    rcases run_event hr (fun a b e => h.inj (congrArg (fun q : P => q 0) e)) with
      ⟨hp, -⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, -, hp, -⟩
    · rw [hp] at h1; exact absurd h1 (h0 _ _)
    · rw [hp, hg]; exact ⟨L, R, k, h.move hq⟩
    · rw [hp] at h1; exact absurd h1 (h0 _ _)

/-- All places and targets are within the height of the start of its width, up to the first frame. -/
theorem hull_until {X0 X1 H : ℝ} (hX : ∀ i, X0 ≤ w.1.start i 0 ∧ w.1.start i 0 ≤ X1)
    (hH : ∀ i j, |w.1.start i 1 - w.1.start j 1| ≤ H) :
    ∀ t, (∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s))) →
      ∀ i, (X0 - H ≤ r.posAt t i 0 ∧ r.posAt t i 0 ≤ X1 + H) ∧
        (X0 - H ≤ aimAt r t i 0 ∧ aimAt r t i 0 ≤ X1 + H) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH ⟨0, w.2.1⟩ ⟨0, w.2.1⟩)
  have mix : ∀ {a b β : ℝ}, 0 ≤ β → β ≤ 1 → (X0 - H ≤ a ∧ a ≤ X1 + H) → (X0 - H ≤ b ∧ b ≤ X1 + H) →
      X0 - H ≤ a + β * (b - a) ∧ a + β * (b - a) ≤ X1 + H := by
    intro a b β h0 h1 ha hb
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  intro t
  induction t with
  | zero =>
    intro _ i
    obtain ⟨e1, e2⟩ := run_start hr
    rw [e1, e2]
    have := hX i
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  | succ t ih =>
    intro hno
    have ih := ih fun s hs => hno s (by omega)
    have hf := hno t (by omega)
    -- the destination of a robot that looks
    have dest : ∀ i (σ : ℝ) (D : P) (O : Seen w.1.m), (σ = 1 ∨ σ = -1) →
        Two.ViewOf (r.posAt t) w.1.col i O → Step σ (r.posAt t i) O D → X0 - H ≤ D 0 ∧ D 0 ≤ X1 + H := by
      intro i σ D O hσ hv hD
      have own : D 0 = r.posAt t i 0 → X0 - H ≤ D 0 ∧ D 0 ≤ X1 + H := fun e => by rw [e]; exact (ih i).1
      cases phase_all hr hn h2 t with
      | framed α' c' h => exact absurd h.isFrame (hf _ _)
      | early h _ hrow =>
        by_cases hs : SharedIn (r.posAt t)
        · rcases hD with ⟨-, e⟩ | ⟨-, ⟨-, hD⟩ | ⟨hsh, -⟩⟩
          · exact own (by rw [e])
          · rcases hD with ⟨-, d1, hD⟩ | ⟨-, e⟩
            swap
            · exact own (by rw [e])
            rcases hD with ⟨hcl, q, hq, -, e⟩ | ⟨-, q, hq, -, -, e⟩
            · obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
              have h0 : r.posAt t i 0 = w.1.start i 0 := by
                have := (h.inv.home w.2.2.1 (Ne.symm hj)
                  (by rw [Two.Pre.fl0, Two.Pre.fl0]; exact (hcl _ hq).symm)).2
                rwa [Two.Pre.fl0] at this
              have e' : D 0 = w.1.start i 0 + σ * (w.1.start j 1 - w.1.start i 1) := by
                rw [← (h.shared hs j).1, ← (h.shared hs i).1, ← h0]; linarith
              have a := hX i
              have b := abs_le.1 (hH j i)
              rw [e']
              rcases hσ with rfl | rfl <;> constructor <;> linarith [b.1, b.2]
            · obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
              have := mix (β := 1 / 5) (by norm_num) (by norm_num) (ih i).1 (ih j).1
              rw [show D 0 = r.posAt t i 0 + 1 / 5 * (r.posAt t j 0 - r.posAt t i 0) by
                simp only at e; linarith]
              exact this
          · exact absurd (hv.shared.2 hs) hsh
        · have hx : Function.Injective fun i => r.posAt t i 0 := by
            intro a b hab
            by_contra hne
            exact hs ⟨a, b, hne, hab⟩
          rcases rule_cases hn hv h2 hx hD with ⟨hu, -⟩ | ⟨-, ⟨⟨α, c, hF⟩, -⟩ | ⟨-, d0, -⟩⟩
          · exact absurd hu.1 (hrow hx)
          · exact absurd hF.1 (hf α c)
          · exact own d0
      | row L R k h _ =>
        rcases rule_cases hn hv h2 h.inj hD with ⟨-, hD⟩ | ⟨hu, -⟩
        swap
        · exact absurd ⟨h.row, fun ⟨α, c, he⟩ => hf α c (equi_frame hn he)⟩ hu
        obtain ⟨-, a, ha, b, hb, hab, s, hs, hD0⟩ := hD
        rw [hv.pos_eq] at ha hb hab hs
        rcases hD0 with ⟨-, e⟩ | ⟨-, e⟩
        · exact own e
        obtain rfl := h.spot hn hab ha hb hs
        have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin w.1.n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
        have h1 : ((k (k.symm ⟨w.1.n - 1, by omega⟩) : Fin w.1.n) : ℕ) = w.1.n - 1 := by
          rw [Equiv.apply_symm_apply]
        have eL := (ih (k.symm ⟨0, by omega⟩)).1
        have eR := (ih (k.symm ⟨w.1.n - 1, by omega⟩)).1
        rw [h.left _ h0] at eL
        rw [h.right _ h1] at eR
        have hrn : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
        have hk1 : ((k i : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (k i).isLt
        have b0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) :=
          div_nonneg (Nat.cast_nonneg _) (by linarith)
        have b1 : ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        rw [e, show Two.place w.1.n L R (k i) = L + ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) * (R - L) by
          unfold Two.place; ring]
        exact mix b0 b1 eL eR
    have hinj : Function.Injective (r.posAt t) := by
      cases phase_all hr hn h2 t with
      | framed α' c' h => exact absurd h.isFrame (hf _ _)
      | early h _ _ => exact h.injective w.2.2.1
      | row L R k h _ => exact fun a b e => h.inj (congrArg (fun q : P => q 0) e)
    rcases run_event hr hinj with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, -, hp, hg, hv, -, hσ, b0, b1, hz, hD⟩
    · rw [hp, hg]; exact ih
    · rw [hp, hg]
      intro j
      refine ⟨?_, (ih j).2⟩
      by_cases hj : j = i
      · subst hj
        obtain ⟨β, b0, b1, e⟩ := Two.Pre.seg hq
        rw [Function.update_self, e 0]
        exact mix b0 b1 (ih j).1 (ih j).2
      · rw [Function.update_of_ne hj]; exact (ih j).1
    · rw [hp, hg]
      intro j
      refine ⟨(ih j).1, ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, hz 0]
        exact mix b0 b1 (ih j).1 (dest j σ D O hσ hv hD)
      · rw [Function.update_of_ne hj]; exact (ih j).2

/-- **The spacing of the first frame** is bounded by the size of the start. -/
theorem spacing_le {t : ℕ} {α c : ℝ}
    (h0 : ∀ s < t, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s)))
    (h1 : IsFrame w.1.n α c (Finset.univ.image (r.posAt t))) :
    2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 := by
  have b1 : ∀ k : Fin 2, ∀ i, w.1.start i k ≤ ⨆ i, w.1.start i k := fun k i =>
    le_ciSup (Set.finite_range fun i => w.1.start i k).bddAbove i
  have b2 : ∀ k : Fin 2, ∀ i, (⨅ i, w.1.start i k) ≤ w.1.start i k := fun k i =>
    ciInf_le (Set.finite_range fun i => w.1.start i k).bddBelow i
  have key := hull_until hr hn h2 (X0 := ⨅ i, w.1.start i 0) (X1 := ⨆ i, w.1.start i 0) (H := height w.1)
    (fun i => ⟨b2 0 i, b1 0 i⟩) (fun i j => by
      unfold height
      rw [abs_le]
      constructor <;> linarith [b1 1 i, b1 1 j, b2 1 i, b2 1 j]) t h0
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, -⟩ := frame_span hn h1
  have a := (key i).1.1
  have b := (key j).1.2
  unfold width
  linarith

/-! ## The level row -/

omit hn h2 in
/-- The target after a *Look*, with the minimum move. -/
theorem look_aim {t : ℕ} {i : Fin w.1.n} (hp : Function.Injective (r.posAt t)) (hl : r.Looks t i) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), NonRigidMove δ (r.posAt t i) D (aimAt r (t + 1) i) ∧
      Two.ViewOf (r.posAt t) w.1.col i O ∧ Step σ (r.posAt t i) O D := by
  have hF := hr.2.2.left t
  have e : aimAt r (t + 1) i = Two.stopBy program δ (r.adv t) (r.state t).seen i := by
    show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hl.1]
    simp [EState.run, hl.2, Two.aimBy]
  rw [show (r.state t).seen = fun j => (r.posAt t j, w.1.col j) from
    funext fun j => Prod.ext rfl (coloured_at hr t j).1] at e
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (r.posAt t j, w.1.col j)
  have hmv := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl (r.adv t) cfg i
    (program.dest w.1.m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look (r.adv t) cfg i)))
  rw [program_look δ (r.adv t) cfg i hF] at hmv
  refine ⟨_, _, _, ?_, Two.viewOf hp w.2.2.2 i,
    worldDest_spec (AxisMap.ofFrame ((r.adv t).frames i) (hF i)).hε (scene_of_world w.2 hp i)⟩
  rw [e]; exact hmv

omit hr hn h2 in
/-- A robot that completes its cycle is at its target. -/
theorem completes_aim {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) : r.posAt (t + 1) i = aimAt r t i := by
  obtain ⟨y, hy, h⟩ := pos_of_completes_moving (r := r) hi
  have e : aimAt r t i = y := by
    show Two.aimBy program (r.state t) i = y
    unfold Two.aimBy; rw [hy]
  rw [e]; exact h

/-- The frame invariant holds for ever. -/
theorem framed_from {s : ℕ} {α c : ℝ} (h : Framed α c (r.posAt s) (aimAt r s)) :
    ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := fun t ht => by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact framed_succ hr hn h2 ih

/-- A row stays a row, with the same equidistant places, until it is equidistant. -/
theorem row_until {s : ℕ} {L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (h : Two.OnRow (r.posAt s) (aimAt r s) L R k) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → Two.Uneven w.1.n (r.posAt u)) →
      Two.OnRow (r.posAt t) (aimAt r t) L R k := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hu
    have h := ih fun u h1 h3 => hu u h1 (by omega)
    rcases run_event hr (fun a b e => h.inj (congrArg (fun q : P => q 0) e)) with
      ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
    · rw [hp, hg]; exact h
    · rw [hp, hg]; exact h.move hq
    · rcases rule_cases hn hv h2 h.inj hD with ⟨-, hD⟩ | ⟨hno, -⟩
      · rw [hp, hg]; exact h.look hn hv h0 h1 hD hz
      · exact absurd (hu t ht (by omega)) hno

/-- One event on a row in a frame: no target gets farther from the equidistant place of its robot, and a robot
that looks aims at this place or `δ` closer to it. -/
theorem row_step {t : ℕ} {α c L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (hF : Framed α c (r.posAt t) (aimAt r t)) (hu : Two.Uneven w.1.n (r.posAt t))
    (h : Two.OnRow (r.posAt t) (aimAt r t) L R k) (h' : Two.OnRow (r.posAt (t + 1)) (aimAt r (t + 1)) L R k)
    (i : Fin w.1.n) :
    |aimAt r (t + 1) i 0 - Two.place w.1.n L R (k i)| ≤ |aimAt r t i 0 - Two.place w.1.n L R (k i)| ∧
      (r.Looks t i → aimAt r (t + 1) i 0 = Two.place w.1.n L R (k i) ∨
        |aimAt r (t + 1) i 0 - Two.place w.1.n L R (k i)| ≤
          |aimAt r t i 0 - Two.place w.1.n L R (k i)| - δ) := by
  have hinj : Function.Injective (r.posAt t) := fun a b e => h.inj (congrArg (fun q : P => q 0) e)
  constructor
  · rcases run_event hr hinj with ⟨-, hg⟩ | ⟨-, -, -, -, hg⟩ | ⟨j, z, -, -, -, -, hj, hp, hg, -⟩
    · rw [hg]
    · rw [hg]
    · by_cases hij : i = j
      · subst hij
        have hw := h'.way i
        rw [hp, ← hj] at hw
        rcases hw with ⟨a, b⟩ | ⟨a, b⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [hg, Function.update_of_ne hij]
  · intro hl
    obtain ⟨σ, D, O, hmv, hv, hD⟩ := look_aim hr hinj hl
    have hi : aimAt r t i = r.posAt t i := by
      show Two.aimBy program (r.state t) i = _
      unfold Two.aimBy; rw [hl.2]; rfl
    rcases rule_cases hn hv h2 h.inj hD with ⟨-, d1, a, ha, b, hb, hab, z, hz, hD0⟩ | ⟨hno, -⟩
    swap
    · exact absurd hu hno
    rw [hv.pos_eq] at ha hb hab hz
    obtain rfl := h.spot hn hab ha hb hz
    have d0 : D 0 = Two.place w.1.n L R (k i) := by
      rcases hD0 with ⟨⟨q, hq, hle⟩, -⟩ | ⟨-, e⟩
      swap
      · exact e
      exfalso
      obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
      obtain ⟨hα, e, he⟩ := hF
      have hpl := row_places hn hα (fun i => (he i).1) h i
      have hc := plane_between hn hα (z := r.posAt t j 0) (he i).1 hpl (by
        simp only at hle
        rcases le_total (r.posAt t i 0) (r.posAt t j 0) with a1 | a1 <;>
          rcases le_total (r.posAt t j 0) (Two.place w.1.n L R (k i)) with a2 | a2
        · exact .inl ⟨a1, a2⟩
        · rcases a1.eq_or_lt with a1 | a1
          · exact absurd (h.inj a1.symm) hj
          · rcases a2.eq_or_lt with a2 | a2
            · exact .inl ⟨a1.le, a2.symm.le⟩
            · nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 a2)]
        · rcases a1.eq_or_lt with a1 | a1
          · exact absurd (h.inj a1) hj
          · rcases a2.eq_or_lt with a2 | a2
            · exact .inr ⟨a2.symm.le, a1.le⟩
            · nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 a2)]
        · exact .inr ⟨a2, a1⟩)
      exact hj (e.injective (Fin.ext ((he j).1.index hn hc)))
    obtain ⟨β, b0, b1, hb'⟩ := Two.Pre.seg hmv.1
    rcases hmv.2 with e | hδ
    · left; rw [e, d0]
    · right
      rw [hi]
      have e1 := hb' 1
      rw [d1, sub_self, mul_zero, add_zero] at e1
      have hd : dist (r.posAt t i) (aimAt r (t + 1) i) = |r.posAt t i 0 - aimAt r (t + 1) i 0| := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, e1, dist_self, Real.dist_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hd] at hδ
      have e0 := hb' 0
      rw [d0] at e0
      generalize aimAt r (t + 1) i 0 = A at *
      generalize r.posAt t i 0 = B at *
      generalize Two.place w.1.n L R (k i) = G at *
      have f1 : A - G = (1 - β) * (B - G) := by rw [e0]; ring
      have f2 : B - A = β * (B - G) := by rw [e0]; ring
      rw [f1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
      rw [f2, abs_mul, abs_of_nonneg b0] at hδ
      linarith

omit hr hn h2 in
theorem epochs_earlier {s s' : ℕ} (hs : s' ≤ s) : ∀ {a T : ℕ}, r.EpochsBetween a s T → r.EpochsBetween a s' T
  | 0, _, h => hs.trans h
  | _ + 1, _, ⟨u, ⟨h1, h3⟩, h⟩ => ⟨u, ⟨hs.trans h1, fun i => by
      obtain ⟨a, b, x1, x2⟩ := h3 i
      exact ⟨a, b, hs.trans x1, x2⟩⟩, h⟩

/-- **A level row in a frame becomes equidistant**: `N + 1` epochs are enough if `N δ` is at least its width. -/
theorem row_reach {s T N : ℕ} {α c L R : ℝ} {k : Fin w.1.n ≃ Fin w.1.n}
    (hF : Framed α c (r.posAt s) (aimAt r s)) (h : Two.OnRow (r.posAt s) (aimAt r s) L R k)
    (hN : R - L ≤ N * δ) (hE : r.EpochsBetween (N + 1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Two.OnRow (r.posAt u) (aimAt r u) L R k ∧ ¬ Two.Uneven w.1.n (r.posAt u) := by
  have hrn : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hsT := epochs_le hE
  by_contra hno
  -- otherwise the row is uneven up to `T`
  have all : ∀ t, s ≤ t → t ≤ T → Two.OnRow (r.posAt t) (aimAt r t) L R k ∧ Two.Uneven w.1.n (r.posAt t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro h1 h3
      have ho := row_until hr hn h2 h t h1 fun u a b => (ih u b a (by omega)).2
      refine ⟨ho, ?_⟩
      by_contra hu
      exact hno ⟨t, h1, h3, ho, hu⟩
  have hFr := framed_from hr hn h2 hF
  set π : Fin w.1.n → ℝ := fun i => Two.place w.1.n L R (k i) with hπ
  have step : ∀ t, s ≤ t → t < T → ∀ i, |aimAt r (t + 1) i 0 - π i| ≤ |aimAt r t i 0 - π i| ∧
      (r.Looks t i → aimAt r (t + 1) i 0 = π i ∨ |aimAt r (t + 1) i 0 - π i| ≤ |aimAt r t i 0 - π i| - δ) :=
    fun t a b i => row_step hr hn h2 (hFr t a) (all t a b.le).2 (all t a b.le).1 (all (t + 1) (by omega) b).1 i
  have mono : ∀ a b, s ≤ a → a ≤ b → b ≤ T → ∀ i, |aimAt r b i 0 - π i| ≤ |aimAt r a i 0 - π i| := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ => le_rfl
    | succ b hb ih => exact fun hT i => ((step b (by omega) (by omega) i).1).trans (ih (by omega) i)
  have drop : ∀ m a b (B : ℝ), s ≤ a → b ≤ T → (∀ i, |aimAt r a i 0 - π i| ≤ B) → r.EpochsBetween m a b →
      ∀ i, |aimAt r b i 0 - π i| ≤ max 0 (B - m * δ) := by
    intro m
    induction m with
    | zero =>
      intro a b B ha hb hB hE i
      refine ((mono a b ha hE hb i).trans (hB i)).trans ?_
      rw [Nat.cast_zero, zero_mul, sub_zero]; exact le_max_right _ _
    | succ m ih =>
      rintro a b B ha hb hB ⟨u, he, hE⟩ i
      have hub := epochs_le hE
      have one : ∀ i, |aimAt r u i 0 - π i| ≤ max 0 (B - δ) := by
        intro i
        obtain ⟨y, z, a1, a2, a3, a4, -⟩ := he.2 i
        refine (mono (y + 1) u (by omega) (by omega) (by omega) i).trans ?_
        have hy := (mono a y ha a1 (by omega) i).trans (hB i)
        rcases (step y (by omega) (by omega) i).2 a4 with e | e
        · rw [e, sub_self, abs_zero]; exact le_max_left _ _
        · exact (e.trans (by linarith)).trans (le_max_right _ _)
      refine (ih u b _ (ha.trans he.1) hb one hE i).trans ?_
      push_cast
      rcases le_total 0 (B - δ) with hB' | hB'
      · rw [max_eq_right hB']
        exact max_le_max le_rfl (by linarith)
      · rw [max_eq_left hB']
        by_cases hδ : 0 ≤ δ
        · refine max_le (le_max_left _ _) ((?_ : _ ≤ (0 : ℝ)).trans (le_max_left _ _))
          have : (0 : ℝ) ≤ m * δ := mul_nonneg (Nat.cast_nonneg _) hδ
          linarith
        · exfalso
          have := (abs_nonneg _).trans (hB i)
          linarith
  obtain ⟨v, hv, ⟨u, he, huT⟩⟩ := epochs_add N hE
  have huT : u ≤ T := huT
  have hsv := epochs_le hv
  have hvu := he.1
  have start : ∀ i, |aimAt r s i 0 - π i| ≤ R - L := by
    intro i
    have h1 := h.ends hn i
    have hk1 : ((k i : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (k i).isLt
    have b0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) (by linarith)
    have b1 : ((k i : ℕ) : ℝ) / ((w.1.n : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hlt := h.lt
    have p0 : L ≤ π i := by show L ≤ L + _; nlinarith
    have p1 : π i ≤ R := by show L + _ ≤ R; nlinarith
    rw [abs_le]
    rcases h.way i with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> simp only [hπ] at * <;> linarith [h1.1, h1.2]
  have zero : ∀ t, v ≤ t → t ≤ T → ∀ i, aimAt r t i 0 = π i := by
    intro t h1 h3 i
    have a := (mono v t hsv h1 h3 i).trans (drop N s v _ le_rfl (by omega) start hv i)
    rw [max_eq_left (by linarith)] at a
    exact sub_eq_zero.1 (abs_nonpos_iff.1 a)
  have there : ∀ i, r.posAt T i 0 = π i := by
    intro i
    obtain ⟨y, z, a1, a2, a3, -, a5⟩ := he.2 i
    have key : ∀ t ≥ z + 1, t ≤ T → r.posAt t i 0 = π i := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [completes_aim a5]; exact zero z (by omega) (by omega) i
      | succ t ht ih =>
        intro hT
        have ih := ih (by omega)
        have hro := (all t (by omega) (by omega)).1
        rcases run_event hr (fun a b e => hro.inj (congrArg (fun q : P => q 0) e)) with
          ⟨hp, -⟩ | ⟨j, q, hq, hp, -⟩ | ⟨j, z, -, -, -, -, -, hp, -⟩
        · rw [hp]; exact ih
        · rw [hp]
          by_cases hj : i = j
          · subst hj
            obtain ⟨β, -, -, e⟩ := Two.Pre.seg hq
            rw [Function.update_self, e 0, ih, zero t (by omega) (by omega) i]; ring
          · rw [Function.update_of_ne hj]; exact ih
        · rw [hp]; exact ih
    exact key T (by omega) le_rfl
  refine (all T hsT le_rfl).2.2 ⟨(R - L) / ((w.1.n : ℝ) - 1), (L + R) / 2, ?_, fun i hi => ?_⟩
  · exact div_pos (sub_pos.2 h.lt) (by linarith)
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (k.symm ⟨i, hi⟩)), ?_⟩
    rw [there]
    simp only [hπ, Equiv.apply_symm_apply]
    have h1 : (w.1.n : ℝ) - 1 ≠ 0 := by linarith
    have h3 : R - L ≠ 0 := (sub_pos.2 h.lt).ne'
    unfold Two.place half
    field_simp
    ring

/-- **From a level row in a frame to a clean state** in `3 epochs` epochs, if the frame is not wider than the start
allows (`spacing_le`). -/
theorem row_clean (hδ : 0 < δ) {s T : ℕ} {α c : ℝ} (hF : Framed α c (r.posAt s) (aimAt r s))
    (h : RowPhase (r.posAt s) (aimAt r s)) (hα : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hE : r.EpochsBetween (3 * epochs δ w.1) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  obtain ⟨L, R, k, h⟩ := h
  have h0 : ((k (k.symm ⟨0, by omega⟩) : Fin w.1.n) : ℕ) = 0 := by rw [Equiv.apply_symm_apply]
  have h1 : ((k (k.symm ⟨w.1.n - 1, by omega⟩) : Fin w.1.n) : ℕ) = w.1.n - 1 := by rw [Equiv.apply_symm_apply]
  have hsp := (frame_span hn hF.isFrame).2.2
  have eL := (hsp (k.symm ⟨0, by omega⟩)).1
  have eR := (hsp (k.symm ⟨w.1.n - 1, by omega⟩)).2
  rw [h.left _ h0] at eL
  rw [h.right _ h1] at eR
  set N := ⌈width w.1 / δ⌉₊ + 2 * ⌈height w.1 / δ⌉₊ with hN
  have hle : R - L ≤ N * δ := by
    have a1 := Nat.le_ceil (width w.1 / δ)
    have a2 := Nat.le_ceil (height w.1 / δ)
    rw [div_le_iff₀ hδ] at a1 a2
    rw [hN]; push_cast
    linarith
  have hn1 := n_le_epochs hδ w
  have hb : N + 1 ≤ 3 * epochs δ w.1 := by
    have : ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ ≤ epochs δ w.1 := by
      unfold epochs; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨u, a1, a2, a3, a4⟩ := row_reach hr hn h2 hF h hle (epochs_fewer hE hb)
  refine ⟨u, a1, a2, ?_⟩
  have he : ∃ α c, Equi w.1.n α c (Finset.univ.image (r.posAt u)) := by
    by_contra hne; exact a4 ⟨a3.row, hne⟩
  obtain ⟨α', c', he⟩ := he
  obtain ⟨rfl, rfl⟩ := frame_same hn (framed_from hr hn h2 hF u a1).isFrame (equi_frame hn he)
  exact clean_of_row hn h2 w.2.2.2 a3 he

end runs

/-! ## The three statements and the assembly -/

/-- **Every event keeps a clean state clean.**  Proved: `clean_keeps` in `Async/ThreeKeep.lean`. -/
def CleanKeeps : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ α c t, Clean α c (r.posAt t) (aimAt r t) w.1.col →
    Clean α c (r.posAt (t + 1)) (aimAt r (t + 1)) w.1.col

/-- STATED ONLY, not proved and not refuted: **from a start that is a frame** the run comes to a clean state or a level row, or a break
begins. -/
def StartLeads : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) 0 T → ∃ u ≤ T,
    (Clean α c (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u)) ∨
      Breaking α c (r.posAt u)

/-- **REFUTED** (`not_break_ends` in `Async/ThreeBreakRefuted.lean`): **a break ends**, in a run from a start that is
a frame: the run comes to a clean state or a level row. -/
def BreakEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
  EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ s, Breaking α c (r.posAt s) → ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧
    (Clean α c (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u))

/-- `P5_settle` from the three statements.  **Vacuous**: the hypothesis `BreakEnds` is refuted (`not_break_ends` in
`Async/ThreeBreakRefuted.lean`), and so is the conclusion (`not_P5_settle`). -/
theorem settle_of (hk : CleanKeeps) (ha : StartLeads) (hb : BreakEnds) : P5_settle := by
  obtain ⟨C₁, ha⟩ := ha
  obtain ⟨C₂, hb⟩ := hb
  refine ⟨C₁ + (C₂ + 3), fun δ hδ w hn h2 r hr s α c hF T hE t ht => ?_⟩
  -- the first frame
  have hex : ∃ t, ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) := ⟨s, α, c, hF s le_rfl⟩
  set t₀ := Nat.find hex with ht₀
  obtain ⟨α', c', hF₀⟩ := Nat.find_spec hex
  have hmin : ∀ u < t₀, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt u)) :=
    fun u hu α c h => Nat.find_min hex hu ⟨α, c, h⟩
  have hts : t₀ ≤ s := Nat.find_min' hex ⟨α, c, hF s le_rfl⟩
  have hfr₀ := p2_enter δ hδ w r hr hn h2 α' c' t₀ hF₀
  have hfr := framed_from hr hn h2 hfr₀
  obtain ⟨rfl, rfl⟩ := frame_same hn (hF s le_rfl) (hfr s hts).isFrame
  have hα := spacing_le hr hn h2 hmin hF₀
  -- it is enough to reach a clean state
  suffices h : ∃ u ≤ T, Clean α' c' (r.posAt u) (aimAt r u) w.1.col by
    obtain ⟨u, hu, h⟩ := h
    have : ∀ v ≥ u, Clean α' c' (r.posAt v) (aimAt r v) w.1.col := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => exact h
      | succ v _ ih => exact hk δ hδ w r hr hn h2 α' c' v ih
    exact (this t (by omega)).isGrid
  have hE := epochs_earlier hts hE
  rw [add_mul, add_mul] at hE
  obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
  obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
  have fin : ∀ u, t₀ ≤ u → u ≤ T₂ →
      (Clean α' c' (r.posAt u) (aimAt r u) w.1.col ∨ RowPhase (r.posAt u) (aimAt r u)) →
      ∃ u ≤ T, Clean α' c' (r.posAt u) (aimAt r u) w.1.col := by
    rintro u h1 h3 (h | h)
    · exact ⟨u, h3.trans (epochs_le e₃), h⟩
    · obtain ⟨v, -, hv, h⟩ := row_clean hr hn h2 hδ (hfr u h1) h hα (epochs_earlier h3 e₃)
      exact ⟨v, hv, h⟩
  have l₁ := epochs_le e₁
  have l₂ := epochs_le e₂
  rcases Nat.eq_zero_or_pos t₀ with h0 | h0
  · -- the start is a frame
    have hs : IsFrame w.1.n α' c' (Finset.univ.image w.1.start) := by
      rw [← (run_start hr).1, ← h0]; exact hF₀
    obtain ⟨u, hu, h | h⟩ := ha δ hδ w hn h2 r hr α' c' hs T₁ (epochs_earlier (Nat.zero_le _) e₁)
    · exact fin u (by omega) (by omega) h
    · obtain ⟨v, h1, h3, h⟩ := hb δ hδ w hn h2 r hr α' c' hs u h T₂ (epochs_earlier hu e₂)
      exact fin v (by omega) h3 h
  · -- the frame is entered on a level row
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h1 := enter_row hr hn h2 (t := d) (α := α') (c := c') (hmin d (by omega)) (by
      have := hF₀; rw [← ht₀, hd] at this; exact this)
    exact fin t₀ le_rfl (by omega) (.inr (by rw [hd]; exact h1))

end

end MobilityMatters.Survey.Separation.Async.Revised.Three
