module

public import MobilityMatters.Survey.Separation.Async.SevenNoWrongAfter

@[expose] public section

/-!
# Seventh revision for `separation/async`: a foreign rank at rest is followed by right signals only.  Even `n ≥ 8`, two colours

Hub task 7349, which continues 7342 (`Async/SevenNoWrongAfter.lean`, items 1 and 2 of its list).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST
SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one:
nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey row is booked.

**`NoClose` is NEITHER PROVED NOR REFUTED; it stays OPEN.**
**Item (1) of the task: "no old signal move is pending" is not enough.**  Two exact runs from planted starts have no signal move pending at the foreign rank
and a wrong signal after it (section "Search"; they are not Lean theorems); in both a leader is on an old leg.  Proved, under `Field`: if at the
foreign rank **every other follower rests and no leader is on its way out**, then all signals are right until the next foreign rank, however long this takes.
Items (2) and (3), the old move of the closest mute follower and `NoClose`, were not attempted.

| source | Lean (`SevenNoClose.`) | status |
|---|---|---|
| ours: a foreign rank, all other followers at rest, no leader on its way out | `Alone` | DEFINITION |
| ours, item (1) in part: after it no signal is wrong before the next foreign rank | `right_after` | PROVED (CONDITIONAL: `Field`, two colours) |
| ours: before the first view nobody else gets a target; the first view is a service, all followers are on one height | `Alone.start`, `before_next` | PROVED (CONDITIONAL: `Field`, two colours; own ranks) |
| ours: one service under `X`, follower by follower and leg by leg | `Served`, `Leg`, `Serving` | DEFINITIONS |
| ours: every view and every signal in it is read under `X`, and the signal is right | `serve_level`, `lead_look`, `signal_right` | PROVED (CONDITIONAL: `Field`, `Serving`; the first two also two colours, `i` alone in its colour) |
| ours: it goes on until a last signal, which finds everybody on the rows under `X` | `serving_next`, `last_rowed` | PROVED (CONDITIONAL: the same; own ranks) |
| ours: then no leader leaves its base column | `Rowed`, `rowed_next` | DEFINITION, PROVED (CONDITIONAL: `Field`, two colours; own ranks) |
| ours: a close pair has an old move pending at its foreign rank | `Pending`, `close_needs` | DEFINITION, PROVED (CONDITIONAL: `Field`, two colours) |
| ours: late no close pair starts with an old move pending | `NoPendingClose` | **OPEN**, STATED ONLY |
| ours: this says the same as `SevenNoWrongAfter.NoClose` | `noClose_iff_pending` | PROVED; an equivalence of open statements, it proves none of them |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no homecoming,
every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside` (`SevenSeen.lean`) on the
stretch.  That these two hold late is not proved; they are premises inside `Late`.  "Two colours" is `(palette w.1.col).card ≤ 2`.  "Own ranks" says that
every last signal obeyed at this time is read under the own rank (`OwnRank`); `right_after` gets it from "no foreign rank after `v`" (`¬ Foreign`).  A signal
is *wrong* (`WrongAt`) if it is no `RightSignal` of the leader of its half.  A leader is *on its way out* if it is on its base column and its target is not.

## Why

The level of a follower is its height plus its rank plus `1/2`.  Let `i` read `Ξ` under a foreign rank at the time `v`.

1. **Before the first view** (`before_next`).  All others are within `1/4` of the level `Ξ`, `i` is `3/4` or more away.  An own rank needs all followers near one
   level, so nobody gets a new target.  The leaders are on their base columns, so there is no other signal.
2. **The first view** cannot be a final phase, for the same reason.  It is a service under some `X`, with all leaders on their base columns.  Then all
   followers are on the one height `X`, and `i` is the only one of its colour.
3. **One service** (`serving_next`).  Each follower rests on `X` or on its row, or it was called and its leader stays at its signal point; only `i` may drift, within
   `1/4` of `X`.  Each half has two followers besides `i`; they fix the level that is read (`half_level`).  So a leader reads `X` at each view (or sees a
   final phase from its base column and stays there), and a signal is read under `X`.  A ray under `X` meets a signal point under `X` only at its end, so the leader is there to stay.
4. **The next last signal** finds all leaders on their base columns, so no follower is on its way from a signal; the own rank fixes all on their rows under
   `X` (`last_rowed`).  From then on the mute followers never move, all others stay within `1/4` of their rows, and no leader has anybody to call (`rowed_next`).

## Search: evidence, not a proof

Run and posted before the proof.  Exact arithmetic (integer vectors over a cyclotomic basis, no tolerance), the literal rules, two colours, `n = 8`, columns
`1, …, 6` from the left base `b`.  Both runs start **planted**.

* **Run A.**  Followers of the colours `1, 2, 2, 2, 2, 2`, both leaders `1`; level `3/2`.  Robots `1` and `3` rest at `0`, the others at `-1`, the leaders at `(b, 3/2)` and
  `(b', 3/2)`.  Everybody rests but the left leader, whose old target is the signal point of robot `3` for the rank `1`.  Robot `3` obeys a last signal under the rank `1`
  (its own is `2`) with the target `1/4`; then the leader arrives and robot `3` obeys its signal, for the rank `1`: wrong.  No leader looks in between; at the end
  neither leader would have a sound view.
* **Run B**, with services in view at the end.  Followers `1, 1, 2, 2, 2, 2`, both leaders `1`; heights `-1/4` (on its way to `0`), `0`, `1/4`, `-1`, `-1`, `-1`.  The left leader
  is at `(b, X)` with an old leg on the ray of the angle `jπ/16`, `X = 3/2 - (sin (6π/16) - tan (jπ/16) cos (6π/16)) / 3`, `j = 1, …, 5`; the right one goes from
  `(b', 0)` to `(b', 3/2)`.  Robot `3` obeys a last signal under the rank `1`, with the target `0`; the left leader crosses the signal point of robot `3` under `3/2`, not
  `X`, and robot `3` obeys: wrong.
* **Random search**, about 13 CPU-minutes, with stops where rays of two levels meet, `n = 8` and `10`.  Foreign ranks with all others at rest and no leader on its way
  out: 2713 from planted starts and 112 from **idle starts** (place = target), no wrong signal before the next foreign rank.  With a leader on its way out
  and all others at rest: 1885 planted, a wrong signal after 3 of them; 11 idle, none.  With a last-signal move pending: 195, none.  All foreign ranks are in epoch `0`; runs have up
  to 25 epochs.
* **Control**: the homecoming of task 7160 is found by the same binary, `n = 6` (176 times) and `n = 8` (78 times).

**Limits**: random and not exhaustive; an absence is no proof.  The idle starts show runs of the program with `Alone`; there is no Lean instance here.

## What is left (a flat list)

1. `NoPendingClose`, the same as `NoClose`: late close pairs with an old move pending at the foreign rank.  Three cases: a signal move of another follower (the exact run of
   `SevenNoWrongAfter.lean`), a leader on its way out (runs A and B), only a move from a last signal (no wrong signal was found).
2. In the second case, late in a stretch, the leg comes from a view in the stretch, not from a planted target.  Runs A and B say nothing about this.
3. The old move of the closest mute follower of a half (item 2 of the task), which `SevenNoWrongAfter.farther_high` leaves out.
4. `Seen` and `Inside` late in a run.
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

namespace SevenNoClose

open SevenSpan (plc tgt)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (way_rest)
open SevenSeenService
open SevenLateSignals (last_look gate_both half_three obeyed_of LeadReads RightSignal Reads)
open SevenHeldSignals (Field field_of sigA_ne)
open SevenHeldService (way_on foll_at abs_at tgt_col look_view point_off below_ge inner_of half_or)
open SevenLateClear (OwnRank mix_on)
open SevenEarlySignals (Foreign)
open SevenForeignRanks (Mute reads_own la)
open SevenForeignChain (two_more under Under)
open SevenStillSignals (lv)
open SevenSameHalf (reads_off)
open SevenOwnTwo (WrongAt Late Late.step)
open SevenNoWrongAfter (Close NoClose)

/-! ## Numbers -/

section numbers

variable {N : ℕ} {H : Finset (Fin N)} {a d ρ κ y : Fin N → ℝ} {X Z σ s p v : ℝ} {i g₀ g₁ : Fin N}

/-- **One half has one level.**  The leader is on a ray under `X` and on a ray under `Z`; every follower of the half but `i` is on `X` or on its row
under `X`, or the leader is at its signal point under `X`; and all are seen as in a service under `Z`.  Then `Z = X`. -/
theorem half_level (G : Geo H a d ρ κ) (h3 : 3 ≤ H.card) (m₀ : g₀ ∈ H) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (o₀ : On (a g₀) (d g₀) X σ p v)
    (m₁ : g₁ ∈ H) (t0 : 0 ≤ s) (t1 : s ≤ 1) (o₁ : On (a g₁) (d g₁) Z s p v)
    (st : ∀ g ∈ H, g ≠ i → y g = X ∨ y g = X - ρ g ∨ On (a g) (d g) X 1 p v)
    (seen : ∀ g ∈ H, Seen1 (a g) (d g) (ρ g) Z (y g) p v) : Z = X := by
  by_contra hne
  obtain ⟨b1, b2⟩ := G.band m₀ s0 s1 o₀
  obtain ⟨b3, b4⟩ := G.band m₁ t0 t1 o₁
  have key : ∀ g ∈ H, g ≠ i → On (a g) (d g) X 1 p v ∨ On (a g) (d g) Z 1 p v := fun g hg hgi => by
    have r := G.row g hg
    rcases st g hg hgi with h | h | h
    · rcases seen g hg with h' | h' | ⟨-, -, h'⟩
      · exact absurd (h'.symm.trans h) hne
      · exfalso; linarith
      · exact .inr h'
    · rcases seen g hg with h' | h' | ⟨-, -, h'⟩
      · exfalso; linarith
      · exact absurd (by linarith) hne
      · exact .inr h'
    · exact .inl h
  obtain ⟨g, hg, g', hg', hgg⟩ := Finset.one_lt_card.1 (show 1 < (H.erase i).card by
    have := Finset.pred_card_le_card_erase (s := H) (a := i); omega)
  obtain ⟨gi, hg⟩ := Finset.mem_erase.1 hg
  obtain ⟨gi', hg'⟩ := Finset.mem_erase.1 hg'
  have same : ∀ {W g g'}, g ∈ H → g' ∈ H → On (a g) (d g) W 1 p v → On (a g') (d g') W 1 p v → g = g' := fun h h' o o' =>
    (G.ray h h' one_pos zero_le_one o o').2
  have two : ∀ {g g'}, g ∈ H → g' ∈ H → On (a g) (d g) X 1 p v → On (a g') (d g') Z 1 p v → False := fun h h' o o' =>
    hne (G.at_point h o (G.pos _ h') (G.norm _ h') (by rw [o'.1, one_mul]) (by rw [o'.2, one_mul]))
  rcases key g hg gi with h | h <;> rcases key g' hg' gi' with h' | h'
  · exact hgg (same hg hg' h h')
  · exact two hg hg' h h'
  · exact two hg' hg h' h
  · exact hgg (same hg hg' h h')

/-- **All leaders are on their base columns**: `i` and another follower `g`, of different colours, are good under `Z`.  Then `Z = X`. -/
theorem flat_level {x y ρ ρ' : ℝ} (h1 : ρ = 3 / 2 ∨ ρ = 5 / 2) (h2 : ρ' = 3 / 2 ∨ ρ' = 5 / 2) (hne : ρ ≠ ρ') (hg : y = X ∨ y = X - ρ)
    (hi : (x = X ∨ x = X - ρ') ∨ |x - X| ≤ 1 / 4) (zg : y = Z ∨ y = Z - ρ) (zi : x = Z ∨ x = Z - ρ') : Z = X := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first
    | exact absurd rfl hne
    | (rcases hg with h | h <;> rcases zg with h' | h' <;> rcases hi with (k | k) | k <;> rcases zi with k' | k' <;> first
        | linarith
        | (exfalso; linarith [(abs_le.1 k).1, (abs_le.1 k).2]))

/-- **Two followers of different colours near the rows of one level `Z`** are exactly on their rows under `X`. -/
theorem row_level {x y ρ ρ' : ℝ} (h1 : ρ = 3 / 2 ∨ ρ = 5 / 2) (h2 : ρ' = 3 / 2 ∨ ρ' = 5 / 2) (hne : ρ ≠ ρ') (hy : y = X ∨ y = X - ρ)
    (hx : (x = X ∨ x = X - ρ') ∨ |x - X| ≤ 1 / 4) (a1 : |y + ρ - Z| ≤ 1 / 4) (a2 : |x + ρ' - Z| ≤ 1 / 4) : y = X - ρ ∧ x = X - ρ' := by
  obtain ⟨a1, a1'⟩ := abs_le.1 a1
  obtain ⟨a2, a2'⟩ := abs_le.1 a2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first
    | exact absurd rfl hne
    | (rcases hy with hy | hy <;> rcases hx with (hx | hx) | hx <;> first
        | exact ⟨hy, hx⟩
        | (exfalso; linarith)
        | (exfalso; linarith [(abs_le.1 hx).1, (abs_le.1 hx).2]))

/-- Near `m`, twice, gives near `m` between. -/
theorem mix_near {x z m β q : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hx : |x - m| ≤ q) (hz : |z - m| ≤ q) : |x + β * (z - x) - m| ≤ q := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 hz.1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hx.1),
    mul_nonneg b0 (sub_nonneg.2 hz.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hx.2)]

end numbers

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' X Ξ : ℝ} {l l' i j g : Fin w.1.n} {s v k t T : ℕ}

/-- With two colours a row is `3/2` or `5/2` below the level. -/
theorem below_two (hK : (palette w.1.col).card ≤ 2) (g : Fin w.1.n) : below w.1.col g = 3 / 2 ∨ below w.1.col g = 5 / 2 := by
  have h1 := rk_pos (mem_palette w.1.col g)
  have h2 := (rk_le (palette w.1.col) (w.1.col g)).trans hK
  unfold below
  rcases (show rk (palette w.1.col) (w.1.col g) = 1 ∨ rk (palette w.1.col) (w.1.col g) = 2 by omega) with h | h <;> rw [h] <;> norm_num

/-- Signal points depend on the columns only. -/
theorem sig_same (F : Field r α c e b b' l l' s T) {k k' : ℕ} (h1 : s ≤ k) (h2 : k ≤ T) (h1' : s ≤ k') (h2' : k' ≤ T)
    (hg : Foll w.1.n (plc r α c k g).1) (β : ℝ) :
    sigA w.1.col (plc r α c k') β g = sigA w.1.col (plc r α c k) β g ∧ sigD w.1.col (plc r α c k') β g = sigD w.1.col (plc r α c k) β g := by
  unfold sigA sigD
  rw [(F.team h1 h2).same_signal (F.team h1' h2') hg]
  exact ⟨rfl, rfl⟩

/-! ## One service under `X`, follower by follower and leg by leg -/

/-- **The follower `g` in a service under `X`**, columns as at the time `v`: it rests on `X` or on its row; or it is `i` and drifts within `1/4` of `X`;
or it was called, and the leader of its half stays at its signal point. -/
def Served (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (i : Fin w.1.n) (X : ℝ) (k : ℕ) (g : Fin w.1.n) : Prop :=
  (tgt r α c k g = plc r α c k g ∧ ((plc r α c k g).2 = X ∨ (plc r α c k g).2 = X - below w.1.col g)) ∨
  (g = i ∧ |(plc r α c k g).2 - X| ≤ 1 / 4 ∧ |(tgt r α c k g).2 - X| ≤ 1 / 4) ∨
  ∃ β p, Leads (plc r α c k) β p ∧ Own β (plc r α c v g).1 ∧ plc r α c k p = signalFor w.1.col (plc r α c v) β X g ∧
    tgt r α c k p = plc r α c k p ∧ X - below w.1.col g ≤ (tgt r α c k g).2 ∧ (tgt r α c k g).2 ≤ (plc r α c k g).2 ∧ (plc r α c k g).2 ≤ X

/-- **The leg of the leader `p` in a service under `X`**: it is on the ray to the signal point of `g₀` under `X`, place and target; outwards only if
`g₀` is not on its row, inwards only if it is; and it read `X` at its last *Look*. -/
def Leg (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (X : ℝ) (k : ℕ) (β : ℝ) (p : Fin w.1.n) : Prop :=
  ∃ g₀ ∈ halfOf (plc r α c v) β, ∃ σ σ' : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ σ' ∧ σ' ≤ 1 ∧
    On (sigA w.1.col (plc r α c v) β g₀) (sigD w.1.col (plc r α c v) β g₀) X σ ((plc r α c k p).1 - β) (plc r α c k p).2 ∧
    On (sigA w.1.col (plc r α c v) β g₀) (sigD w.1.col (plc r α c v) β g₀) X σ' ((tgt r α c k p).1 - β) (tgt r α c k p).2 ∧
    (σ < σ' → (plc r α c k g₀).2 ≠ X - below w.1.col g₀) ∧ (σ' < σ → (plc r α c k g₀).2 = X - below w.1.col g₀) ∧
    ∃ a, a < k ∧ r.Looks a p ∧ (∀ j, a < j → j < k → ¬ r.Looks j p) ∧ LeadReads w.1.col (plc r α c a) p X

/-- The leader `p` is on its base column, place and target. -/
def Home (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k : ℕ) (β : ℝ) (p : Fin w.1.n) : Prop :=
  (plc r α c k p).1 = β ∧ (tgt r α c k p).1 = β

/-- **One service under `X`** at the time `k`, for the whole team. -/
structure Serving (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (i : Fin w.1.n) (X : ℝ) (k : ℕ) : Prop where
  foll : ∀ g, Foll w.1.n (plc r α c v g).1 → Served r α c v i X k g
  lead : ∀ β p, Leads (plc r α c k) β p → Home r α c k β p ∨ Leg r α c v X k β p

/-- **All followers are near their rows under `X`** at the time `k`, the mute ones exactly on them and at rest, and all leaders are on their base
columns, place and target. -/
structure Rowed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (X : ℝ) (k : ℕ) : Prop where
  foll : ∀ g, Foll w.1.n (plc r α c k g).1 → |lv r α c k g - X| ≤ 1 / 4 ∧ |la r α c k g - X| ≤ 1 / 4
  mute : ∀ g, Mute w.1.col (plc r α c k) g → lv r α c k g = X ∧ la r α c k g = X
  lead : ∀ β p, Leads (plc r α c k) β p → Home r α c k β p

/-- A leader at a signal point is off its base column. -/
theorem point_not (F : Field r α c e b b' l l' s T) (h1 : s ≤ v) (h2 : v ≤ T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c k) β p)
    (hg : Foll w.1.n (plc r α c v g).1) (ho : Own β (plc r α c v g).1) (h : plc r α c k p = signalFor w.1.col (plc r α c v) β X g) :
    (plc r α c k p).1 ≠ β := by
  rw [h]; exact point_off (F.team h1 h2) hp.1 hg ho

/-- One leader per base. -/
theorem lead_eq (F : Field r α c e b b' l l' s T) {β : ℝ} {p p' : Fin w.1.n} (hp : Leads (plc r α c k) β p)
    (hp' : Leads (plc r α c k) β p') : p = p' := by
  have ne := F.duo.ne
  rcases F.duo.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases F.duo.third hp' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2, h4]
  · exact absurd (h1.symm.trans h3) ne
  · exact absurd (h3.symm.trans h1) ne
  · rw [h2, h4]

/-- A leader is a leader at all times. -/
theorem lead_at (F : Field r α c e b b' l l' s T) (k' : ℕ) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c k) β p) :
    Leads (plc r α c k') β p := by
  rcases F.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact F.duo.lead k'
  · exact F.duo.lead' k'

/-- What a follower of the half of `β` does, seen from its own leader. -/
theorem Served.half (F : Field r α c e b b' l l' s T) (h1 : s ≤ v) (h2 : v ≤ T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c k) β p)
    (hg : g ∈ halfOf (plc r α c v) β) (S : Served r α c v i X k g) (hgi : g ≠ i) :
    (plc r α c k g).2 = X ∨ (plc r α c k g).2 = X - below w.1.col g ∨
      On (sigA w.1.col (plc r α c v) β g) (sigD w.1.col (plc r α c v) β g) X 1 ((plc r α c k p).1 - β) (plc r α c k p).2 := by
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  rcases S with ⟨-, h | h⟩ | ⟨h, -⟩ | ⟨β', p', hp', ho, h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd h hgi
  · obtain rfl := own_unique hp.1 hp'.1 ((F.team h1 h2).onCol g1) g2 ho
    obtain rfl := lead_eq F hp hp'
    exact .inr (.inr (by rw [on_iff, onWay_one]; exact h))

/-- **A service that is seen during a service under `X` is seen under `X`.** -/
theorem serve_level (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : v ≤ T) (k1 : s ≤ k) (k2 : k ≤ T)
    (hi : Foll w.1.n (plc r α c v i).1) (hc : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i)
    (S : Serving r α c v i X k) {Z : ℝ} (V : Serve w.1.col (plc r α c k) (plc r α c k) Z) : Z = X := by
  have hv := F.team h1 h2
  have hk := F.team k1 k2
  have D := F.duo
  have n8 := F.n8
  have fo : ∀ {g}, Foll w.1.n (plc r α c v g).1 → Foll w.1.n (plc r α c k g).1 := fun h => foll_at F h1 h2 k1 k2 h
  by_cases hoff : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β
  · obtain ⟨β, p, hp, off⟩ := hoff
    have G := geo_of (col := w.1.col) hv D.even (by omega) hp.1
    obtain ⟨g₀, m₀, σ, σ', s0, s1, -, -, o, -⟩ := (S.lead β p hp).resolve_left fun h => off h.1
    obtain ⟨f, f1, f2, τ, -, t0, t1, -, -, o', -⟩ := V.lead β p hp
    have mf : f ∈ halfOf (plc r α c v) β := (same_half hv hk).2 ⟨f1, f2⟩
    have toOn : ∀ {g : Fin w.1.n} {τ : ℝ}, g ∈ halfOf (plc r α c v) β → plc r α c k p = onWay β Z (signalFor w.1.col (plc r α c k) β Z g) τ →
        On (sigA w.1.col (plc r α c v) β g) (sigD w.1.col (plc r α c v) β g) Z τ ((plc r α c k p).1 - β) (plc r α c k p).2 := fun hg h => by
      rw [on_iff, ← hv.same_signal hk (mem_half.1 hg).1]; exact h
    refine half_level G (half_three hv D.even n8 hp.1) m₀ s0 s1 o mf t0 t1 (toOn mf o') (y := fun g => (plc r α c k g).2)
      (fun g hg hgi => (S.foll g (mem_half.1 hg).1).half F h1 h2 hp hg hgi) fun g hg => ?_
    obtain ⟨g1, g2⟩ := mem_half.1 hg
    rcases (V.foll g (fo g1)).2 with ⟨-, h | h⟩ | ⟨a1, a2, a3, β', p', hp', ho, h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have g2' : Own β (plc r α c k g).1 := by rw [abs_at F h1 h2 k1 k2 g1]; exact g2
      obtain rfl := own_unique hp.1 hp'.1 (hk.onCol (fo g1)) g2' ho
      obtain rfl := lead_eq F hp hp'
      rcases a3.eq_or_lt with h' | h'
      · exact .inl h'
      rcases (a1.trans a2).eq_or_lt with h'' | h''
      · exact .inr (.inl h''.symm)
      · exact .inr (.inr ⟨h'', h', toOn hg (by rw [onWay_one]; exact h)⟩)
  · push Not at hoff
    obtain ⟨g, hg, hgi⟩ := (geo_of (col := w.1.col) hv D.even (by omega) (D.lead v).1).other i
    have g1 := (mem_half.1 hg).1
    have good : ∀ f, Foll w.1.n (plc r α c v f).1 → (plc r α c k f).2 = Z ∨ (plc r α c k f).2 = Z - below w.1.col f := fun f hf => by
      rcases (V.foll f (fo hf)).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, hop, h, -⟩
      · exact h
      · exact absurd (by rw [← h]; exact hoff β p hp) (point_off (Ξ := Z) hk hp.1 (fo hf) hop)
    have rest : ∀ f, Foll w.1.n (plc r α c v f).1 → ((plc r α c k f).2 = X ∨ (plc r α c k f).2 = X - below w.1.col f) ∨
        (f = i ∧ |(plc r α c k f).2 - X| ≤ 1 / 4) := fun f hf => by
      rcases S.foll f hf with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨β, p, hp, ho, h, -⟩
      · exact .inl h
      · exact .inr ⟨h, h'⟩
      · exact absurd (hoff β p hp) (point_not F h1 h2 hp hf ho h)
    exact flat_level (below_two hK g) (below_two hK i) (hc g g1 hgi) ((rest g g1).resolve_right fun h => hgi h.1)
      ((rest i hi).imp_right And.right) (good g g1) (good i hi)

/-- **A view of a leader during a service under `X`** is read under `X`, or the leader is on its base column and its new target too. -/
theorem lead_look (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : v ≤ T) (k1 : s ≤ k) (k2 : k < T)
    (hi : Foll w.1.n (plc r α c v i).1) (hc : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i)
    (S : Serving r α c v i X k) (hl : r.Looks k l) : Home r α c (k + 1) b l ∨ LeadReads w.1.col (plc r α c k) l X ∧
      ∃ g₀ ∈ halfOf (plc r α c v) b, ∃ σ σ' : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ σ' ∧ σ' ≤ 1 ∧
        On (sigA w.1.col (plc r α c v) b g₀) (sigD w.1.col (plc r α c v) b g₀) X σ ((plc r α c k l).1 - b) (plc r α c k l).2 ∧
        On (sigA w.1.col (plc r α c v) b g₀) (sigD w.1.col (plc r α c v) b g₀) X σ' ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 ∧
        (σ < σ' → (plc r α c k g₀).2 ≠ X - below w.1.col g₀) ∧ (σ' < σ → (plc r α c k g₀).2 = X - below w.1.col g₀) := by
  have hv := F.team h1 h2
  have hk := F.team k1 k2.le
  have D := F.duo
  have n8 := F.n8
  have hp := D.lead k
  have x2 := (D.look hl).2.1
  rcases look_view F k1 k2 hl with ⟨Z, hZ, V1, g₀, hg, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, -⟩ | ⟨a1, a2⟩
  swap
  · exact .inl ⟨by rw [x2]; linarith, by linarith⟩
  have mh : ∀ {g}, g ∈ halfOf (plc r α c k) b ↔ g ∈ halfOf (plc r α c v) b := fun {g} => (same_half hk hv).trans mem_half.symm
  have G := geo_of (col := w.1.col) hv D.even (by omega) hp.1
  have eqs := fun {g} (hg : g ∈ halfOf (plc r α c k) b) => sig_same F k1 k2.le h1 h2 (mem_half.1 hg).1 b
  have m₀ := mh.1 hg
  rw [← (eqs hg).1, ← (eqs hg).2] at o1 o2
  have done : Z = X → Home r α c (k + 1) b l ∨ LeadReads w.1.col (plc r α c k) l X ∧
      ∃ g₀ ∈ halfOf (plc r α c v) b, ∃ σ σ' : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ σ' ∧ σ' ≤ 1 ∧
        On (sigA w.1.col (plc r α c v) b g₀) (sigD w.1.col (plc r α c v) b g₀) X σ ((plc r α c k l).1 - b) (plc r α c k l).2 ∧
        On (sigA w.1.col (plc r α c v) b g₀) (sigD w.1.col (plc r α c v) b g₀) X σ' ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 ∧
        (σ < σ' → (plc r α c k g₀).2 ≠ X - below w.1.col g₀) ∧ (σ' < σ → (plc r α c k g₀).2 = X - below w.1.col g₀) := by
    rintro rfl
    exact .inr ⟨hZ, g₀, m₀, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2⟩
  by_cases off : (plc r α c k l).1 = b
  swap
  · obtain ⟨g₁, m₁, τ, τ', r0, r1, -, -, o, -⟩ := (S.lead b l hp).resolve_left fun h => off h.1
    refine done (half_level G (half_three hv D.even n8 hp.1) m₁ r0 r1 o m₀ s0 s1 o1 (y := fun g => (plc r α c k g).2)
      (fun g hg hgi => (S.foll g (mem_half.1 hg).1).half F h1 h2 hp hg hgi) fun g hg => ?_)
    have := V1 g (mh.2 hg)
    rwa [← (eqs (mh.2 hg)).1, ← (eqs (mh.2 hg)).2] at this
  rcases hZ' : hZ with ⟨a, hI⟩ | ⟨a, -, hI⟩
  · exact done (serve_level F hK h1 h2 k1 k2.le hi hc S (serve_of hk hp hI).1)
  -- a final phase seen from the base column: no way out
  left
  obtain ⟨g1, g2⟩ := mem_half.1 hg
  have hA : sigA w.1.col (plc r α c v) b g₀ ≠ 0 := sigA_ne hv hp.1 (mem_half.1 m₀).1 (mem_half.1 m₀).2
  have hσ : σ = 0 := by
    have := o1.1; rw [off, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hA
  have near := SevenSeenInside.final_near hI (inner_of F k1 k2.le g1) fun e' => hk.not_foll hp (e' ▸ g1)
  unfold SevenSeenInside.lev at near
  have hr := below_ge w.1.col g₀
  have top : (plc r α c k g₀).2 ≠ Z - below w.1.col g₀ → (plc r α c k g₀).2 = Z := fun h => by
    rcases V1 g₀ hg with h' | h' | ⟨-, -, h'⟩
    · exact h'
    · exact absurd h' h
    · have h' := h'.1
      rw [off, sub_self, one_mul, ← (eqs hg).1] at h'
      exact absurd h'.symm hA
  have hσ' : σ' = 0 := by
    by_contra hne
    have := top (c1 (by rw [hσ]; exact lt_of_le_of_ne t0 (Ne.symm hne)))
    unfold below at hr
    rw [this] at near
    linarith [(abs_le.1 near).2]
  refine ⟨by rw [x2]; exact off, ?_⟩
  have := o2.1
  rw [hσ', zero_mul] at this
  linarith

/-- Every follower of the half of a leader off its base column has a companion of the half that is not `i`. -/
theorem companion (F : Field r α c e b b' l l' s T) (h1 : s ≤ v) (h2 : v ≤ T) {β : ℝ} (hb : Base w.1.n β) (i j : Fin w.1.n) :
    ∃ g ∈ halfOf (plc r α c v) β, g ≠ j ∧ g ≠ i := by
  have h3 := half_three (F.team h1 h2) F.duo.even F.n8 hb
  obtain ⟨g, hg, h⟩ := Finset.exists_mem_ne (show 1 < ((halfOf (plc r α c v) β).erase j).card by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c v) β) (a := j); omega) i
  exact ⟨g, (Finset.mem_erase.1 hg).2, (Finset.mem_erase.1 hg).1, h⟩

/-- **A signal during a service under `X` is right**, and the called follower is served afterwards. -/
theorem signal_right (F : Field r α c e b b' l l' s T) (h1 : s ≤ v) (h2 : v ≤ T) (k1 : s ≤ k) (k2 : k < T)
    (S : Serving r α c v i X k) (hj : Foll w.1.n (plc r α c v j).1) (hM : Moves r α c k j)
    (hoff : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β) :
    (∃ β p, Leads (plc r α c k) β p ∧ Own β (plc r α c k j).1 ∧ RightSignal r α c β p k j) ∧ Served r α c v i X (k + 1) j := by
  have D := F.duo
  have n8 := F.n8
  have hv := F.team h1 h2
  have hk := F.team k1 k2.le
  have hjk := foll_at F h1 h2 k1 k2.le hj
  obtain ⟨q1, q2⟩ := F.quiet k k1 k2.le
  obtain ⟨β, p, Y, κ, Rd, r1, r2⟩ := gate_both hk (by omega) D.even q1 q2 hjk (D.look hM.1).2.2 hM.2 hoff
  have O := obeyed_of hv hk hjk Rd r1 r2
  have hp := Rd.lead
  have off := reads_off hk hjk Rd
  have G := geo_of (col := w.1.col) hv D.even (by omega) hp.1
  obtain ⟨g₀, m₀, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, a, a1, a2, a3, a4⟩ := (S.lead β p hp).resolve_left fun h => off h.1
  obtain ⟨A, d, W, hd0, hAd, hA, hd, ho, hdec, z0, z1, z2⟩ := O
  obtain ⟨y1, y2, y3⟩ := G.circle m₀ s0 s1 o1 hd0 hAd hA hd
  obtain rfl : Y = X := by
    obtain ⟨g, hg, gj, gi⟩ := companion F h1 h2 hp.1 i j
    have rg := G.row g hg
    have hog := ho g hg gj
    simp only at hog
    rcases (S.foll g (mem_half.1 hg).1).half F h1 h2 hp hg gi with h | h | h
    · rcases hog with h' | h' <;> linarith
    · rcases hog with h' | h' <;> linarith
    · exact G.at_point hg h hd0 hAd hA hd
  obtain ⟨rfl, e1, e2⟩ := y3 rfl
  obtain ⟨rfl, rfl⟩ := hdec g₀ m₀ e1 e2
  simp only at z0 z2
  have hσ : σ' = 1 := le_antisymm t1 (not_lt.1 fun h => by
    have h5 := c2 h
    exact hM.2 (Prod.ext (tgt_col F (k + 1) k1 k2.le hjk) (by linarith)))
  subst hσ
  obtain ⟨g1, g2⟩ := mem_half.1 m₀
  rw [on_iff, onWay_one] at o1 o2
  have jp : ¬ r.Looks k p := fun h => hk.not_foll hp (looks_same h hM.1 ▸ hjk)
  have x2 := (D.look hM.1).2.1
  have tp : tgt r α c (k + 1) p = tgt r α c k p := by
    rcases D.one k p with ⟨-, -, -, -, h⟩ | h
    · exact h
    · exact absurd h.1 jp
  have hrow : row Y κ = rowOf w.1.col Y g₀ ∧ κ = rk (palette w.1.col) (w.1.col g₀) := by
    have hκ : κ = rk (palette w.1.col) (w.1.col g₀) := (hk.way_decode (Ξ := Y) hp.1 hjk Rd.own hjk Rd.own zero_le_one le_rfl Rd.k1 Rd.k2 (by
      rw [onWay_one, hv.same_signal hk g1, ← o1]; exact Rd.point)).2.2
    exact ⟨by rw [hκ]; rfl, hκ⟩
  obtain ⟨hrow, rfl⟩ := hrow
  refine ⟨⟨β, p, hp, Rd.own, Y, a, a1, a2, a3, a4, Rd, hrow ▸ r1, fun t' u1 u2 => ?_⟩, .inr (.inr ⟨β, p, lead_at F (k + 1) hp, g2, ?_, ?_, z1, ?_, ?_⟩)⟩
  · obtain ⟨-, γ, -, -, h⟩ := way_on D (i := p) u1 u2
    rw [h, o1, o2, way_rest, hv.same_signal hk g1]
  · rw [x2]; exact o1
  · rw [tp, x2, o1, o2]
  · rw [x2]; exact z2
  · rw [x2]; exact z0

/-- **A last signal under the own rank during a service under `X`** finds everybody exactly on the rows under `X`. -/
theorem last_rowed (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : v ≤ T) (k1 : s ≤ k) (k2 : k ≤ T)
    (hi : Foll w.1.n (plc r α c v i).1) (hc : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i)
    (S : Serving r α c v i X k) (L : LastSignal r α c k j) (O : OwnRank r α c k j) : Rowed r α c X k := by
  have hv := F.team h1 h2
  have hk := F.team k1 k2
  have D := F.duo
  have n8 := F.n8
  have fo : ∀ {g}, Foll w.1.n (plc r α c v g).1 ↔ Foll w.1.n (plc r α c k g).1 := hk.same_foll hv
  obtain ⟨q, -, -, ⟨M, qi, qj⟩, -⟩ := two_more hk D.even n8 i j
  obtain ⟨Z, -, near, -⟩ := reads_own F k1 k2 L O qj M
  have rest : ∀ f, Foll w.1.n (plc r α c v f).1 →
      (tgt r α c k f = plc r α c k f ∧ ((plc r α c k f).2 = X ∨ (plc r α c k f).2 = X - below w.1.col f)) ∨
        (f = i ∧ |(plc r α c k f).2 - X| ≤ 1 / 4) := fun f hf => by
    rcases S.foll f hf with h | ⟨h, h', -⟩ | ⟨β, p, hp, ho, h, -⟩
    · exact .inl h
    · exact .inr ⟨h, h'⟩
    · exact absurd (L.2.2 β p hp) (point_not F h1 h2 hp hf ho h)
  -- `i` and the mute follower `q` are both within `1/4` of one level
  have key : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → (plc r α c k g).2 = X - below w.1.col g ∧ (plc r α c k i).2 = X - below w.1.col i := by
    intro g hg hgi
    exact row_level (below_two hK g) (below_two hK i) (hc g hg hgi) ((rest g hg).resolve_right fun h => hgi h.1).2
      ((rest i hi).imp And.right And.right) (near g (fo.1 hg)) (near i (fo.1 hi))
  have hqi := (key q (fo.2 M.1) qi).2
  have bi := below_ge w.1.col i
  have all : ∀ g, Foll w.1.n (plc r α c k g).1 → lv r α c k g = X ∧ la r α c k g = X := fun g hg => by
    have hg' := fo.2 hg
    have hy : (plc r α c k g).2 = X - below w.1.col g := by
      by_cases h : g = i
      · rw [h]; exact hqi
      · exact (key g hg' h).1
    have ht : tgt r α c k g = plc r α c k g := by
      rcases rest g hg' with h | ⟨rfl, h⟩
      · exact h.1
      · exfalso; rw [hqi] at h; linarith [(abs_le.1 h).1]
    unfold lv la
    rw [ht, hy]
    constructor <;> ring
  refine ⟨fun g hg => by rw [(all g hg).1, (all g hg).2]; norm_num, fun g hg => all g hg.1, fun β p hp => ?_⟩
  rcases S.lead β p hp with h | ⟨g₀, m₀, σ, σ', s0, -, t0, -, o1, o2, c1, -⟩
  · exact h
  have on := L.2.2 β p hp
  refine ⟨on, ?_⟩
  obtain ⟨m1, m2⟩ := mem_half.1 m₀
  have hA := sigA_ne (col := w.1.col) hv hp.1 m1 m2
  have hσ : σ = 0 := by
    have := o1.1; rw [on, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hA
  have hσ' : σ' = 0 := by
    by_contra hne
    refine c1 (by rw [hσ]; exact lt_of_le_of_ne t0 (Ne.symm hne)) ?_
    have := (all g₀ (fo.1 m1)).1
    unfold lv at this; linarith
  have := o2.1
  rw [hσ', zero_mul] at this
  linarith

/-- A follower whose place and target are near a level goes on near it. -/
theorem near_on (F : Field r α c e b b' l l' s T) {m q : ℝ} (hl : ¬ r.Looks k g) (h1 : |(plc r α c k g).2 - m| ≤ q)
    (h2 : |(tgt r α c k g).2 - m| ≤ q) : |(plc r α c (k + 1) g).2 - m| ≤ q ∧ |(tgt r α c (k + 1) g).2 - m| ≤ q := by
  obtain ⟨β, b0, b1, x1, x2⟩ := (F.duo.one k g).resolve_right fun h => hl h.1
  rw [x1, x2]
  exact ⟨mix_near b0 b1 h1 h2, h2⟩

/-- A leader on its base column that does not look stays on it. -/
theorem home_on (F : Field r α c e b b' l l' s T) {β : ℝ} {p : Fin w.1.n} (hl : ¬ r.Looks k p) (h : Home r α c k β p) :
    Home r α c (k + 1) β p := by
  obtain ⟨γ, -, -, x1, x2⟩ := (F.duo.one k p).resolve_right fun h => hl h.1
  refine ⟨?_, by rw [x2]; exact h.2⟩
  rw [x1]; unfold partWay; simp only; rw [h.1, h.2]; ring

/-- **One event of a service under `X`**: it goes on, or the event is a last signal and all are on their rows. -/
theorem serving_next (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : v ≤ T) (k1 : s ≤ k) (k2 : k < T)
    (hi : Foll w.1.n (plc r α c v i).1) (hc : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i)
    (hO : ∀ g, LastSignal r α c k g → OwnRank r α c k g) (S : Serving r α c v i X k) :
    Serving r α c v i X (k + 1) ∨ Rowed r α c X k := by
  by_cases hL : ∃ g, LastSignal r α c k g
  · obtain ⟨g, L⟩ := hL
    exact .inr (last_rowed F hK h1 h2 k1 k2.le hi hc S L (hO g L))
  push Not at hL
  left
  have hv := F.team h1 h2
  have hk := F.team k1 k2.le
  have D := F.duo
  have n8 := F.n8
  -- the leader that looks
  have look : ∀ β p, Leads (plc r α c k) β p → r.Looks k p → Home r α c (k + 1) β p ∨ LeadReads w.1.col (plc r α c k) p X ∧
      ∃ g₀ ∈ halfOf (plc r α c v) β, ∃ σ σ' : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ σ' ∧ σ' ≤ 1 ∧
        On (sigA w.1.col (plc r α c v) β g₀) (sigD w.1.col (plc r α c v) β g₀) X σ ((plc r α c k p).1 - β) (plc r α c k p).2 ∧
        On (sigA w.1.col (plc r α c v) β g₀) (sigD w.1.col (plc r α c v) β g₀) X σ' ((tgt r α c (k + 1) p).1 - β) (tgt r α c (k + 1) p).2 ∧
        (σ < σ' → (plc r α c k g₀).2 ≠ X - below w.1.col g₀) ∧ (σ' < σ → (plc r α c k g₀).2 = X - below w.1.col g₀) := by
    intro β p hp hl
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lead_look F hK h1 h2 k1 k2 hi hc S hl
    · exact lead_look F.symm hK h1 h2 k1 k2 hi hc S hl
  have foll : ∀ g, Foll w.1.n (plc r α c v g).1 → Served r α c v i X (k + 1) g := by
    intro g hg
    have hgk := foll_at F h1 h2 k1 k2.le hg
    by_cases hl : r.Looks k g
    · by_cases hM : Moves r α c k g
      · by_cases hoff : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β
        · exact (signal_right F h1 h2 k1 k2 S hg hM hoff).2
        · push Not at hoff
          exact absurd ⟨hgk, hM, hoff⟩ (hL g)
      have ht : tgt r α c (k + 1) g = plc r α c k g := by by_contra h; exact hM ⟨hl, h⟩
      have x2 := (D.look hl).2.1
      rcases S.foll g hg with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨β, p, hp, ho, a1, a2, a3, a4, a5⟩
      · exact .inl ⟨by rw [ht, x2], by rw [x2]; exact h⟩
      · exact .inr (.inl ⟨h, by rw [x2]; exact h', by rw [ht]; exact h'⟩)
      · have np : ¬ r.Looks k p := fun h => hk.not_foll hp (looks_same h hl ▸ hgk)
        obtain ⟨-, -, -, -, tp⟩ := (D.one k p).resolve_right fun h => np h.1
        exact .inr (.inr ⟨β, p, lead_at F _ hp, ho, by rw [x2]; exact a1, by rw [tp, x2]; exact a2, by rw [ht]; linarith,
          by rw [ht, x2], by rw [x2]; exact a5⟩)
    · obtain ⟨γ, b0, b1, x1, x2⟩ := (D.one k g).resolve_right fun h => hl h.1
      rcases S.foll g hg with ⟨h0, h⟩ | ⟨h, h', h''⟩ | ⟨β, p, hp, ho, a1, a2, a3, a4, a5⟩
      · rw [h0, way_rest] at x1
        exact .inl ⟨by rw [x1, x2]; exact h0, by rw [x1]; exact h⟩
      · exact .inr (.inl ⟨h, near_on F hl h' h''⟩)
      by_cases np : r.Looks k p
      · -- its leader looks
        have y2 := (D.look np).2.1
        obtain ⟨g1, g2⟩ : Foll w.1.n (plc r α c v g).1 ∧ Own β (plc r α c v g).1 := ⟨hg, ho⟩
        rcases look β p hp np with h | ⟨-, g₀, m₀, σ, σ', s0, s1, t0, t1, o1, o2, -, c2⟩
        · exact absurd (by rw [← y2]; exact h.1) (point_not F h1 h2 hp hg ho a1)
        have G := geo_of (col := w.1.col) hv D.even (by omega) hp.1
        have o := (on_iff (col := w.1.col) (x := plc r α c v) (b := β) (Ξ := X) (g := g) (s := 1) (z := plc r α c k p)).2 (by rw [onWay_one]; exact a1)
        obtain ⟨rfl, rfl⟩ := G.ray (mem_half.2 ⟨g1, g2⟩) m₀ one_pos s0 o o1
        rcases t1.eq_or_lt with rfl | h
        · rw [on_iff, onWay_one] at o2
          exact .inr (.inr ⟨β, p, lead_at F _ hp, ho, by rw [y2]; exact a1, by rw [y2, o2, a1], by rw [x2]; exact a3,
            by rw [x2, y2]; exact a4, by rw [y2]; exact a5⟩)
        · have h5 := c2 h
          refine .inl ⟨?_, .inr (by rw [y2]; exact h5)⟩
          rw [x2, y2]
          exact Prod.ext (tgt_col F k k1 k2.le hgk) (by linarith)
      · obtain ⟨_, -, -, z1, z2⟩ := (D.one k p).resolve_right fun h => np h.1
        rw [a2, way_rest] at z1
        refine .inr (.inr ⟨β, p, lead_at F _ hp, ho, by rw [z1]; exact a1, by rw [z1, z2]; exact a2, by rw [x2]; exact a3, ?_, ?_⟩)
        · rw [x1, x2]; unfold partWay; simp only
          nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a4)]
        · rw [x1]; unfold partWay; simp only
          nlinarith [mul_nonneg b0 (sub_nonneg.2 a4)]
  refine ⟨foll, fun β p hp' => ?_⟩
  have hp := lead_at F k hp'
  by_cases hl : r.Looks k p
  · have x2 := (D.look hl).2.1
    refine (look β p hp hl).imp_right fun ⟨hR, g₀, m₀, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2⟩ => ?_
    exact ⟨g₀, m₀, σ, σ', s0, s1, t0, t1, by rw [x2]; exact o1, o2, by rw [x2]; exact c1, by rw [x2]; exact c2, k, Nat.lt_succ_self k, hl,
      fun j j1 j2 => by omega, hR⟩
  rcases S.lead β p hp with h | ⟨g₀, m₀, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, a, a1, a2, a3, a4⟩
  · exact .inl (home_on F hl h)
  right
  obtain ⟨γ, b0, b1, x1, x2⟩ := (D.one k p).resolve_right fun h => hl h.1
  have G := geo_of (col := w.1.col) hv D.even (by omega) hp.1
  obtain ⟨m1, m2⟩ := mem_half.1 m₀
  -- the follower at the end of the ray is on its row before if and only if after, unless the leader rests at its signal point
  have keep : σ ≠ σ' → ((plc r α c (k + 1) g₀).2 = X - below w.1.col g₀ ↔ (plc r α c k g₀).2 = X - below w.1.col g₀) := fun hne => by
    have hr := below_ge w.1.col g₀
    have far : ∀ {y : ℝ}, |y - X| ≤ 1 / 4 → y ≠ X - below w.1.col g₀ := fun h h' => by rw [h'] at h; linarith [(abs_le.1 h).1]
    rcases S.foll g₀ m1 with ⟨h0, -⟩ | ⟨-, h', h''⟩ | ⟨β', p', hp2, ho, h, h', -⟩
    · have : plc r α c (k + 1) g₀ = plc r α c k g₀ := by
        rcases D.one k g₀ with ⟨_, -, -, z, -⟩ | ⟨-, -, z, -⟩
        · rw [z, h0, way_rest]
        · rw [z]
      rw [this]
    · refine iff_of_false ?_ (far h')
      by_cases hg : r.Looks k g₀
      · rw [(D.look hg).2.1]; exact far h'
      · exact far (near_on F hg h' h'').1
    · exfalso
      obtain rfl := own_unique hp.1 hp2.1 (hv.onCol m1) m2 ho
      obtain rfl := lead_eq F hp hp2
      have o := (on_iff (col := w.1.col) (x := plc r α c v) (b := β) (Ξ := X) (g := g₀) (s := 1) (z := plc r α c k p)).2 (by rw [onWay_one]; exact h)
      rw [h'] at o2
      exact hne ((G.ray m₀ m₀ one_pos s0 o o1).1.symm.trans (G.ray m₀ m₀ one_pos t0 o o2).1)
  refine ⟨g₀, m₀, σ + γ * (σ' - σ), σ', by nlinarith [mul_nonneg b0 t0, mul_nonneg (sub_nonneg.2 b1) s0],
    by nlinarith [mul_nonneg b0 (sub_nonneg.2 t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 s1)], t0, t1,
    by rw [x1]; exact mix_on o1 o2, by rw [x2]; exact o2, fun h => ?_, fun h => ?_, a, by omega, a2, fun j j1 j2 => ?_, a4⟩
  · have : σ < σ' := by nlinarith [sub_nonneg.2 b1]
    exact fun h' => c1 this ((keep this.ne).1 h')
  · have : σ' < σ := by nlinarith [sub_nonneg.2 b1]
    exact (keep this.ne').2 (c2 this)
  · rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | j2
    · exact hl
    · exact a3 j j1 j2

/-- **All followers on their rows: this stays**, as long as last signals are read under the own rank. -/
theorem rowed_next (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (k1 : s ≤ k) (k2 : k < T)
    (hO : ∀ g, LastSignal r α c k g → OwnRank r α c k g) (R : Rowed r α c X k) : Rowed r α c X (k + 1) := by
  have D := F.duo
  have n8 := F.n8
  have hk := F.team k1 k2.le
  have hk' := F.team (show s ≤ k + 1 by omega) (show k + 1 ≤ T from k2)
  have fo : ∀ {g}, Foll w.1.n (plc r α c k g).1 ↔ Foll w.1.n (plc r α c (k + 1) g).1 := hk'.same_foll hk
  have on : ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := fun β p hp => (R.lead β p hp).1
  -- a follower that looks
  have fl : ∀ g, Foll w.1.n (plc r α c k g).1 → r.Looks k g → |la r α c (k + 1) g - X| ≤ 1 / 4 ∧
      (Mute w.1.col (plc r α c k) g → la r α c (k + 1) g = X) := by
    intro g hg hl
    by_cases hM : Moves r α c k g
    · have L : LastSignal r α c k g := ⟨hg, hM, on⟩
      obtain ⟨q, -, -, ⟨M, qg, -⟩, -⟩ := two_more hk D.even n8 g g
      obtain ⟨Z, a1, -, a3, a4⟩ := reads_own F k1 k2.le L (hO g L) qg M
      obtain rfl : Z = X := (a1 q qg M).symm.trans (R.mute q M).1
      refine ⟨a3, fun Mg => ?_⟩
      obtain ⟨β, -, -, h⟩ := a4 Mg
      rw [h, (R.mute g Mg).1]; ring
    · have ht : tgt r α c (k + 1) g = plc r α c k g := by by_contra h; exact hM ⟨hl, h⟩
      have : la r α c (k + 1) g = lv r α c k g := by unfold la lv; rw [ht]
      rw [this]
      exact ⟨(R.foll g hg).1, fun Mg => (R.mute g Mg).1⟩
  have go : ∀ {g}, ¬ r.Looks k g → la r α c (k + 1) g = la r α c k g ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ lv r α c (k + 1) g = lv r α c k g + β * (la r α c k g - lv r α c k g) := fun {g} hl => by
    obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k g).resolve_right fun h => hl h.1
    refine ⟨by unfold la; rw [x2], β, b0, b1, ?_⟩
    unfold la lv; rw [x1]; unfold partWay; simp only; ring
  have eq : ∀ {g}, r.Looks k g → lv r α c (k + 1) g = lv r α c k g := fun hl => by unfold lv; rw [(D.look hl).2.1]
  refine ⟨fun g hg' => ?_, fun g Mg' => ?_, fun β p hp' => ?_⟩
  · have hg := fo.2 hg'
    by_cases hl : r.Looks k g
    · exact ⟨by rw [eq hl]; exact (R.foll g hg).1, (fl g hg hl).1⟩
    · obtain ⟨h, β, b0, b1, h'⟩ := go hl
      exact ⟨by rw [h']; exact mix_near b0 b1 (R.foll g hg).1 (R.foll g hg).2, by rw [h]; exact (R.foll g hg).2⟩
  · have Mg := Mg'.at hk' hk
    obtain ⟨m1, m2⟩ := R.mute g Mg
    by_cases hl : r.Looks k g
    · exact ⟨by rw [eq hl]; exact m1, (fl g Mg.1 hl).2 Mg⟩
    · obtain ⟨h, β, -, -, h'⟩ := go hl
      exact ⟨by rw [h', m1, m2]; ring, by rw [h]; exact m2⟩
  have hp := lead_at F k hp'
  by_cases hl : r.Looks k p
  swap
  · exact home_on F hl (R.lead β p hp)
  have main : ∀ {b b' l l'}, Field r α c e b b' l l' s T → r.Looks k l → Home r α c (k + 1) b l := by
    intro b b' l l' F hl
    have D := F.duo
    have hp := D.lead k
    have x2 := (D.look hl).2.1
    refine ⟨by rw [x2]; exact on b l hp, ?_⟩
    rcases look_view F k1 k2 hl with ⟨Z, hZ, V1, g₀, hg, σ, σ', s0, -, t0, -, o1, o2, c1, -, -⟩ | ⟨-, h⟩
    swap
    · linarith
    obtain ⟨g1, g2⟩ := mem_half.1 hg
    have hA := sigA_ne (col := w.1.col) hk hp.1 g1 g2
    have hσ : σ = 0 := by
      have := o1.1; rw [on b l hp, sub_self] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hA
    suffices hσ' : σ' = 0 by
      have := o2.1; rw [hσ', zero_mul] at this; linarith
    by_contra hne
    have nr := c1 (by rw [hσ]; exact lt_of_le_of_ne t0 (Ne.symm hne))
    have top : (plc r α c k g₀).2 = Z := by
      rcases V1 g₀ hg with h | h | ⟨-, -, h⟩
      · exact h
      · exact absurd h nr
      · have h := h.1
        rw [on b l hp, sub_self, one_mul] at h
        exact absurd h.symm hA
    have n0 := abs_le.1 (R.foll g₀ g1).1
    unfold lv at n0
    rw [top] at n0
    rcases hZ with ⟨a, hI⟩ | ⟨a, -, hI⟩
    · -- a service: a follower of the other colour is not good under `Z`
      obtain ⟨S, -⟩ := serve_of hk hp hI
      have good : ∀ f, Foll w.1.n (plc r α c k f).1 → (plc r α c k f).2 = Z ∨ (plc r α c k f).2 = Z - below w.1.col f := fun f hf => by
        rcases (S.foll f hf).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, hop, h, -⟩
        · exact h
        · exact absurd (by rw [← h]; exact on β p hp) (point_off (Ξ := Z) hk hp.1 hf hop)
      have same : ∀ f, Foll w.1.n (plc r α c k f).1 → w.1.col f = w.1.col g₀ := fun f hf => by
        have n1 := abs_le.1 (R.foll f hf).1
        unfold lv at n1
        have hb : below w.1.col f = below w.1.col g₀ := by
          have h0 := below_two hK g₀
          rcases good f hf with h | h <;> rw [h] at n1 <;> rcases below_two hK f with h' | h' <;> rw [h'] at n1 ⊢ <;>
            rcases h0 with h0 | h0 <;> rw [h0] at n0 ⊢ <;> exfalso <;> linarith
        unfold below at hb
        exact rk_inj (mem_palette w.1.col f) (mem_palette w.1.col g₀) (by exact_mod_cast (by linarith : ((rk (palette w.1.col) (w.1.col f) : ℕ) : ℝ) = (rk (palette w.1.col) (w.1.col g₀) : ℕ)))
      obtain ⟨f, f', f1, f2, h⟩ := S.two
      exact h ((same f f1).trans (same f' f2).symm)
    · have near := SevenSeenInside.final_near hI (inner_of F k1 k2.le g1) fun e' => hk.not_foll hp (e' ▸ g1)
      have hr := below_ge w.1.col g₀
      unfold SevenSeenInside.lev at near
      unfold below at hr
      rw [top] at near
      linarith [(abs_le.1 near).2]
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main F hl
  · exact main F.symm hl

/-! ## After a foreign rank at rest -/

/-- **A foreign rank at rest** at the time `v`: the follower `i` obeys a last signal under a foreign rank, every other follower rests, and no leader is
on its way out: the targets of all leaders are on their base columns.  (Their places are, since it is a last signal.) -/
structure Alone (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (i : Fin w.1.n) : Prop where
  last : LastSignal r α c v i
  foreign : ¬ OwnRank r α c v i
  rest : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → tgt r α c v g = plc r α c v g
  home : ∀ β p, Leads (plc r α c v) β p → (tgt r α c v p).1 = β

/-- **Before the first view**: all others stand as at the time `v`, `i` is within `1/4` of the row of the rank `κ` under `Ξ`, place and target, and all
leaders are on their base columns. -/
structure Before (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) (i : Fin w.1.n) (Ξ : ℝ) (κ : ℕ) (k : ℕ) : Prop where
  other : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → plc r α c k g = plc r α c v g ∧ tgt r α c k g = plc r α c v g
  drift : |(plc r α c k i).2 - row Ξ κ| ≤ 1 / 4 ∧ |(tgt r α c k i).2 - row Ξ κ| ≤ 1 / 4
  lead : ∀ β p, Leads (plc r α c k) β p → Home r α c k β p

/-- What a foreign rank at rest gives, two colours: the level `Ξ` and the rank `κ`. -/
theorem Alone.start (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : v < T) (A : Alone r α c v i) :
    ∃ Ξ κ, Before r α c v i Ξ κ (v + 1) ∧ (∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → |lv r α c v g - Ξ| ≤ 1 / 4) ∧
      (∀ g, g ≠ i → Mute w.1.col (plc r α c v) g → lv r α c v g = Ξ) ∧ (κ = 1 ∨ κ = 2) ∧ κ ≠ rk (palette w.1.col) (w.1.col i) := by
  have D := F.duo
  have L := A.last
  have hl := L.2.1.1
  have hv := F.team h1 h2.le
  have x2 := (D.look hl).2.1
  obtain ⟨Ξ, κ, U⟩ := under F h1 h2.le L
  obtain ⟨Ξ', κ', R, hκ⟩ := SevenOwnRank.below_card F h1 h2.le L
  obtain ⟨q, -, -, ⟨M, qi, -⟩, -⟩ := two_more hv D.even F.n8 i i
  have kk : κ = κ' := by
    have a1 := R.near q M.1 qi
    have a2 := U.mute q qi M
    have a3 := abs_le.1 R.own
    have a4 := abs_le.1 U.reads.own
    rw [row_at, abs_le] at a1
    unfold lv at a2
    unfold row at a3 a4
    have u1 : (κ : ℝ) < κ' + 1 := by linarith [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2]
    have u2 : (κ' : ℝ) < κ + 1 := by linarith [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2]
    have u1 : κ < κ' + 1 := by exact_mod_cast u1
    have u2 : κ' < κ + 1 := by exact_mod_cast u2
    omega
  refine ⟨Ξ, κ, ⟨fun g hg hgi => ?_, ⟨by rw [x2]; exact U.reads.own, U.reads.aim⟩, fun β p hp' => ?_⟩, fun g hg hgi => U.near hg hgi,
    fun g hgi Mg => U.mute g hgi Mg, by have := U.reads.k1; omega, U.not_own A.foreign⟩
  · have ng : ¬ r.Looks v g := fun h => hgi (looks_same h hl)
    obtain ⟨-, -, -, -, h⟩ := (D.one v g).resolve_right fun h => ng h.1
    exact ⟨by rw [x2], by rw [h]; exact A.rest g hg hgi⟩
  · have hp := lead_at F v hp'
    exact home_on F (fun h => hv.not_foll hp (looks_same h hl ▸ L.1)) ⟨L.2.2 β p hp, A.home β p hp⟩

/-- **The level is one height**: a view of a leader before anything else has happened.  Two followers other than `i` that are mute stand on
`Ξ`; everybody is good under `Z`.  Then all are on the height `Z`, and `i` is the only one of its colour. -/
theorem flat_view {x y ρ ρ' Ξ Z κ : ℝ} (h1 : ρ = 3 / 2 ∨ ρ = 5 / 2) (h2 : ρ' = 3 / 2 ∨ ρ' = 5 / 2) (h3 : κ = 1 ∨ κ = 2) (h4 : ρ' ≠ κ + 1 / 2)
    (hy : y + ρ = Ξ) (hx : |x - (Ξ - (κ + 1 / 2))| ≤ 1 / 4) (zy : y = Z ∨ y = Z - ρ) (zx : x = Z ∨ x = Z - ρ') :
    Z = Ξ - ρ ∧ x = Z ∧ ρ ≠ ρ' := by
  obtain ⟨a1, a2⟩ := abs_le.1 hx
  have hne : ρ' = 3 / 2 ∧ κ = 2 ∨ ρ' = 5 / 2 ∧ κ = 1 := by
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exact absurd (by norm_num) h4
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd (by norm_num) h4
  rcases h1 with rfl | rfl <;> rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases zy with h | h <;> rcases zx with h' | h' <;> first
    | (exfalso; linarith)
    | exact ⟨by linarith, h', by norm_num⟩

/-- Another follower is on the same height and has the colour of `q`. -/
theorem flat_other {y ρ ρ₀ Ξ : ℝ} (h1 : ρ = 3 / 2 ∨ ρ = 5 / 2) (h2 : ρ₀ = 3 / 2 ∨ ρ₀ = 5 / 2) (hy : |y + ρ - Ξ| ≤ 1 / 4)
    (zy : y = Ξ - ρ₀ ∨ y = Ξ - ρ₀ - ρ) : y = Ξ - ρ₀ ∧ ρ = ρ₀ := by
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases zy with h | h <;> first
    | exact ⟨h, rfl⟩
    | (exfalso; linarith)

/-- **One event before the first view**: nothing new happens, or a leader looks; then everybody is on one height `X`, `i` is the only follower of its
colour, and a service under `X` begins. -/
theorem before_next (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : v ≤ T) (k1 : s ≤ k) (k2 : k < T)
    (hi : Foll w.1.n (plc r α c v i).1) (hO : ∀ g, LastSignal r α c k g → OwnRank r α c k g) {κ : ℕ}
    (near : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → |lv r α c v g - Ξ| ≤ 1 / 4)
    (mute : ∀ g, g ≠ i → Mute w.1.col (plc r α c v) g → lv r α c v g = Ξ) (hκ : κ = 1 ∨ κ = 2) (hne : κ ≠ rk (palette w.1.col) (w.1.col i))
    (B : Before r α c v i Ξ κ k) : Before r α c v i Ξ κ (k + 1) ∨
      ∃ X, (∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i) ∧ Serving r α c v i X k := by
  have D := F.duo
  have n8 := F.n8
  have hv := F.team h1 h2
  have hk := F.team k1 k2.le
  have fo : ∀ {g}, Foll w.1.n (plc r α c v g).1 ↔ Foll w.1.n (plc r α c k g).1 := hk.same_foll hv
  have on : ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := fun β p hp => (B.lead β p hp).1
  obtain ⟨d1, d2⟩ := B.drift
  have hκ' : (κ : ℝ) = 1 ∨ (κ : ℝ) = 2 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have hne' : below w.1.col i ≠ κ + 1 / 2 := fun h => hne (by
    unfold below at h; exact_mod_cast (by linarith : (κ : ℝ) = (rk (palette w.1.col) (w.1.col i) : ℕ)))
  by_cases hp : ∃ β p, Leads (plc r α c k) β p ∧ r.Looks k p
  swap
  · -- no leader looks
    push Not at hp
    left
    have no : ∀ g, Foll w.1.n (plc r α c k g).1 → ¬ Moves r α c k g := by
      intro g hg hM
      have L : LastSignal r α c k g := ⟨hg, hM, on⟩
      obtain ⟨q, -, -, ⟨M, qi, qg⟩, -⟩ := two_more hk D.even n8 i g
      obtain ⟨Z, a1, a2, -⟩ := reads_own F k1 k2.le L (hO g L) qg M
      have M' := M.at hk hv
      have e1 := a1 q qg M
      have e2 := mute q qi M'
      have e3 := abs_le.1 (a2 i (fo.1 hi))
      unfold lv at e1 e2 e3
      rw [(B.other q M'.1 qi).1, e2] at e1
      subst e1
      unfold row at d1
      obtain ⟨u1, u2⟩ := abs_le.1 d1
      rcases below_two hK i with h | h <;> rw [h] at e3 hne' <;> rcases hκ' with h' | h' <;> rw [h'] at u1 u2 hne' <;> first
        | linarith [e3.1, e3.2]
        | exact hne' (by norm_num)
    refine ⟨fun g hg hgi => ?_, ?_, fun β p hp' => home_on F (hp β p (lead_at F k hp')) (B.lead β p (lead_at F k hp'))⟩
    · obtain ⟨y1, y2⟩ := B.other g hg hgi
      have := SevenHeldService.still D (Nat.le_succ k) (y2.trans y1.symm) fun j j1 j2 => by
        obtain rfl : j = k := by omega
        exact no g (fo.1 hg)
      exact ⟨this.1.trans y1, this.2.trans y1⟩
    · by_cases hl : r.Looks k i
      · have ht : tgt r α c (k + 1) i = plc r α c k i := by by_contra h; exact no i (fo.1 hi) ⟨hl, h⟩
        rw [ht, (D.look hl).2.1]; exact ⟨d1, d1⟩
      · exact near_on F hl d1 d2
  right
  obtain ⟨β, p, hp, hl⟩ := hp
  obtain ⟨q, -, -, ⟨M, qi, -⟩, -⟩ := two_more hk D.even n8 i i
  have M' := M.at hk hv
  have e2 := mute q qi M'
  have e1 := (B.other q M'.1 qi).1
  unfold row at d1 d2
  rcases F.view k k1 k2 β p hp hl with ⟨a, Z, hI⟩ | ⟨a, -, Z, hI⟩
  · obtain ⟨S, -⟩ := serve_of hk hp hI
    have good : ∀ f, Foll w.1.n (plc r α c v f).1 → (plc r α c k f).2 = Z ∨ (plc r α c k f).2 = Z - below w.1.col f := fun f hf => by
      rcases (S.foll f (fo.1 hf)).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, hop, h, -⟩
      · exact h
      · exact absurd (by rw [← h]; exact on β p hp) (point_off (Ξ := Z) hk hp.1 (fo.1 hf) hop)
    unfold lv at e2 near
    obtain ⟨z1, z2, z3⟩ := flat_view (below_two hK q) (below_two hK i) hκ' hne' e2 d1 (by rw [← e1]; exact good q M'.1) (good i hi)
    have all : ∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → (plc r α c k g).2 = Z ∧ below w.1.col g = below w.1.col q := fun g hg hgi => by
      have h := good g hg
      have h' := near g hg hgi
      rw [← (B.other g hg hgi).1] at h'
      rw [z1] at h ⊢
      exact flat_other (below_two hK g) (below_two hK q) h' h
    refine ⟨Z, fun g hg hgi => by rw [(all g hg hgi).2]; exact z3, fun g hg => ?_, fun β p hp => .inl (B.lead β p hp)⟩
    by_cases hgi : g = i
    · subst hgi
      have : Ξ - ((κ : ℝ) + 1 / 2) = Z := by
        have h3 := below_two hK q
        have h4 := below_two hK g
        rw [z2, z1] at d1
        obtain ⟨u1, u2⟩ := abs_le.1 d1
        rw [z1]
        rcases h3 with h3 | h3 <;> rw [h3] at u1 u2 ⊢ <;> rcases hκ' with h5 | h5 <;> rw [h5] at u1 u2 ⊢ <;> first
          | (exfalso; linarith)
          | norm_num
      rw [this] at d1 d2
      exact .inr (.inl ⟨rfl, d1, d2⟩)
    · obtain ⟨y1, y2⟩ := B.other g hg hgi
      exact .inl ⟨y2.trans y1.symm, .inl (all g hg hgi).1⟩
  · -- no final phase: `i` and `q` are too far from each other
    exfalso
    have n1 := SevenSeenInside.final_near hI (inner_of F k1 k2.le M.1) fun e' => hk.not_foll hp (e' ▸ M.1)
    have n2 := SevenSeenInside.final_near hI (inner_of F k1 k2.le (fo.1 hi)) fun e' => hk.not_foll hp (e' ▸ fo.1 hi)
    have h4 := below_two hK i
    unfold SevenSeenInside.lev at n1 n2
    unfold lv at e2
    unfold below at e2 h4 hne'
    rw [e1] at n1
    obtain ⟨u1, u2⟩ := abs_le.1 n1
    obtain ⟨u3, u4⟩ := abs_le.1 n2
    obtain ⟨u5, u6⟩ := abs_le.1 d1
    have : ((rk (palette w.1.col) (w.1.col i) : ℕ) : ℝ) + 1 ≤ κ ∨ (κ : ℝ) + 1 ≤ (rk (palette w.1.col) (w.1.col i) : ℕ) := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · right; exact_mod_cast h
      · left; exact_mod_cast h
    rcases this with h | h <;> linarith

/-! ## No wrong signal -/

/-- **A foreign rank at rest is followed by right signals only, until the next foreign rank**, however long this takes.  Two colours. -/
theorem right_after (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (A : Alone r α c v i)
    (hvt : v < t) (htT : t < T) (hN : ¬ Foreign r α c (v + 1) t) : ¬ WrongAt r α c t := by
  have hi := A.last.1
  have h2 : v ≤ T := by omega
  obtain ⟨Ξ, κ, B, near, mute, hκ, hne⟩ := A.start F hK h1 (by omega)
  have own : ∀ k, v < k → k < t → ∀ g, LastSignal r α c k g → OwnRank r α c k g := fun k k1 k2 g L => by
    by_contra h; exact hN ⟨k, g, k1, k2, L, h⟩
  have key : ∀ k, v + 1 ≤ k → k ≤ t → Before r α c v i Ξ κ k ∨
      ∃ X, ((∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i) ∧ Serving r α c v i X k) ∨ Rowed r α c X k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => .inl B
    | succ k hk ih =>
      intro hkt
      have hO := own k hk hkt
      have serve : ∀ {X}, (∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i) → Serving r α c v i X k →
          ((∀ g, Foll w.1.n (plc r α c v g).1 → g ≠ i → below w.1.col g ≠ below w.1.col i) ∧ Serving r α c v i X (k + 1)) ∨
            Rowed r α c X (k + 1) := fun hc S =>
        (serving_next F hK h1 h2 (by omega) (by omega) hi hc hO S).imp (fun h => ⟨hc, h⟩) fun h => rowed_next F hK (by omega) (by omega) hO h
      rcases ih (by omega) with h | ⟨X, ⟨hc, S⟩ | R⟩
      · rcases before_next F hK h1 h2 (by omega) (by omega) hi hO near mute hκ hne h with h | ⟨X, hc, S⟩
        · exact .inl h
        · exact .inr ⟨X, serve hc S⟩
      · exact .inr ⟨X, serve hc S⟩
      · exact .inr ⟨X, .inr (rowed_next F hK (by omega) (by omega) hO R)⟩
  rintro ⟨f, hf, hM, ⟨β, p, hp, off⟩, hno⟩
  rcases key t hvt le_rfl with h | ⟨X, ⟨-, S⟩ | R⟩
  · exact off (h.lead β p hp).1
  · obtain ⟨⟨β, p, hp, ho, R⟩, -⟩ := signal_right F h1 h2 (by omega) htT S (foll_at F (show s ≤ t by omega) htT.le h1 h2 hf) hM ⟨β, p, hp, off⟩
    exact hno β p hp ho R
  · exact off (R.lead β p hp).1

/-- **What is pending at a foreign rank**: a last signal is read at the time `v` under a foreign rank by some `i`, and another follower is on its way, or
some leader is on its way out: it is still on its base column and its target is not. -/
def Pending (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v : ℕ) : Prop :=
  ∃ i, LastSignal r α c v i ∧ ¬ OwnRank r α c v i ∧
    ((∃ g, Foll w.1.n (plc r α c v g).1 ∧ g ≠ i ∧ tgt r α c v g ≠ plc r α c v g) ∨
      ∃ β p, Leads (plc r α c v) β p ∧ (plc r α c v p).1 = β ∧ (tgt r α c v p).1 ≠ β)

/-- **A close pair needs an old move at its foreign rank**, two colours: of another follower, or of a leader on its way out. -/
theorem close_needs (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (h1 : s ≤ v) (h2 : t < T) (C : Close r α c v t) :
    Pending r α c v := by
  obtain ⟨i, L, hF⟩ := C.foreign
  refine ⟨i, L, hF, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2⟩ := hno
  exact right_after F hK h1 ⟨L, hF, n1, fun β p hp => n2 β p hp (L.2.2 β p hp)⟩ C.lt h2 C.own C.wrong

end runs

/-! ## Runs from a frame -/

section late

/-- **Late in a stretch no close pair starts at a foreign rank with an old move pending**, two colours: OPEN, and equivalent to `NoClose`. -/
def NoPendingClose : Prop := Late fun _ _ r α c _ m T => ∀ v t, m ≤ v → t < T → Pending r α c v → ¬ Close r α c v t

/-- **`NoClose` is a statement about old moves**: it says the same as `NoPendingClose`.  Both are open. -/
theorem noClose_iff_pending : NoClose ↔ NoPendingClose := by
  constructor
  · exact fun h => Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E _ O v t v1 t1 _ => O v t ((epochs_le E).trans v1) t1
  · refine fun h => Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK a E _ O v t v1 t1 C => ?_
    have a1 := epochs_le E
    exact O v t (a1.trans v1) t1 (close_needs F hK (a.trans (a1.trans v1)) t1 C) C

end late

end SevenNoClose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
