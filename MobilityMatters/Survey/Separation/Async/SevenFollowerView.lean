module

public import MobilityMatters.Survey.Separation.Async.SevenAfterFinal

@[expose] public section

/-!
# Seventh revision for `separation/async`: the first last view of a follower (odd `n ≥ 7`)

Hub task 7276, continues task 7265 (`Async/SevenAfterFinal.lean`), items 1 and 6 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own
revised program**, the seventh revision (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is
right or wrong.  No survey row is booked.

`SevenAfterFinal.last_view_ends` treats a last view of the resting leader, if two followers have its colour.  Here the view is one of a
**follower** `i`, and one follower of the leader's colour is enough, for a view of the leader too.  Heights are in units of the spacing.

**The answer for a follower.**  After a call of a follower at distance at least 3 (the second phase, with the fixed height `Z`), a last view
of `i` says: the leader is **on** `(0, Z)`, whether it rests or not; every other follower at distance at least 2 rests on its row, and the
nearest ones are at most `1/4` below.  The view says less about `i` itself: it is at most `1/4` below the row of **some** colour.

* **`i` at home** (`AtHome`: at most `1/4` below its right row; always so at distance 2).  Then the view says all that a view of the leader
  says.  If moreover the leader rests and the nearest followers `Fit`, the start ends within `N` epochs, `1/4 ≤ N δ/α`.
* **`i` not at home.**  Then no own colour makes the leader's view sound, the places are not in order, and a look of the leader leads it
  `1/2` sideways: a break.  Nothing is proved about what follows.

**Hypotheses, not proved**: `Dropped`, `Quiet` up to the view, `FarCall`, that the robot has a last view; for the end of the start also
`AtHome`, that the leader rests, and `Fit`.  Nothing here says that a run reaches them, one by one or together.

| source | Lean | status |
|---|---|---|
| ours: a sound view of any robot, the leader on the middle column, is one under `Z` with the leader on `(0, Z)` | `SevenFollowerView.sound_height` | PROVED for odd `n ≥ 7`, in the second phase |
| ours, on p. 188, final phase: what a last view of a follower says | `SevenFollowerView.foll_rows` | PROVED (same) |
| ours: the follower at home: as after a view of the leader | `SevenFollowerView.home_rows`, `home_two` | PROVED (same) |
| ours: the follower not at home: the leader's view is not sound, the places are not in order | `SevenFollowerView.lost_view`, `lost_order` | PROVED (same) |
| ours: then the leader's destination is `1/2` sideways | `SevenFollowerView.lost_break` | PROVED (same) |
| ours: places in order are sound, also if a colour has one robot | `SevenFollowerView.order_sound` | PROVED for odd `n ≥ 5`, the leader on the middle column |
| ours: `Slack` is kept and ends, with one follower of the leader's colour | `SevenFollowerView.slack_leader`, `slack_back`, `slack_evt`, `slack_over` | PROVED for odd `n ≥ 7` |
| ours: the start ends after a last view of the resting leader | `SevenFollowerView.lead_view_ends` | PROVED under `Dropped`, `Quiet`, `FarCall`, `Fit` |
| ours: the same for a follower at home, and the break if it is not | `SevenFollowerView.foll_view_ends` | PROVED under the hypotheses named above |
| ours: `N = 30 * epochs` is enough | `SevenFollowerView.epochs_enough` | PROVED (also: the width bound of `SevenRowRest.budget`) |
| ours: a leader with a pending target at the first last view: what follows | none | NOT STATED, open; only its place is known |
| ours: every first last view leads to the end of the start | none | NOT STATED, open |

## The proof

* **The leader's height.**  The gate of `i` is open, so the places are sound for some colours.  One of the two followers at distance 2 is not
  `i`, and it is on its row under `Z`.  In a service this and the leader's place give the height `Z`; in a final phase a wrong height would put
  it and a nearest follower off their rows, with one colour, and the farther one would not be a closest one of it.
* **The reading** of `i` has the height `Z` by the same argument.
* **Not at home.**  A sound view of the leader is one under `Z`; in it `i` is on `Z`, on its right row, or at most `1/4` below it.
* **One follower of the leader's colour.**  `SevenAfterFinal` replaces the leader's colour by that of the followers that are off and uses the
  accepted lemmas for teams, in which each colour has two robots.  Here the rule of the leader is followed directly: its view has one
  reading, its own height, it is legitimate since the leader does not see itself, and no call is complete.  `slack_back`, `slack_look`,
  `slack_evt` and `slack_over` follow the proofs of that file line by line elsewhere; it is not edited.

## The search that came first

Own random walks with the literal rules in exact arithmetic (cyclotomic field, no tolerance; states with too large numbers are thrown), two
colours, about 7 CPU-minutes; random, so not complete.

* **From an idle level row** (a run from a frame has this start), `n = 7`: 231 walks, 207 first last views, 122 of them of a follower, all in
  a state already clean.  Some are views of the level row itself, which is the first phase.
* **Planted** second phases, `n = 7` and `n = 9`, which say nothing about what a run reaches.  Leader at rest, viewer at home, `Fit`: all
  ended clean.  Viewer not at home: the leader's view was never sound, and with the leader at rest all ended in a complete break.
  Not `Fit`: some clean, most in a complete break.  Leader with a pending target: most ended in a complete break, also with `Fit`.
* **Planted** dropped rows with old targets, `n = 7`: 7604 walks, 446 thrown, 2 last views, both with a pending target of the leader, both
  ended in a complete break.
* **Control**: the homecoming of task 7160 (`n = 6`) was met by the same code 761 and 790 times with two seeds.

The theorems do not use the search.

## What is left (a flat list)

1. The leader has a pending target at the first last view: whether a run from a frame reaches this in the second phase, and what follows.
2. The follower with the view is not at home: whether a run reaches this, and that the start then ends in a complete break.
3. Nearest followers that do not `Fit` (`Async/SevenQuarterOther.lean`), and a first last view in the first phase.
4. `ColumnFixed` for odd `n ≥ 7`.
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

namespace SevenFollowerView

open Settle (Cells same_lead inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event Toward completes_aims epochs_falls part_le_max)
open SevenRow (offs_mid)
open SevenRowRest (cells_run Dropped)
open SevenSideEnds (foll_of onCol_of own_zero)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View view_lead view_gate)
open SevenColumnFirst (view_insert)
open SevenColumnHeight (Evt Team' geo hts col_dist FixedAt FarCall fixed_of)
open SevenHeightFinal (LastView)
open SevenHeightLoss
open SevenAfterFinal
open Six.Service (InOrder)

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g o : Fin n} {col : Fin n → Fin m} {Ξ Ξ' ρ Z q σ v : ℝ}
  {Q S : GridView m} {s z : ℝ × ℝ} {c c' : Fin m}

/-! ## What a sound view says while the leader is on the middle column -/

/-- **A sound view in the second phase, the leader on the middle column**: whoever looks and whatever colours the view has for the robot
itself and for the leader, the leader is at the height `Z`, and the places are those of a service or of a final phase under `Z`. -/
theorem sound_height (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l) (x0 : (x l).1 = 0)
    (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l)) (hV : View col x i v S) (hS : Sound n (palette col) S) :
    x l = (0, Z) ∧ (InService n (palette col) S (Z - v) ∨ InFinal n (palette col) S (Z - v)) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  set G := geo ho hn col hle with hG
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have dist : ∀ f (h : f ≠ l), |(x f).1| = |G.u ⟨f, h⟩| := fun f h => col_dist ho hn col hle hc (inn f h) h
  have ne_0 : ∀ {u : ℝ}, Foll n u → u ≠ 0 := fun hu e' => hu 0 hb (by rw [e']; unfold Near; norm_num)
  have mem : ∀ g, g ≠ l → g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ S := fun g hg hgi => by
    obtain ⟨c, h1, h2⟩ := hV.all g
    rwa [h2 (inn g hg) hgi] at h1
  have onc : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hf => by
    obtain ⟨j, h1, -⟩ := hV.back q hq
    have hj : j ≠ l := by
      rintro rfl
      exact ne_0 hf (by rw [h1]; exact x0)
    rw [h1]; exact onCol_of h5 hc (inn j hj)
  have pick : ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 3 → ∃ f, f ≠ i ∧ ∃ h : f ≠ l, |G.u ⟨f, h⟩| = d := fun d hd => by
    obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) d hd
    obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) d hd
    by_cases hfi : f.1 = i
    · refine ⟨g.1, fun h => ?_, g.2, g2⟩
      have : f = g := Subtype.ext (hfi.trans h.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, hfi, f.2, f2⟩
  obtain ⟨f, hfi, hf, f2⟩ := pick 2 (.inr (.inl rfl))
  obtain ⟨g, hgi, hg, g1⟩ := pick 1 (.inl rfl)
  have xf : (x f).2 = rowOf col Z f := h2.1 ⟨f, hf⟩ f2
  have xg : (x g).2 ≤ rowOf col Z g := h2.2.1 ⟨g, hg⟩ g1
  have hrf := rowOf_le col Z f
  -- the leader is not below `Z`
  have hp : Z ≤ (x l).2 := by
    rcases h2.2.2 with ⟨g, a, a', -, -, -, ⟨r1, r2⟩, -⟩ | ⟨a, -, t, -, ⟨h, -⟩ | ⟨-, -, -, h, -⟩⟩
    · have hA := (G.pos g (G.r g) (G.rank g).1 (G.rank g).2).1
      have hsg : G.sg g ≠ 0 := by rcases G.side g with h | h <;> rw [h] <;> norm_num
      rw [x0] at r1
      have := (mul_eq_zero.1 r1.symm).resolve_right (mul_ne_zero hsg hA.ne')
      rw [r2, this]; linarith
    · rw [x0, mul_zero] at h; norm_num at h
    · exact h x0
  obtain ⟨cl, hcl, -⟩ := hV.all l
  obtain ⟨-, Ξ, hS⟩ := hS
  have rows : ∀ g, rowOf col Z g - rowOf col (Ξ + v) g = Z - (Ξ + v) := fun g => by unfold rowOf row; ring
  rcases hS with hS | hS
  · -- a service
    obtain ⟨-, hgood, hr⟩ := id hS
    have e1 : (x l).2 - v = Ξ := reach_mid ho hV.pal onc (hr 0 hb _ hcl hl.2) x0
    have e2 : Ξ = Z - v := by
      rcases hgood _ (mem f hf hfi) (foll_of (inn f hf)) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
      · have h : (x f).2 - v = Ξ := h
        linarith
      · have h : (x f).2 - v = Ξ - ((rk (palette col) (col f) : ℕ) + 1 / 2) := h
        have h' : rowOf col Z f = Z - ((rk (palette col) (col f) : ℕ) + 1 / 2) := rfl
        linarith
      · exfalso
        obtain rfl := (base_odd ho).1 hb'
        obtain ⟨j, hj, -⟩ := hV.back l' hl'
        have hjl : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, by rw [hj] at hw'; exact hw'⟩) hl
        refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn f hf)) (foll_of (inn f hf)) (rk_pos (mem_palette col f)) (rk_le _ _) Ξ).2.2 ?_
        have h : l'.1 = sig n (palette col).card 0 Ξ (x f).1 (rk (palette col) (col f)) := h
        rw [← h, hj, hjl]; exact x0
    exact ⟨Prod.ext x0 (by show (x l).2 = Z; linarith), .inl (e2 ▸ hS)⟩
  · -- a final phase
    obtain ⟨hF1, hF2⟩ := id hS
    have offv : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = (x g).2 - rowOf col (Ξ + v) g := fun g => by
      show (x g).2 - v - (Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2)) = (x g).2 - (Ξ + v - ((rk (palette col) (col g) : ℕ) + 1 / 2))
      ring
    have hZ : Ξ + v = Z := by
      by_contra hne
      have rf := rows f
      have rg := rows g
      have nf : (x f).2 ≠ rowOf col (Ξ + v) f := fun h => hne (by linarith)
      obtain ⟨hcol, ⟨b, -, -, -, -, hb', hcl', hsg⟩, -⟩ := (hF1 _ (mem f hf hfi) (foll_of (inn f hf))).2 (by rw [offv]; exact sub_ne_zero.2 nf)
      obtain rfl := (base_odd ho).1 hb'
      have lf : (x f).2 < rowOf col (Ξ + v) f := by
        rcases hsg with ⟨h, -⟩ | ⟨-, h⟩
        · rw [offv] at h; linarith
        · exact absurd (own_zero _) h
      have ng : (x g).2 ≠ rowOf col (Ξ + v) g := ne_of_lt (by linarith)
      have := hcl' _ (mem g hg hgi) (foll_of (inn g hg)) (hcol _ (mem g hg hgi) (foll_of (inn g hg)) (by rw [offv]; exact sub_ne_zero.2 ng))
      have : |(x f).1 - 0| ≤ |(x g).1 - 0| := this
      rw [sub_zero, sub_zero, dist f hf, dist g hg, f2, g1] at this
      norm_num at this
    have low : (x l).2 - v ≤ Ξ := by
      rcases hF2 0 hb _ hcl hl.2 with ⟨-, -, h⟩ | h | ⟨-, -, h, -⟩ | ⟨-, h | ⟨-, -, -, h⟩⟩
      · have h : (x l).2 - v = Ξ - ((rk (palette col) cl : ℕ) + 1 / 2) := h
        have : (0 : ℝ) ≤ (rk (palette col) cl : ℕ) := Nat.cast_nonneg _
        linarith
      · exact (congrArg Prod.snd h : (x l).2 - v = Ξ).le
      · exact h
      · exact (reach_mid ho hV.pal onc h x0 : (x l).2 - v = Ξ).le
      · exact h
    have e2 : Ξ = Z - v := by linarith
    exact ⟨Prod.ext x0 (by show (x l).2 = Z; linarith), .inr (e2 ▸ hS)⟩

/-! ## A last view of a follower -/

/-- **A last view of the follower `i` in the second phase**, whether the leader rests or not.  The leader is on `(0, Z)`; the other followers
at distance at least 2 rest on their rows under `Z`, the nearest ones are at most `1/4` below, and those that are off have one colour.
The follower `i` itself is at most `1/4` below the row of **some** colour `c`, which it takes for its own; if it is not on this row, the
others that are off have the colour `c` and are at the same distance. -/
theorem foll_rows (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l)) (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l))
    (hil : i ≠ l) (hV : LastView col x i) : x l = (0, Z) ∧
      (∀ f, f ≠ l → f ≠ i → 1 ≤ |(x f).1| ∧ (y f).2 ≤ (x f).2 ∧ rowOf col Z f - 1 / 4 ≤ (x f).2 ∧ (x f).2 ≤ rowOf col Z f ∧
        (|(x f).1| = 1 ∨ (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f)) ∧
      (∀ f g, f ≠ l → g ≠ l → f ≠ i → g ≠ i → (x f).2 ≠ rowOf col Z f → (x g).2 ≠ rowOf col Z g → col g = col f) ∧
      ∃ c ∈ palette col, (row Z (rk (palette col) c) - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ row Z (rk (palette col) c)) ∧
        ((x i).2 ≠ row Z (rk (palette col) c) → ∀ f, f ≠ l → f ≠ i → (x f).2 ≠ rowOf col Z f → col f = c ∧ |(x i).1| = |(x f).1|) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  set G := geo ho hn col hle with hG
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have dist : ∀ f (h : f ≠ l), |(x f).1| = |G.u ⟨f, h⟩| := fun f h => col_dist ho hn col hle hc (inn f h) h
  obtain ⟨hv0, ⟨hi, -⟩ | ⟨-, Q, hQ, hG', c, hcK, Ξ, hR⟩⟩ := hV
  · exact absurd (inn i hil) hi
  have x0 : (x l).1 = 0 := hv0 0 l hl
  obtain ⟨S, hVS, hS⟩ := view_gate hQ hG'
  obtain ⟨hx, -⟩ := sound_height ho hn hle hc hl x0 h2 hVS hS
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  rw [hT] at hR
  obtain ⟨⟨⟨-, hall, -⟩, hlone⟩, -⟩ := hR
  set W := Ξ + (x i).2 with hW
  have mem : ∀ j, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c) Q := fun j hj => Finset.mem_insert_of_mem (hQ.mem hj)
  have offv : ∀ j, off (palette col) Ξ (lower (x i).2 x j, col j) = (x j).2 - rowOf col W j := fun j => by
    show (x j).2 - (x i).2 - (Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2)) = (x j).2 - (Ξ + (x i).2 - ((rk (palette col) (col j) : ℕ) + 1 / 2))
    ring
  have offi : off (palette col) Ξ (((x i).1, (0 : ℝ)), c) = (x i).2 - row W (rk (palette col) c) := by
    show (0 : ℝ) - (Ξ - ((rk (palette col) c : ℕ) + 1 / 2)) = (x i).2 - (Ξ + (x i).2 - ((rk (palette col) c : ℕ) + 1 / 2))
    ring
  -- what a follower that is off says
  have call : ∀ p ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n p.1.1 → off (palette col) Ξ p ≠ 0 → off (palette col) Ξ p < 0 ∧
      ∀ p' ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n p'.1.1 → p'.2 = p.2 → |p.1.1| ≤ |p'.1.1| := fun p hp hf h => by
    obtain ⟨b, hb', hcl, hsg⟩ := (hall p hp hf).2 h
    obtain rfl := (base_odd ho).1 hb'
    refine ⟨?_, fun p' hp' hf' hcp => ?_⟩
    · rcases hsg with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (own_zero _) h
    · have := hcl p' hp' hf' hcp
      rwa [sub_zero, sub_zero] at this
  have F1 : ∀ g, g ≠ l → g ≠ i → (x g).2 ≠ rowOf col W g → (x g).2 < rowOf col W g ∧
      ∀ f, f ≠ l → f ≠ i → col f = col g → |(x g).1| ≤ |(x f).1| := fun g hg hgi h => by
    obtain ⟨a, b⟩ := call _ (mem g hgi) (foll_of (inn g hg)) (by rw [offv]; exact sub_ne_zero.2 h)
    rw [offv] at a
    exact ⟨by linarith, fun f hf hfi hcf => b _ (mem f hfi) (foll_of (inn f hf)) hcf⟩
  have F2 : ∀ f g, f ≠ l → g ≠ l → f ≠ i → g ≠ i → (x f).2 ≠ rowOf col W f → (x g).2 ≠ rowOf col W g → col g = col f :=
    fun f g hf hg hfi hgi h h' => hlone _ (mem g hgi) _ (mem f hfi) (foll_of (inn g hg)) (foll_of (inn f hf))
      (by rw [offv]; exact sub_ne_zero.2 h') (by rw [offv]; exact sub_ne_zero.2 h)
  -- the height that is read
  have hWZ : W = Z := by
    by_contra hne
    have pick : ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 3 → ∃ f, f ≠ i ∧ ∃ h : f ≠ l, |G.u ⟨f, h⟩| = d := fun d hd => by
      obtain ⟨f, f1, f2⟩ := G.ex 1 (.inl rfl) d hd
      obtain ⟨g, g1, g2⟩ := G.ex (-1) (.inr rfl) d hd
      by_cases hfi : f.1 = i
      · refine ⟨g.1, fun h => ?_, g.2, g2⟩
        have : f = g := Subtype.ext (hfi.trans h.symm)
        rw [this, g1] at f1; norm_num at f1
      · exact ⟨f.1, hfi, f.2, f2⟩
    obtain ⟨f, hfi, hf, f2⟩ := pick 2 (.inr (.inl rfl))
    obtain ⟨g, hgi, hg, g1⟩ := pick 1 (.inl rfl)
    have xf : (x f).2 = rowOf col Z f := h2.1 ⟨f, hf⟩ f2
    have xg : (x g).2 ≤ rowOf col Z g := h2.2.1 ⟨g, hg⟩ g1
    have rows : ∀ g, rowOf col Z g - rowOf col W g = Z - W := fun g => by unfold rowOf row; ring
    have rf := rows f
    have rg := rows g
    have nf : (x f).2 ≠ rowOf col W f := fun h => hne (by linarith)
    have lf := (F1 f hf hfi nf).1
    have ng : (x g).2 ≠ rowOf col W g := ne_of_lt (by linarith)
    have := (F1 f hf hfi nf).2 g hg hgi (F2 f g hf hg hfi hgi nf ng)
    rw [dist f hf, dist g hg, f2, g1] at this
    norm_num at this
  rw [hWZ] at F1 F2 offv offi
  refine ⟨hx, fun f hf hfi => ?_, F2, c, hcK, ?_, fun hne f hf hfi hfo => ?_⟩
  · have b1 : (y f).2 ≤ (x f).2 := hB.yx ⟨f, hf⟩
    have b2 := (hall _ (mem f hfi) (foll_of (inn f hf))).1
    rw [offv] at b2
    have b2 := (abs_le.1 b2).1
    have b3 : (x f).2 ≤ rowOf col Z f := by
      by_cases h : (x f).2 = rowOf col Z f
      · exact h.le
      · exact (F1 f hf hfi h).1.le
    have far : 2 ≤ |G.u ⟨f, hf⟩| → (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f := fun h => by
      have : rowOf col Z f ≤ (y f).2 := hB.tgt ⟨f, hf⟩ h
      exact ⟨by linarith, by linarith⟩
    rw [dist f hf]
    refine ⟨?_, b1, by linarith, b3, ?_⟩
    · rcases G.cols ⟨f, hf⟩ with h | h | h <;> linarith
    · rcases G.cols ⟨f, hf⟩ with h | h | h
      · exact .inl h
      · exact .inr (far h.ge)
      · exact .inr (far (by linarith))
  · have b := (hall _ (Finset.mem_insert_self _ _) (foll_of (inn i hil))).1
    rw [offi] at b
    have b := (abs_le.1 b).1
    refine ⟨by linarith, ?_⟩
    by_cases h : (x i).2 = row Z (rk (palette col) c)
    · exact h.le
    · have := (call _ (Finset.mem_insert_self _ _) (foll_of (inn i hil)) (by rw [offi]; exact sub_ne_zero.2 h)).1
      rw [offi] at this; linarith
  · have hi' : off (palette col) Ξ (((x i).1, (0 : ℝ)), c) ≠ 0 := by rw [offi]; exact sub_ne_zero.2 hne
    have hf' : off (palette col) Ξ (lower (x i).2 x f, col f) ≠ 0 := by rw [offv]; exact sub_ne_zero.2 hfo
    have hcf : col f = c := hlone _ (mem f hfi) _ (Finset.mem_insert_self _ _) (foll_of (inn f hf)) (foll_of (inn i hil)) hf' hi'
    exact ⟨hcf, le_antisymm ((call _ (Finset.mem_insert_self _ _) (foll_of (inn i hil)) hi').2 _ (mem f hfi) (foll_of (inn f hf)) hcf)
      ((call _ (mem f hfi) (foll_of (inn f hf)) hf').2 _ (Finset.mem_insert_self _ _) (foll_of (inn i hil)) hcf.symm)⟩

/-- **The follower `i` is at home** under `Z`: at most `1/4` below its right row. -/
def AtHome (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Z : ℝ) (i : Fin n) : Prop := rowOf col Z i - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ rowOf col Z i

/-- **A last view of a follower that is at home says the same as one of the leader** (`SevenAfterFinal.view_rows`). -/
theorem home_rows (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l)) (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l))
    (hil : i ≠ l) (hV : LastView col x i) (hH : AtHome col x Z i) :
      (∀ f, f ≠ l → 1 ≤ |(x f).1| ∧ (y f).2 ≤ (x f).2 ∧ rowOf col Z f - 1 / 4 ≤ (x f).2 ∧ (x f).2 ≤ rowOf col Z f ∧
        (|(x f).1| = 1 ∨ (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f)) ∧
      ∀ f g, f ≠ l → g ≠ l → (x f).2 ≠ rowOf col Z f → (x g).2 ≠ rowOf col Z g → col g = col f := by
  obtain ⟨-, h1, h3, c, hcK, ⟨a1, a2⟩, h4⟩ := foll_rows ho hn hle hc hl hB h2 hil hV
  obtain ⟨b1, b2⟩ := hH
  have hci : c = col i := by
    have b1 : Z - ((rk (palette col) (col i) : ℕ) + 1 / 2) - 1 / 4 ≤ (x i).2 := b1
    have b2 : (x i).2 ≤ Z - ((rk (palette col) (col i) : ℕ) + 1 / 2) := b2
    have a1 : Z - ((rk (palette col) c : ℕ) + 1 / 2) - 1 / 4 ≤ (x i).2 := a1
    have a2 : (x i).2 ≤ Z - ((rk (palette col) c : ℕ) + 1 / 2) := a2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (rk (palette col) c : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast rk_lt (mem_palette col i) h
      linarith
    · have : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) c := by exact_mod_cast rk_lt hcK h
      linarith
  subst hci
  refine ⟨fun f hf => ?_, fun f g hf hg h h' => ?_⟩
  · by_cases hfi : f = i
    · subst hfi
      have d := col_dist ho hn col hle hc ((inner_ne ho (by omega) hc hl).2 hf) hf
      have e1 : (y f).2 ≤ (x f).2 := hB.yx ⟨f, hf⟩
      have far : 2 ≤ |(geo ho hn col hle).u ⟨f, hf⟩| → (x f).2 = rowOf col Z f ∧ (y f).2 = rowOf col Z f := fun h => by
        have : rowOf col Z f ≤ (y f).2 := hB.tgt ⟨f, hf⟩ h
        exact ⟨by linarith, by linarith⟩
      rw [d]
      refine ⟨?_, e1, b1, b2, ?_⟩
      · rcases (geo ho hn col hle).cols ⟨f, hf⟩ with h | h | h <;> linarith
      · rcases (geo ho hn col hle).cols ⟨f, hf⟩ with h | h | h
        · exact .inl h
        · exact .inr (far h.ge)
        · exact .inr (far (by linarith))
    · exact h1 f hf hfi
  · by_cases hfi : f = i
    · subst hfi
      by_cases hgf : g = f
      · rw [hgf]
      · exact (h4 h g hg hgf h').1
    · by_cases hgi : g = i
      · subst hgi
        exact (h4 h' f hf hfi h).1.symm
      · exact h3 f g hf hg hfi hgi h h'

/-- A follower at distance 2 is at home in the second phase. -/
theorem home_two (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l)) (hil : i ≠ l) (hi : |(x i).1| = 2) : AtHome col x Z i := by
  have d := col_dist ho hn col hle hc ((inner_ne ho (by omega) hc hl).2 hil) hil
  have : (x i).2 = rowOf col Z i := h2.1 ⟨i, hil⟩ (d ▸ hi)
  unfold AtHome; rw [this]; constructor <;> linarith

/-- **If a follower with a last view is not at home, the leader has no sound view**, whatever colour it takes for its own. -/
theorem lost_view (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l)) (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l))
    (hil : i ≠ l) (hV : LastView col x i) (hH : ¬ AtHome col x Z i) (hVl : View col x l v S) : ¬ Sound n (palette col) S := fun hS => by
  have h5 : 5 ≤ n := by omega
  obtain ⟨hx, -, -, c, hcK, ⟨-, a2⟩, -⟩ := foll_rows ho hn hle hc hl hB h2 hil hV
  have x0 : (x l).1 = 0 := by rw [hx]
  have hin : Inner n (x i).1 := (inner_ne ho h5 hc hl).2 hil
  have hmem : (((x i).1, (x i).2 - v), col i) ∈ S := by
    obtain ⟨c, h1, h2⟩ := hVl.all i
    rwa [h2 hin hil] at h1
  have hlow : (x i).2 ≤ Z - 3 / 2 := a2.trans (SevenColumnHeight.row_le (rk_pos hcK))
  rcases (sound_height ho hn hle hc hl x0 h2 hVl hS).2 with ⟨-, hgood, -⟩ | ⟨hF, -⟩
  · rcases hgood _ hmem (foll_of hin) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
    · have h : (x i).2 - v = Z - v := h
      linarith
    · have h : (x i).2 - v = Z - v - ((rk (palette col) (col i) : ℕ) + 1 / 2) := h
      have h' : (x i).2 = rowOf col Z i := by show _ = Z - ((rk (palette col) (col i) : ℕ) + 1 / 2); linarith
      exact hH (by unfold AtHome; rw [h']; constructor <;> linarith)
    · obtain rfl := (base_odd ho).1 hb'
      obtain ⟨j, hj, -⟩ := hVl.back l' hl'
      have hjl : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb', by rw [hj] at hw'; exact hw'⟩) hl
      refine (SevenRow.sig_circle ho (onCol_of h5 hc hin) (foll_of hin) (rk_pos (mem_palette col i)) (rk_le _ _) (Z - v)).2.2 ?_
      have h : l'.1 = sig n (palette col).card 0 (Z - v) (x i).1 (rk (palette col) (col i)) := h
      rw [← h, hj, hjl]; exact x0
  · have offi : off (palette col) (Z - v) (((x i).1, (x i).2 - v), col i) = (x i).2 - rowOf col Z i := by
      show (x i).2 - v - (Z - v - ((rk (palette col) (col i) : ℕ) + 1 / 2)) = (x i).2 - (Z - ((rk (palette col) (col i) : ℕ) + 1 / 2))
      ring
    obtain ⟨b1, b2⟩ := hF _ hmem (foll_of hin)
    rw [offi] at b1 b2
    have b1 := (abs_le.1 b1).1
    refine hH ⟨by linarith, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨-, ⟨b, -, -, -, -, hb', -, hsg⟩, -⟩ := b2 (by linarith : (x i).2 - rowOf col Z i > 0).ne'
    obtain rfl := (base_odd ho).1 hb'
    rcases hsg with ⟨h', -⟩ | ⟨-, h'⟩
    · rw [offi] at h'; linarith
    · exact absurd (own_zero _) h'

/-- **Places in order with the leader on the middle column are sound.**  Unlike `Six.Service.inOrder_sound` this does not ask that every
colour has two robots. -/
theorem order_sound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (x0 : (x l).1 = 0) (hC : InOrder col x y Ξ) :
    Sound n (palette col) (Finset.univ.image fun j => (x j, col j)) := by
  refine ⟨fun b hb q hq hw => ?_, Ξ, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    obtain rfl := (base_odd ho).1 hb
    have : j = l := lead_one hn hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    subst this
    show Near (x j).1 0 ∧ ¬ Outside 0 (x j).1
    rw [x0]
    constructor
    · unfold Near; norm_num
    · unfold Outside; rw [ite_eq_left rfl]; norm_num
  · rcases hC with ⟨⟨hS, hO⟩ | hF, hL⟩
    · exact .inl (Five.orderly_inService hS hO)
    · obtain ⟨h1, h2⟩ := Five.orderly_inFinal hF
      refine .inr ⟨h1, fun b hb q hq hw => ?_⟩
      rcases h2 b hb q hq hw with a | a | a | ⟨a, a' | ⟨c1, c2, c3⟩⟩
      · exact .inl a
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl a))
      · exact .inr (.inr (.inr ⟨a, .inl a'⟩))
      · refine .inr (.inr (.inr ⟨a, .inr ⟨c1, c2, ?_, c3⟩⟩))
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        exact hL b j ⟨hb, hw⟩ (fun f hf => c1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)) hf) c2

/-- Then the places are in order under no height and for no targets. -/
theorem lost_order (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l)) (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l))
    (hil : i ≠ l) (hV : LastView col x i) (hH : ¬ AtHome col x Z i) (y' : Fin n → ℝ × ℝ) (Ξ : ℝ) : ¬ InOrder col x y' Ξ := fun hO => by
  have hx := (foll_rows ho hn hle hc hl hB h2 hil hV).1
  refine lost_view ho hn hle hc hl hB h2 hil hV hH (view_lead x l (mem_palette col l)) ?_
  have e1 : (fun j => (x j, if j = l then col l else col j)) = fun j => (x j, col j) := funext fun j => by
    split_ifs with h
    · rw [h]
    · rfl
  rw [e1]
  exact order_sound ho (by omega) hc hl (by rw [hx]) hO

/-- **The leader then breaks at once**: by the literal rule its destination is `1/2` sideways at its height, on its own right. -/
theorem lost_break (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (hB : (geo ho hn col hle).Base ρ Z (hts l x) (hts l y) (x l) (y l)) (h2 : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l))
    (hil : i ≠ l) (hV : LastView col x i) (hH : ¬ AtHome col x Z i) (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 s) : s = (σ / 2, 0) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hx, hrows, -, c, hcK, ⟨-, a2⟩, -⟩ := foll_rows ho hn hle hc hl hB h2 hil hV
  have x0 : (x l).1 = 0 := by rw [hx]
  have low : ∀ j, j ≠ l → (x j).2 ≤ Z - 3 / 2 := fun j hj => by
    by_cases hji : j = i
    · rw [hji]; exact a2.trans (SevenColumnHeight.row_le (rk_pos hcK))
    · exact (hrows j hj hji).2.2.2.1.trans (rowOf_le col Z j)
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, b, hb', -, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ m1
  · exact absurd ⟨_, (waitAt_iff hv).1 h⟩ m2
  · exact absurd hl.2 (h 0 hb)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c', hc', hS⟩, -⟩ | ⟨-, w, ⟨⟨p, hp, hpf, hw⟩, -⟩, hs⟩
  · exact absurd hS (lost_view ho hn hle hc hl hB h2 hil hV hH (view_insert hQ hc'))
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  rw [hT] at hp
  obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
  have hw : (x j).2 - (x l).2 = w := hw
  have := low j hj
  have hxl : (x l).2 = Z := by rw [hx]
  have hw' : w ≤ -(3 / 2) := by linarith
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rw [x0] at hs
  have o0 : offs 0 (0 : ℝ) = 0 := by rw [offs_mid, abs_zero]
  unfold BreakAt at hs
  rw [o0] at hs
  rcases hs with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · norm_num at h
  · linarith
  · rw [hs]; unfold outward; rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]
  · exact absurd ⟨by norm_num, by linarith⟩ h

/-! ## `Slack` without a second follower of the leader's colour

`SevenAfterFinal` proves these statements if two followers have the leader's colour.  One is enough; it exists in every world. -/

/-- The colours of the view of a follower that is off its row: the places are sound if the leader has this colour. -/
theorem slack_sound (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hol : o ≠ l) (hoc : col o = c) (v : ℝ) :
    Sound n (palette col) (Finset.univ.image fun j => (lower v x j, swap col l o j)) := by
  have := order_sound (x := lower v x) (e := e) ho hn hc hl (show (x l).1 = 0 by rw [hS.lead])
    (Six.Service.inOrder_shift v (hS.order ho hn hc hl htw hol hoc))
  rwa [swap_palette htw] at this

/-- **The leader stays.** -/
theorem slack_leader (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hl : Leads x 0 l)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o) (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 s) (hz : Toward q (x l) z s) : z = x l := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have x0 : (x l).1 = 0 := by rw [hS.lead]
  have xl : (x l).2 = Ξ := by rw [hS.lead]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  suffices h : s = ((x l).1, 0) by
    obtain ⟨β, -, -, ez, -⟩ := hz
    rw [ez, h]; unfold partWay
    exact Prod.ext (by simp) (by simp)
  obtain ⟨o, hol, hoo⟩ := id hoff
  have hO := hS.slight hol hoo
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  have none : ∀ b', Base n b' → b' ≠ 0 → False := fun b' h h' => h' ((base_odd ho).1 h)
  -- the followers in the view
  have offv : ∀ Ξ' j, off (palette col) Ξ' (lower (x l).2 x j, col j) = (x j).2 - rowOf col Ξ j - Ξ' := fun Ξ' j => by
    show (x j).2 - (x l).2 - (Ξ' - ((rk (palette col) (col j) : ℕ) + 1 / 2)) = (x j).2 - (Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2)) - Ξ'
    rw [xl]; ring
  have callj : ∀ j, j ≠ l → off (palette col) 0 (lower (x l).2 x j, col j) ≠ 0 → col j = c ∧
      Calls n (palette col) Q 0 (lower (x l).2 x j, col j) 0 := fun j hj h => by
    have hO := hS.slight hj (by rw [offv] at h; exact fun a => h (by rw [a]; ring))
    refine ⟨hO.col_eq, hb, fun q hq hf hcq => ?_, .inl ⟨by rw [offv]; linarith [hO.xhi], own_zero _⟩⟩
    obtain ⟨k, hk, rfl⟩ := (hQ q).1 hq
    have hcq : col k = col j := hcq
    rw [sub_zero, sub_zero]
    exact hO.near k hk (hcq.trans hO.col_eq)
  have pat : OnePattern n (palette col) Q 0 := by
    obtain ⟨g, hg, eg⟩ := htw l
    have g0 : (x g).2 = rowOf col Ξ g := by
      by_contra h
      exact hS.ne ((hS.slight hg h).col_eq.symm.trans eg)
    refine ⟨⟨⟨_, hQ.mem hg, foll_of (inn g hg), ?_⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hC hC' => ?_⟩, fun q hq q' hq' hf hf' h h' => ?_⟩
    · have := offv 0 g
      rw [g0, sub_self, sub_zero] at this
      exact sub_eq_zero.1 this
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      refine ⟨?_, fun h => ⟨0, (callj j hj h).2⟩⟩
      have := hS.bound hj
      rw [offv]
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      obtain ⟨j', hj', rfl⟩ := (hQ q').1 hq'
      have h1 := (callj j hj (by rcases hC.2.2 with h | h; exacts [h.1.ne, h.1.ne'])).1
      have h2 := (callj j' hj' (by rcases hC'.2.2 with h | h; exacts [h.1.ne, h.1.ne'])).1
      exact h1.trans h2.symm
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      obtain ⟨j', hj', rfl⟩ := (hQ q').1 hq'
      exact (callj j hj h).1.trans (callj j' hj' h').1.symm
  -- the height that is read is the height of the leader
  have uniq : ∀ Ξ', OnePattern n (palette col) Q Ξ' → Ξ' = 0 := fun Ξ' hP => by
    obtain ⟨⟨-, hall, -⟩, hlone⟩ := hP
    have distA : ∀ f g, f ≠ l → g ≠ l → off (palette col) Ξ' (lower (x l).2 x f, col f) ≠ 0 →
        off (palette col) Ξ' (lower (x l).2 x g, col g) ≠ 0 → |(x f).1| ≤ |(x g).1| := fun f g hfl hgl h h' => by
      obtain ⟨b, hb', hcl, -⟩ := (hall _ (hQ.mem hfl) (foll_of (inn f hfl))).2 h
      obtain rfl := (base_odd ho).1 hb'
      have := hcl _ (hQ.mem hgl) (foll_of (inn g hgl)) (hlone _ (hQ.mem hgl) _ (hQ.mem hfl) (foll_of (inn g hgl)) (foll_of (inn f hfl)) h' h)
      have : |(x f).1 - 0| ≤ |(x g).1 - 0| := this
      rwa [sub_zero, sub_zero] at this
    have distB : ∀ f g, f ≠ l → g ≠ l → (x f).2 ≠ rowOf col Ξ f → (x g).2 ≠ rowOf col Ξ g → |(x f).1| ≤ |(x g).1| := fun f g hf hg h h' =>
      (hS.slight hf h).near g hg (hS.slight hg h').col_eq
    have pick : ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 3 → ∃ f, f ≠ l ∧ |(x f).1| = d := fun d hd => by
      obtain ⟨f, -, f2⟩ := (geo ho hn col hle).ex 1 (.inl rfl) d hd
      exact ⟨f.1, f.2, by rw [col_dist ho hn col hle hc (inn _ f.2) f.2]; exact f2⟩
    by_contra hD
    obtain ⟨f₁, b1, d1⟩ := pick 1 (.inl rfl)
    obtain ⟨f₂, b2, d2⟩ := pick 2 (.inr (.inl rfl))
    obtain ⟨f₃, b3, d3⟩ := pick 3 (.inr (.inr rfl))
    have cl : ∀ f, off (palette col) Ξ' (lower (x l).2 x f, col f) ≠ 0 ∨ (x f).2 ≠ rowOf col Ξ f := fun f => by
      by_contra h
      push Not at h
      have h1 := h.1
      rw [offv, h.2] at h1
      exact hD (by linarith)
    have A21 := distA f₂ f₁ b2 b1
    have A31 := distA f₃ f₁ b3 b1
    have A32 := distA f₃ f₂ b3 b2
    have B21 := distB f₂ f₁ b2 b1
    have B31 := distB f₃ f₁ b3 b1
    have B32 := distB f₃ f₂ b3 b2
    rw [d2, d1] at A21 B21
    rw [d3, d1] at A31 B31
    rw [d3, d2] at A32 B32
    rcases cl f₁ with a | a <;> rcases cl f₂ with b | b <;> rcases cl f₃ with d | d <;> first
      | exact absurd (A21 b a) (by norm_num)
      | exact absurd (A31 d a) (by norm_num)
      | exact absurd (A32 d b) (by norm_num)
      | exact absurd (B21 b a) (by norm_num)
      | exact absurd (B31 d a) (by norm_num)
      | exact absurd (B32 d b) (by norm_num)
  have legit : Legit n (palette col) Q 0 := fun q _ _ b hC p hp hN => by
    obtain rfl := (base_odd ho).1 hC.1
    obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
    exact absurd (lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hN⟩) hl) hj
  have read : Reading n (palette col) Q 0 ∧ Legit n (palette col) Q 0 := ⟨⟨pat, .inl legit, fun Ξ' h _ => (uniq Ξ' h).le⟩, legit⟩
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, b, hb', -, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ m1
  · exact absurd ⟨_, (waitAt_iff hv).1 h⟩ m2
  · exact absurd hl.2 (h 0 hb)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨-, hs⟩ | ⟨hno, -⟩
  swap
  · -- the view is sound
    refine absurd ⟨col o, mem_palette col o, ?_⟩ hno
    convert slack_sound hS ho h5 hc hl htw hol hO.col_eq (x l).2 using 1
    ext q
    have e0 : lower (x l).2 x l = ((x l).1, 0) := Prod.ext rfl (sub_self _)
    constructor
    · intro hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [swap_self, e0]⟩
      · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [swap_of hj]⟩
    · intro hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      by_cases hj : j = l
      · rw [hj, swap_self, e0]; exact Finset.mem_insert_self _ _
      · rw [swap_of hj]; exact Finset.mem_insert_of_mem (hQ.mem hj)
  rcases hs with ⟨-, hs⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, ⟨⟨_, b', hb1, hb2, -⟩, -⟩ | ⟨-, ⟨-, Ξ', ⟨hR, -⟩, hs⟩ | ⟨hno, -⟩⟩⟩⟩
  · exact hs
  · exfalso
    rcases h with h | ⟨_, -, b', hb1, hb2, -⟩
    · unfold Outside at h; rw [ite_eq_left rfl, x0] at h; norm_num at h
    · exact none b' hb1 hb2
  · exact (none b' hb1 hb2).elim
  · rw [hT] at hR hs
    obtain rfl := uniq Ξ' hR.1
    rcases hs with ⟨h | ⟨b', hb1, hb2, -⟩, -⟩ | ⟨-, ⟨⟨k, ⟨q, hq, hf, -, h⟩, -⟩, -⟩ | ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, hs⟩⟩⟩
    · exact absurd x0 h
    · exact (none b' hb1 hb2).elim
    · exfalso
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      have hbd := hS.bound hj
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · rw [offv] at h; linarith [hbd.1]
      · exact h (own_zero _)
    · exact absurd rfl h
    · exact hs
  · rw [hT] at hno
    exact absurd ⟨0, read⟩ hno

/-- **A follower that is off goes to its row, one on its row stays**, while some follower is off. -/
theorem slack_back (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o)
    (hil : i ≠ l) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    ((x i).2 = rowOf col Ξ i ∧ s = ((x i).1, 0)) ∨ s = ((x i).1, rowOf col Ξ i - (x i).2) := by
  have h5 : 5 ≤ n := by omega
  have hb : Base n 0 := (base_odd ho).2 rfl
  have x0 : (x l).1 = 0 := by rw [hS.lead]
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho h5 hc hl).2 h
  have ne_l : ∀ {j}, Foll n (x j).1 → j ≠ l := fun {j} hf e' => hf 0 hb (by rw [e', x0]; unfold Near; norm_num)
  have isl : ∀ {j b}, Base n b → Near (x j).1 b → b = 0 ∧ j = l := fun {j b} hb' hj => by
    obtain rfl := (base_odd ho).1 hb'
    exact ⟨rfl, lead_one h5 hc (show Leads x 0 j from ⟨hb, wide_of_near hj⟩) hl⟩
  have hv := view_pts hQ
  obtain ⟨m1, m2⟩ := mid_rules ho h5 hc hl x0
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this]; show Near (x l).1 0; rw [x0]; unfold Near; norm_num
  have mem : ∀ q, q ∈ insert (((x i).1, (0 : ℝ)), col i) Q ↔ ∃ j, q = (lower (x i).2 x j, col j) := hQ.all h0
  have hrow : row (Ξ - (x i).2) (rk (palette col) (col i)) = rowOf col Ξ i - (x i).2 := by unfold rowOf row; ring
  have offv : ∀ j, off (palette col) (Ξ - (x i).2) (lower (x i).2 x j, col j) = (x j).2 - rowOf col Ξ j := fun j => by
    show (x j).2 - (x i).2 - (Ξ - (x i).2 - ((rk (palette col) (col j) : ℕ) + 1 / 2)) =
      (x j).2 - (Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2))
    ring
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ m1
  · exact absurd ⟨_, (waitAt_iff hv).1 h⟩ m2
  swap
  · exact absurd (inn i hil) h
  rcases hs with ⟨-, hs⟩ | ⟨hg, hs⟩
  swap
  · -- the gate is closed
    by_cases hr : (x i).2 = rowOf col Ξ i
    · exact .inl ⟨hr, hs⟩
    refine absurd ?_ hg
    have h1 := slack_sound hS ho h5 hc hl htw hil (hS.slight hil hr).col_eq (x i).2
    refine ⟨col i, mem_palette col i, fun _ => col i, fun _ => mem_palette col i, ?_⟩
    convert h1 using 1
    ext q
    have one : ∀ j, ((lower (x i).2 x j, if Inner n (lower (x i).2 x j).1 then col j else col i) : (ℝ × ℝ) × Fin m) =
        (lower (x i).2 x j, swap col l i j) := fun j => by
      refine Prod.ext rfl ?_
      show (if Inner n (x j).1 then col j else col i) = swap col l i j
      by_cases hj : j = l
      · rw [hj, swap_self]; exact ite_eq_right fun h => h 0 hb hl.2
      · rw [swap_of hj]; exact ite_eq_left (inn j hj)
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, rfl⟩ := (mem p).1 hp
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, (one j).symm⟩
    · intro hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_image.2 ⟨_, (mem _).2 ⟨j, rfl⟩, one j⟩
  rcases hs with ⟨⟨t', ob⟩, -⟩ | ⟨-, ⟨aw, -⟩ | ⟨-, ⟨-, c', hc', Ξ', hR, hRep⟩ | ⟨hno, hs⟩⟩⟩
  · -- no signal: the leader is on the middle column
    exfalso
    rw [hT] at ob
    obtain ⟨b, hb', q, hq, hN, Ξ', k, ⟨h1, k1, k2, -⟩, -⟩ := ob
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨rfl, rfl⟩ := isl hb' hN
    refine (SevenRow.sig_circle ho (onCol_of h5 hc (inn i hil)) (foll_of (inn i hil)) k1 k2 Ξ').2.2 ?_
    have h1 : lower (x i).2 x j = sig n (palette col).card 0 Ξ' (x i).1 k := h1
    rw [← h1]; exact x0
  · exfalso
    obtain ⟨b, hb', q, hq, hw, hne⟩ := aw
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb'
    have : j = l := lead_one h5 hc (show Leads x 0 j from ⟨hb, hw⟩) hl
    rw [this] at hne; exact hne x0
  · -- a reading
    rw [hT] at hR hRep
    obtain ⟨e1, e2⟩ := hS.read ho hn hle hc hl hil hQ hc' hR.1
    subst e1 e2
    rcases hRep with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨⟨⟨b, hb', -, q, hq, h1, h2, -⟩, -⟩, hS'⟩ | ⟨-, hs⟩⟩
    · exact absurd ho h
    · obtain ⟨j, rfl⟩ := (mem q).1 hq
      obtain rfl := (base_odd ho).1 hb'
      have h1 : (x j).1 = 0 := h1
      have hj : j = l := (isl (j := j) hb (by rw [h1]; unfold Near; norm_num)).2
      have h2 : col j = col i := h2
      rw [hj] at h2
      rcases hS' with ⟨⟨-, hset⟩, -⟩ | ⟨-, hs⟩
      · exfalso
        obtain ⟨o, hol, hoo⟩ := hoff
        have := hset _ ((mem _).2 ⟨o, rfl⟩) (foll_of (inn o hol)) (by
          show col o ≠ col i
          rw [(hS.slight hol hoo).col_eq, ← h2]; exact hS.ne)
        have : off (palette col) (Ξ - (x i).2) (lower (x i).2 x o, col o) = 0 := sub_eq_zero.2 this
        rw [offv] at this
        exact hoo (sub_eq_zero.1 this)
      · refine .inl ⟨?_, hs⟩
        by_contra hr
        exact hS.ne ((hS.slight hil hr).col_eq.symm.trans h2.symm)
    · exact .inr (by rw [hs, hrow])
  · by_cases hr : (x i).2 = rowOf col Ξ i
    · exact .inl ⟨hr, hs⟩
    refine absurd ?_ hno
    have hi := hS.slight hil hr
    have callj : ∀ j, j ≠ l → off (palette col) (Ξ - (x i).2) (lower (x i).2 x j, col j) ≠ 0 → col j = c ∧
        Calls n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) (lower (x i).2 x j, col j) 0 := fun j hj h => by
      have hO := hS.slight hj (by rw [offv] at h; exact fun a => h (by rw [a, sub_self]))
      refine ⟨hO.col_eq, hb, fun q hq hf hcq => ?_, .inl ⟨by rw [offv]; linarith [hO.xhi], own_zero _⟩⟩
      obtain ⟨k, rfl⟩ := (mem q).1 hq
      have hcq : col k = col j := hcq
      rw [sub_zero, sub_zero]
      exact hO.near k (ne_l hf) (hcq.trans hO.col_eq)
    obtain ⟨g, hg, eg⟩ := htw l
    have g0 : (x g).2 = rowOf col Ξ g := by
      by_contra h
      exact hS.ne ((hS.slight hg h).col_eq.symm.trans eg)
    have pat : OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) := by
      refine ⟨⟨⟨_, (mem _).2 ⟨g, rfl⟩, foll_of (inn g hg), ?_⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hC hC' => ?_⟩,
        fun q hq q' hq' hf hf' h h' => ?_⟩
      · have := offv g
        rw [g0, sub_self] at this
        exact sub_eq_zero.1 this
      · obtain ⟨j, rfl⟩ := (mem q).1 hq
        refine ⟨?_, fun h => ⟨0, (callj j (ne_l hf) h).2⟩⟩
        have := hS.bound (ne_l (j := j) hf)
        rw [offv]
        exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      · obtain ⟨j, rfl⟩ := (mem q).1 hq
        obtain ⟨j', rfl⟩ := (mem q').1 hq'
        have h1 := (callj j (ne_l hf) (by rcases hC.2.2 with h | h; exacts [h.1.ne, h.1.ne'])).1
        have h2 := (callj j' (ne_l hf') (by rcases hC'.2.2 with h | h; exacts [h.1.ne, h.1.ne'])).1
        exact h1.trans h2.symm
      · obtain ⟨j, rfl⟩ := (mem q).1 hq
        obtain ⟨j', rfl⟩ := (mem q').1 hq'
        exact (callj j (ne_l hf) h).1.trans (callj j' (ne_l hf') h').1.symm
    have nolegit : ¬ Legit n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) (Ξ - (x i).2) := fun h => by
      have hC := (callj i hil (by rw [offv]; exact sub_ne_zero.2 hr)).2
      have : col l = col i := h _ ((mem _).2 ⟨i, rfl⟩) (foll_of (inn i hil)) 0 hC _ ((mem _).2 ⟨l, rfl⟩)
        (by show Near (x l).1 0; rw [x0]; unfold Near; norm_num)
      exact hS.ne (hi.col_eq.symm.trans this.symm)
    have uniq : ∀ Ξ', OnePattern n (palette col) (insert (((x i).1, (0 : ℝ)), col i) Q) Ξ' → Ξ' = Ξ - (x i).2 := fun Ξ' hP =>
      (hS.read ho hn hle hc hl hil hQ (mem_palette col i) hP).1
    refine ⟨col i, mem_palette col i, Ξ - (x i).2, ?_⟩
    rw [hT]
    exact ⟨pat, .inr fun Ξ' h => by rw [uniq Ξ' h]; exact nolegit, fun Ξ' h _ => (uniq Ξ' h).le⟩

/-- The new target of a follower. -/
theorem slack_look (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o) (hq : 0 ≤ q) (hil : i ≠ l)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hz : Toward q (x i) z s) :
    ((x i).2 = rowOf col Ξ i ∧ z = x i) ∨ z.1 = (x i).1 ∧ (x i).2 < rowOf col Ξ i ∧ (x i).2 ≤ z.2 ∧ z.2 ≤ rowOf col Ξ i ∧
      rowOf col Ξ i - z.2 ≤ max 0 (rowOf col Ξ i - (x i).2 - q) := by
  have hbd := hS.bound hil
  obtain ⟨β, b0, b1, ez, hd⟩ := hz
  rcases slack_back hS ho hn hle hc hl htw hoff hil hQ hs with ⟨h, rfl⟩ | rfl
  · refine .inl ⟨h, ?_⟩
    rw [ez]; unfold partWay
    exact Prod.ext (by simp) (by simp)
  · have e1 : z.1 = (x i).1 := by rw [ez, part_fst]; ring
    have e2 : z.2 = (x i).2 + β * (rowOf col Ξ i - (x i).2) := by rw [ez, part_snd]; ring
    rcases hbd.2.eq_or_lt with h | h
    · exact .inl ⟨h, Prod.ext e1 (by rw [e2, ← h]; ring)⟩
    have p1 := mul_nonneg b0 (sub_pos.2 h).le
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le
    refine .inr ⟨e1, h, by linarith, by linarith, ?_⟩
    rcases hd with rfl | hd
    · exact le_max_of_le_left (by linarith)
    · unfold Six.Service.sqDist at hd
      rw [e1, e2] at hd
      have hd : q ^ 2 ≤ (β * (rowOf col Ξ i - (x i).2)) ^ 2 := by nlinarith
      exact le_max_of_le_right (by linarith [(sq_le_sq₀ hq p1).1 hd])

/-- **Every event keeps `Slack`**, as long as some follower is off its row. -/
theorem slack_evt (hS : Slack col x y Ξ l c) (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (hl : Leads x 0 l) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hoff : ∃ o, o ≠ l ∧ (x o).2 ≠ rowOf col Ξ o)
    (hq : 0 ≤ q) (hE : Evt col q x y x' y') : Slack col x' y' Ξ l c := by
  rcases hE with ⟨h1, h2⟩ | ⟨i, β, b0, b1, hi, hne, hy⟩ | ⟨i, hx, hy, hne, Q, σ, s, hQ, hs, hz⟩
  · rw [h1, h2]; exact hS
  · rw [hy]
    have stay : y i = x i → Slack col x' y Ξ l c := fun h => by
      have : x' = x := by
        funext j
        by_cases hj : j = i
        · rw [hj, hi, h, mix_self]
        · exact hne j hj
      rw [this]; exact hS
    by_cases hil : i = l
    · exact stay (by rw [hil]; exact hS.rest)
    rcases hS.foll i hil with ⟨-, h⟩ | h
    · exact stay h
    have e1 : (x' i).1 = (x i).1 := by rw [hi, part_fst, h.fst]; ring
    have e2 : (x' i).2 = (x i).2 + β * ((y i).2 - (x i).2) := by rw [hi, part_snd]
    have c1 : ∀ j, (x' j).1 = (x j).1 := fun j => by
      by_cases hj : j = i
      · rw [hj, e1]
      · rw [hne j hj]
    have xl : x' l = x l := hne l (Ne.symm hil)
    refine ⟨hS.ne, by rw [xl]; exact hS.lead, by rw [xl]; exact hS.rest, fun f hf => ?_⟩
    by_cases hfi : f = i
    · subst hfi
      by_cases hr : (x' f).2 = rowOf col Ξ f
      · refine .inl ⟨hr, Prod.ext (by rw [e1]; exact h.fst) ?_⟩
        rw [e2] at hr ⊢
        have n1 := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h.xhi).le
        have n2 := mul_nonneg b0 (sub_nonneg.2 h.yhi)
        have n3 : (1 - β) * (rowOf col Ξ f - (x f).2) = 0 := le_antisymm (by linarith) n1
        have n4 := (mul_eq_zero.1 n3).resolve_right (sub_pos.2 h.xhi).ne'
        have : β = 1 := by linarith
        rw [this]; ring
      · refine .inr ⟨h.col_eq, fun g hg hcg => by rw [c1, c1]; exact h.near g hg hcg, by rw [c1]; exact h.fst, ?_,
          lt_of_le_of_ne ?_ hr, h.ylo, h.yhi⟩ <;> rw [e2]
        · rcases b0.eq_or_lt with h0 | h0
          · rw [← h0]; linarith [h.xlo]
          · have := mul_pos h0 (sub_pos.2 h.ylo)
            have := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h.xlo).le
            linarith
        · have := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h.xhi).le
          have := mul_nonneg b0 (sub_nonneg.2 h.yhi)
          linarith
    · have xf := hne f hfi
      rcases hS.foll f hf with ⟨a1, a2⟩ | h'
      · exact .inl ⟨by rw [xf]; exact a1, by rw [xf]; exact a2⟩
      · exact .inr ⟨h'.col_eq, fun g hg hcg => by rw [c1, c1]; exact h'.near g hg hcg, by rw [c1]; exact h'.fst, by rw [xf]; exact h'.xlo,
          by rw [xf]; exact h'.xhi, h'.ylo, h'.yhi⟩
  · rw [hx]
    by_cases hil : i = l
    · subst hil
      refine ⟨hS.ne, hS.lead, slack_leader hS ho hn hle hc hl htw hoff hQ hs hz, fun f hf => ?_⟩
      rw [hne f hf]; exact hS.foll f hf
    · refine ⟨hS.ne, hS.lead, by rw [hne l (Ne.symm hil)]; exact hS.rest, fun f hf => ?_⟩
      by_cases hfi : f = i
      · subst hfi
        rcases slack_look hS ho hn hle hc hl htw hoff hq hf hQ hs hz with h | ⟨a1, a2, a3, a4, -⟩
        · exact .inl h
        · have h := hS.slight hf a2.ne
          exact .inr ⟨h.col_eq, h.near, a1, h.xlo, h.xhi, by linarith [h.xlo], a4⟩
      · rw [hne f hfi]; exact hS.foll f hf

end grid

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ Z : ℝ} {s t a T N : ℕ}

/-- **From `Slack` to the end of the service** within `N` epochs, `1/4 ≤ N δ/α`; one follower of the leader's colour is enough. -/
theorem slack_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) {l : Fin w.1.n} {k : Fin w.1.m} (hl : Leads (placesAt r α c s) 0 l)
    (hS : Slack w.1.col (placesAt r α c s) (aimsAt r α c s) Ξ l k)
    (hN : 1 / 4 ≤ N * (δ / α)) (hT : r.EpochsBetween N s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ EndedAt r α c Ξ u := by
  have h5 : 5 ≤ w.1.n := by omega
  have hq := (div_pos hδ hFr.1).le
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr h5 h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr h5 h2 hFr
  have hle : ((e l : ℕ) : ℝ) = half w.1.n := by linarith [((lead_iff h5 (hc s le_rfl)).1 hl).2]
  have hL : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead h5 (hc s le_rfl) (hc t ht) hl
  have sT : s ≤ T := epochs_le hT
  have ended : ∀ t ≥ s, Slack w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l k →
      (∀ f, f ≠ l → (placesAt r α c t f).2 = rowOf w.1.col Ξ f) → EndedAt r α c Ξ t := fun t ht hS h => by
    refine ⟨fun l' hl' => by rw [lead_one h5 (hc t ht) hl' (hL t ht)]; exact hS.lead,
      fun f hf => h f ((inner_ne ho h5 (hc t ht) (hL t ht)).1 hf), funext fun f => ?_⟩
    by_cases hf : f = l
    · rw [hf]; exact hS.rest
    · rcases hS.foll f hf with h' | h'
      · exact h'.2
      · exact absurd (h f hf) h'.xhi.ne
  by_contra hno
  push Not at hno
  have off : ∀ t, s ≤ t → t ≤ T → Slack w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l k →
      ∃ o, o ≠ l ∧ (placesAt r α c t o).2 ≠ rowOf w.1.col Ξ o := fun t h1 h2 hS => by
    by_contra h
    push Not at h
    exact hno t h1 h2 (ended t h1 hS h)
  have hE : ∀ t ≥ s, Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) :=
    fun t ht => (unit_event hδ hr h5 h2 (fr t ht)).2.1
  have key : ∀ t ≥ s, t ≤ T → Slack w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ l k := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hS
    | succ t ht ih =>
      intro h
      have hS := ih (by omega)
      exact slack_evt hS ho hn hle (hc t ht) (hL t ht) w.2.2.2 (off t ht (by omega) hS) hq (hE t ht)
  refine hno T sT le_rfl (ended T sT (key T sT le_rfl) fun f hf => ?_)
  have look : ∀ t, s ≤ t → t ≤ T → ∀ {Q : GridView w.1.m} {σ : ℝ} {s' : ℝ × ℝ},
      Sight (lower (placesAt r α c t f).2 (placesAt r α c t)) w.1.col f Q → GridStep σ w.1.n (palette w.1.col) Q (placesAt r α c t f).1 s' →
      Toward (δ / α) (placesAt r α c t f) (aimsAt r α c (t + 1) f) s' → _ := fun t h1 h4 {Q σ s'} hQ hs hz =>
    slack_look (key t h1 h4) ho hn hle (hc t h1) (hL t h1) w.2.2.2 (off t h1 h4 (key t h1 h4)) hq hf hQ hs hz
  have fall := epochs_falls (r := r) (i := f) hq (X := fun t => rowOf w.1.col Ξ f - (placesAt r α c t f).2)
    (Y := fun t => rowOf w.1.col Ξ f - (aimsAt r α c t f).2) N hT (fun t h1 h4 => by
      show rowOf w.1.col Ξ f - (aimsAt r α c (t + 1) f).2 ≤ rowOf w.1.col Ξ f - (aimsAt r α c t f).2 ∧
        rowOf w.1.col Ξ f - (placesAt r α c (t + 1) f).2 ≤
          max (rowOf w.1.col Ξ f - (placesAt r α c t f).2) (rowOf w.1.col Ξ f - (aimsAt r α c t f).2)
      rcases hE t h1 with ⟨a1, a2⟩ | ⟨i, β, b0, b1, hi, hne, a2⟩ | ⟨i, a1, hy, hne, Q, σ, s', hQ, hs, hz⟩
      · rw [a1, a2]; exact ⟨le_rfl, le_max_left _ _⟩
      · rw [a2]
        refine ⟨le_rfl, ?_⟩
        by_cases hfi : f = i
        · subst hfi
          have := part_le_max (a := rowOf w.1.col Ξ f - (placesAt r α c t f).2) (b := rowOf w.1.col Ξ f - (aimsAt r α c t f).2) b0 b1
          rw [hi, part_snd]
          linarith
        · rw [hne f hfi]; exact le_max_left _ _
      · rw [a1]
        refine ⟨?_, le_max_left _ _⟩
        by_cases hfi : f = i
        · subst hfi
          rcases look t h1 h4.le hQ hs hz with ⟨-, h⟩ | ⟨-, -, h, -⟩
          · rw [h, hy]
          · rw [hy]; linarith
        · rw [hne f hfi]) (fun t h1 h4 => ⟨fun hk => by
      obtain ⟨-, -, -, Q, σ, s', hQ, hs, hz⟩ := (unit_event hδ hr h5 h2 (fr t h1)).2.2 f hk
      rcases look t h1 h4.le hQ hs hz with ⟨h, h'⟩ | ⟨-, -, -, -, h⟩
      · show rowOf w.1.col Ξ f - (aimsAt r α c (t + 1) f).2 ≤ _
        rw [h', h, sub_self]; exact le_max_left _ _
      · exact h, fun hk => by
      show rowOf w.1.col Ξ f - (placesAt r α c (t + 1) f).2 = _
      rw [completes_aims (α := α) (c := c) hk]⟩)
  have bd := hS.bound hf
  have bd' : rowOf w.1.col Ξ f - 1 / 4 ≤ (aimsAt r α c s f).2 := by
    rcases hS.foll f hf with ⟨h, h'⟩ | h
    · rw [h']; exact bd.1.le
    · exact h.ylo.le
  have hm : max (rowOf w.1.col Ξ f - (placesAt r α c s f).2) (rowOf w.1.col Ξ f - (aimsAt r α c s f).2) ≤ 1 / 4 :=
    max_le (by linarith [bd.1]) (by linarith)
  have hX : rowOf w.1.col Ξ f - (placesAt r α c T f).2 ≤ 0 :=
    (le_max_left _ _).trans (fall.trans (max_le le_rfl (by linarith)))
  exact le_antisymm ((key T sT le_rfl).bound hf).2 (by linarith)

/-- **From the places of a last view to the end of the start**, whoever had the view: the leader rests on `(0, Z)`, the followers are as in
`SevenAfterFinal.view_rows`, and the nearest ones fit.  Within `N` epochs the start is over, and then the height `Z` is kept for ever. -/
theorem rows_end (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {l : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hZ : ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ)
    (hx : placesAt r α c t l = (0, Z)) (hy : aimsAt r α c t l = placesAt r α c t l)
    (hrows : ∀ f, f ≠ l → 1 ≤ |(placesAt r α c t f).1| ∧ (aimsAt r α c t f).2 ≤ (placesAt r α c t f).2 ∧
      rowOf w.1.col Z f - 1 / 4 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ rowOf w.1.col Z f ∧
        (|(placesAt r α c t f).1| = 1 ∨ (placesAt r α c t f).2 = rowOf w.1.col Z f ∧ (aimsAt r α c t f).2 = rowOf w.1.col Z f))
    (hone : ∀ f g, f ≠ l → g ≠ l → (placesAt r α c t f).2 ≠ rowOf w.1.col Z f → (placesAt r α c t g).2 ≠ rowOf w.1.col Z g →
      w.1.col g = w.1.col f)
    (hF : Fit w.1.col (placesAt r α c t) (aimsAt r α c t) Z l) (hN : 1 / 4 ≤ N * (δ / α)) (hT : r.EpochsBetween N t T) :
    (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
      ∀ t' ≥ T, Kept r α c Z t' := by
  have h5 : 5 ≤ w.1.n := by omega
  have fr : ∀ u ≥ t, Framed α c (r.posAt u) (aimAt r u) := p2_frame δ hδ w r hr h5 h2 α c t hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr h5 h2 hFr
  have hL : ∀ u ≥ t, Leads (placesAt r α c u) 0 l := fun u hu => same_lead h5 (hc t le_rfl) (hc u hu) hl
  have near : ∀ u ≥ t, placesAt r α c u l = (0, Z) → ∀ l', Leads (placesAt r α c u) 0 l' → Near (placesAt r α c u l').1 0 :=
    fun u hu hx l' hl'' => by
      rw [lead_one h5 (hc u hu) hl'' (hL u hu), hx]; unfold Near; norm_num
  have fin : ∀ u ≥ t, u ≤ T → placesAt r α c u l = (0, Z) → aimsAt r α c u l = placesAt r α c u l →
      (∀ f, f ≠ l → rowOf w.1.col Z f - 1 / 4 ≤ (aimsAt r α c u f).2 ∧ (aimsAt r α c u f).2 ≤ (placesAt r α c u f).2 ∧
        (placesAt r α c u f).2 ≤ rowOf w.1.col Z f) → InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z →
      (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
        ∀ t' ≥ T, Kept r α c Z t' := fun u hu huT hx hy hf hO =>
    ⟨⟨u, hu, huT, done_of ho h5 h2 (fr u hu) (hc u hu) (hL u hu) hZ hx hy hf hO, hO⟩,
      fun t' ht' => (order_run hδ hr ho h5 h2 (fr u hu) (near u hu hx) hO (huT.trans ht')).2⟩
  have hcol : ∀ f, f ≠ l → (aimsAt r α c t f).1 = (placesAt r α c t f).1 := fun f hf => by
    obtain ⟨-, e', he⟩ := id hFr
    have hin : Inner w.1.n (placesAt r α c t f).1 := (inner_ne ho h5 (hc t le_rfl) hl).2 hf
    have h1 : FCol w.1.n (e' f) (placesAt r α c t f).1 := (he f).1
    have h2 : FCol w.1.n (e' f) (aimsAt r α c t f).1 := (he f).2
    rcases h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact absurd b2 (hin _ b1)
    · rcases h2 with ⟨d1, -⟩ | ⟨-, d2⟩
      · exact absurd d1 b1
      · exact d2.trans b2.symm
  rcases view_link ho h5 (hc t le_rfl) hl hx hy w.2.2.2 hcol hrows hone hF with ⟨h, h'⟩ | ⟨k, hS⟩
  · exact fin t le_rfl (epochs_le hT) hx hy (fun f hf => ⟨h' f hf, (hrows f hf).2.1, (hrows f hf).2.2.2.1⟩) h
  · obtain ⟨u, hu, huT, hE⟩ := slack_over hδ hr ho hn h2 hFr hl hS hN hT
    obtain ⟨e1, e2, e4⟩ := hE
    have e2 : ∀ f, f ≠ l → (placesAt r α c u f).2 = rowOf w.1.col Z f := fun f hf => e2 f ((inner_ne ho h5 (hc u hu) (hL u hu)).2 hf)
    refine fin u hu huT (e1 l (hL u hu)) (by rw [e4]) (fun f hf => ?_) ?_
    · rw [e4, e2 f hf]; exact ⟨by linarith, le_rfl, le_rfl⟩
    · rw [e4]
      exact order_rest ho h5 (hc u hu) (hL u hu) (e1 l (hL u hu)) (w.2.2.2 l) fun f hf => .inl (e2 f hf)

/-- **A last view of the resting leader, with one follower of its colour or more**: `SevenAfterFinal.last_view_ends` without its hypothesis
that two followers have the leader's colour. -/
theorem lead_view_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hV : LastView w.1.col (placesAt r α c t) l)
    (hy : aimsAt r α c t l = placesAt r α c t l) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧ (Fit w.1.col (placesAt r α c t) (aimsAt r α c t) Z l →
      ∀ N T : ℕ, 1 / 4 ≤ N * (δ / α) → r.EpochsBetween N t T →
        (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
        ∀ t' ≥ T, Kept r α c Z t') := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  obtain ⟨e, l', hle, Z, hcl, hI⟩ := run_two hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl'⟩ := hcl t hst
  obtain rfl := lead_one h5 hc hl hl'
  obtain ⟨hInv, hTwo⟩ := hI t hat.le hO
  obtain ⟨hx, hrows, hone⟩ := view_rows ho hn hle hc hl hInv.1 hTwo hV
  exact ⟨Z, fixed_of ho hn hle hc hl hInv hTwo, hx, fun hF N T hN hT =>
    rows_end hδ hr ho hn h2 (p2_frame δ hδ w r hr h5 h2 α c s hFr t hst) hl ⟨hInv.1.low, hInv.1.high⟩ hx hy hrows hone hF hN hT⟩

/-- **A last view of a follower in a run**, for odd `n ≥ 7`.  Hypotheses about the run: `Dropped` at `s`; no complete break and no new target by
a last view up to `t` (`Quiet`); a call of a follower at distance at least 3 at `a`; at `t` the follower `i` has a last view.  Then, with the
fixed height `Z`:
the leader `l` is on `(0, Z)`, **also if it has a pending target**; all other followers at distance at least 2 rest on their rows and the
nearest ones are at most `1/4` below;
if `i` is at home (always so at distance 2), the leader rests and the nearest followers fit, the start is over within `N` epochs and the
height `Z` is kept for ever;
if `i` is not at home, the places are not in order, and a look of the leader at `t` leads it `1/2` sideways at the height `Z`. -/
theorem foll_view_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hil : i ≠ l)
    (hV : LastView w.1.col (placesAt r α c t) i) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧
      (∀ f, f ≠ l → f ≠ i → rowOf w.1.col Z f - 1 / 4 ≤ (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 ≤ rowOf w.1.col Z f ∧
        (|(placesAt r α c t f).1| = 1 ∨ (placesAt r α c t f).2 = rowOf w.1.col Z f ∧ (aimsAt r α c t f).2 = rowOf w.1.col Z f)) ∧
      (|(placesAt r α c t i).1| = 2 → AtHome w.1.col (placesAt r α c t) Z i) ∧
      (AtHome w.1.col (placesAt r α c t) Z i → aimsAt r α c t l = placesAt r α c t l →
        Fit w.1.col (placesAt r α c t) (aimsAt r α c t) Z l → ∀ N T : ℕ, 1 / 4 ≤ N * (δ / α) → r.EpochsBetween N t T →
          (∃ u, t ≤ u ∧ u ≤ T ∧ SevenSideEnds.Done r α c ρ u ∧ InOrder w.1.col (placesAt r α c u) (aimsAt r α c u) Z) ∧
          ∀ t' ≥ T, Kept r α c Z t') ∧
      (¬ AtHome w.1.col (placesAt r α c t) Z i → (∀ Ξ, ¬ InOrder w.1.col (placesAt r α c t) (aimsAt r α c t) Ξ) ∧
        ∀ (Q : GridView w.1.m) (σ : ℝ) (z : ℝ × ℝ), Sight (lower (placesAt r α c t l).2 (placesAt r α c t)) w.1.col l Q →
          GridStep σ w.1.n (palette w.1.col) Q (placesAt r α c t l).1 z → z = (σ / 2, 0)) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  obtain ⟨e, l', hle, Z, hcl, hI⟩ := run_two hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl'⟩ := hcl t hst
  obtain rfl := lead_one h5 hc hl hl'
  obtain ⟨hInv, hTwo⟩ := hI t hat.le hO
  obtain ⟨hx, hrows, -, -⟩ := foll_rows ho hn hle hc hl hInv.1 hTwo hil hV
  refine ⟨Z, fixed_of ho hn hle hc hl hInv hTwo, hx, fun f hf hfi => (hrows f hf hfi).2.2, home_two ho hn hle hc hl hTwo hil,
    fun hH hy hF N T hN hT => ?_, fun hH => ⟨fun Ξ => lost_order ho hn hle hc hl hInv.1 hTwo hil hV hH _ Ξ, fun Q σ z hQ hs =>
      lost_break ho hn hle hc hl hInv.1 hTwo hil hV hH hQ hs⟩⟩
  obtain ⟨h1, h3⟩ := home_rows ho hn hle hc hl hInv.1 hTwo hil hV hH
  exact rows_end hδ hr ho hn h2 (p2_frame δ hδ w r hr h5 h2 α c s hFr t hst) hl ⟨hInv.1.low, hInv.1.high⟩ hx hy h1 h3 hF hN hT

/-- **The number of epochs of the start**: `N = 30 * epochs δ w` is enough in the two theorems above if the frame is not too wide. -/
theorem epochs_enough (hδ : 0 < δ) (hα : 0 < α) (hn : 7 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    (1 : ℝ) / 4 ≤ (30 * epochs δ w.1 : ℕ) * (δ / α) := by
  have hB := (SevenRowRest.budget hδ hα (by omega) hsp).2
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) (30 * epochs δ w.1))
  linarith

end SevenFollowerView

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
