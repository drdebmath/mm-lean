module

public import MobilityMatters.Survey.Separation.Async.SevenRowGroups
public import MobilityMatters.Survey.Separation.Async.SevenColumnReturns

@[expose] public section

/-!
# Seventh revision for `separation/async`: a leader with an old target calls at most three followers to a wrong row

Hub task 7238, items (1) to (3), after task 7225 (`Async/SevenRowGroups.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the last signals: p. 188).  **The
program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is
right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours: while a leader is more than `2/5` outside its base the start is not over | `SevenRowCalm.open_of_out` | PROVED |
| item (1): a start with 34 robots and two colours that is a frame; in **every** admitted run from it `Full` holds (so also `Rich`), and `Rests` holds at time `0`, before the start is over | `SevenRowCalm.witness` | PROVED |
| item (1): in each such run `Rests` lasts, and the start is not over, as long as a leader is more than `2/5` outside | `SevenRowCalm.witness_lasts` | PROVED |
| item (1): for every `T` an admitted run from it with `Rich`, and with `Rests` and without `Over` at all times up to `T` | `SevenRowCalm.witness_long` | PROVED; up to `T` no robot does anything in this run |
| ours: when the followers leave the rows, one that is the closest of its colour is on its way to a target at most `1/4` off its row | `SevenRowCalm.leaves_last` | PROVED; `Rests`, even `n` |
| item (3): at most `(A + M + 1) (3 n + 6)` returns; `A` counts the times at which the followers leave the rows, `M` the good views of the leader with a follower off its row | `SevenRowCalm.returns_last` | PROVED; `Rests` at one time before the first good view, `Varied`, even `n`; **`A` and `M` are not bounded** |
| item (2): at most three followers of a half can be called to a wrong row, whatever the old targets of the leaders are; all others stay near their rows, every sound view reads the same `Ξ`, and after its first good view a leader calls nobody wrongly | `SevenRowCalm.old_calls` | PROVED; `Full`, even `n`, before `Over`, all followers near the rows of `Ξ` at one time `s` (`Close`, places and targets); **nothing is asked of the leaders** |
| item (2): `Rests` without `Calm`: it holds from the time on at which each leader has had a good view and the called ones are back | `SevenRowCalm.rests_again` | PROVED; as before, and **that both happen is a hypothesis** |
| item (2): that each leader has a good view, and that the called followers come back to their rows | | **OPEN** |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

**Hypotheses.**  `leaves_last` and `returns_last` ask for `SevenCalls.Even` (`0 < δ`, an admitted run, `n ≥ 5`, two colours, even `n`, the
cells of the frame), the frame of the start (`IsFrame`), `Rich` and `Rests`; see `SevenRowGroups.lean`.  That the start is not over is
part of `Returns`.  `old_calls` and `rests_again` ask for `Even`, `IsFrame`, `Full`, `Close` for places and targets at the time `s`, and
that the start is not over up to `T`.  `Full`: in each half two colours have six far followers each; eight followers of a colour in a half
are enough (`full_of_eight`).  This is stronger than `Rich` and needs `n ≥ 34` with eight of each.  `Full`, `Rich` and even `n` are gaps of
our proof, not restrictions of the paper.

## The witness

Folded units, spacing `1`, `Ξ = 0`.  Robot `j` has the column number `j`, so `0` and `33` lead.  Both leaders stand `1/2` outside their
bases at the height `0`.  The colour of `j` is `j mod 2`, and each follower stands on the row of its colour, `-3/2` or `-5/2`.  In each half
there are eight followers of each colour.  All robots are idle at time `0`.  No way of a leader meets a signal point, since both are
outside their bases.

**What it does not show.**  The start is not over because the leaders have not come back yet.  No run with a return under `Rich` and
`Rests` is given, so it is not shown that `returns_last` speaks about any return at all.  The leaders of the
witness have no old targets, so it meets the hypotheses of `old_calls` but shows no wrong call; wrong calls are known from the search only.

## Why (3)

All groups of `SevenColumnReturns.stretch_returns` are taken with the one `Ξ` of the rows; `SevenRowGroups.xi_fixed` says that this is the `Ξ`
that is read, but the count itself does not use it.  Two good views on rows, with no
time in between at which the followers leave the rows, belong to one group.  A good view that sees a follower off its row is a group of its
own.  By `off_closest` and `leaves_last` both kinds of interruption are last signals: at most `1/4`, and only by the closest of a colour.

## Why (2)

1. A wrong signal needs the leader on the quarter circle of radius `1/3` about `(b, Ξ)`.  Before its first *Look* it is on its old way, a
   segment, which meets the circle at most twice (`way_two`), and a point calls one follower (`Wrong.one`).
2. In a good view the leader goes on a calm way (`anch_good`).  In a bad view it goes out at its own height, or starts at a quiet point and
   goes on a calm way (`anch_look`).  So later wrong points all have the height of the first *Look*, and the circle has one such point.
   This third point is real: the old target may lie outside the disc, between the circle and the followers.
3. Six far followers of a colour, less three called ones, less the robot that looks, leave two on their rows for each of two colours, and
   these fix the reading of every sound view (`anch_xi`), wherever the called ones are.

**Search before the proof of (2)** (evidence, no proof): exact arithmetic, random runs, `(n, K) = (6, 2), (6, 3), (8, 2), (8, 3), (12, 2)` with
`K` colours; all followers at rest on the rows of `Ξ = 0`, old ways of the leaders through wrong signal points.  Several thousand wrong
calls; three different followers of a half in one run, never four; none after a good view, but there were few good views.  These `n` are
too small for `Full`, and 3174 of the 11681 runs of the first search were dropped.  For (1) and (3) no search was run: the witness is a start that Lean checks exactly, and (3) is a corollary of proved
theorems.

## What is left (a flat list)

1. Even `n`: a bound on `A` and `M`, that is, on the last signals between two returns, or a run in which they do not end.
2. Even `n`, old targets: that each leader has a good view before the start is over, or the start gets over without one; and that the at
   most three called followers of a half come back to their rows.
3. A run with `Rich`, `Rests` and a return; a run with `Full` and a wrong call.
4. Halves with fewer followers (`Rich`, `Full` fail), so all small `n`; odd `n`.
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

namespace SevenRowCalm

open SevenCalls (Even even_of)
open SevenRowGroups (colOf Fol Far Rich Varied Close Calm Quiet)
open SevenRayReturns (OnRows TwoOwn)

/-! ## A leader that is far outside -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ : ℝ}

theorem offs_le (b u : ℝ) : offs b u ≤ |u - b| := by
  unfold offs
  split_ifs with h
  · rw [h, sub_zero]
  · rcases sign_cases h with h | h <;> rw [h]
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _

/-- **While a leader is more than `2/5` outside its base the start is not over.** -/
theorem open_of_out {t : ℕ} {b : ℝ} {l : Fin w.1.n} (hl : Leads (placesAt r α c t) b l)
    (ho : 2 / 5 < offs b (placesAt r α c t l).1) : ¬ Over r α c t := by
  rintro (h | h | ⟨H, h, -, -⟩)
  · have h1 : |(placesAt r α c t l).1 - b| < 1 / 3 := h.1.2.1 b l hl
    linarith [offs_le b (placesAt r α c t l).1]
  · have h1 : offs b (placesAt r α c t l).1 = 2 / 5 := (h b l hl).1.1
    linarith
  · have h1 : offs b (placesAt r α c t l).1 ≤ 2 / 5 := (h.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hl.1 hl.2).1.2
    linarith

/-! ## Item (3): only last signals are left -/

/-- At time `t` all followers are on the rows of `Ξ`, at time `t + 1` they are not. -/
def Leaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) : Prop :=
  OnRows (placesAt r α c t) w.1.col Ξ ∧ ¬ OnRows (placesAt r α c (t + 1)) w.1.col Ξ

/-- **Who leaves the rows gives a last signal**: it is for some base the closest one of its colour, and it is on its way to a target
that is at most `1/4` off its row. -/
theorem leaves_last (D : Even r α c e) {t : ℕ} (h : SevenRowGroups.Rests r α c e Ξ t) (hL : Leaves r α c Ξ t) :
    ∃ f, Fol e f ∧ ¬ Far e w.1.col f ∧ (aimsAt r α c t f).2 ≠ rowOf w.1.col Ξ f ∧
      |(aimsAt r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := hL
  unfold OnRows at h2
  push Not at h2
  obtain ⟨f, hf, h3⟩ := h2
  have hf0 := D.inner t hf
  have hF : Fol e f := (SevenRowGroups.fol_iff D.n5 (D.cells t)).2 hf0
  have h4 : (aimsAt r α c t f).2 ≠ rowOf w.1.col Ξ f := fun h4 => h3 (by
    rcases D.event t f with ⟨β, -, -, e1, -⟩ | ⟨e1, -⟩
    · rw [e1, SevenOver.part_snd, h4, h1 f hf0]; ring
    · rw [e1]; exact h1 f hf0)
  exact ⟨f, hF, fun h5 => h4 (h.aim.far f h5), h4, h.aim.near f hF⟩

/-- `Varied`, so `Rich` too, gives two followers of different colours in each half. -/
theorem two_own (D : Even r α c e) (hR : Varied e w.1.col) {b : ℝ} (hb : Base w.1.n b) (t : ℕ) :
    ∃ g g', TwoOwn (placesAt r α c t) w.1.col b g g' := by
  obtain ⟨g₁, g₃, -, hne, ⟨h1, h1'⟩, h3, h3'⟩ := hR.two hb ⟨0, by have := D.n5; omega⟩
  have hc := D.cells t
  refine ⟨g₁, g₃, ⟨⟨(SevenRowGroups.fol_iff D.n5 hc).1 h1.1, ?_⟩, (SevenRowGroups.fol_iff D.n5 hc).1 h3.1, ?_⟩, hne⟩
  · rw [SevenRowGroups.at_col D.n5 hc h1.1]; exact h1'
  · rw [SevenRowGroups.at_col D.n5 hc h3.1]; exact h3'

/-- If the followers never leave the rows from `s` to `t`, they are on them. -/
theorem stay_on {s t : ℕ} (h0 : OnRows (placesAt r α c s) w.1.col Ξ)
    (h : ∀ u, s ≤ u → u < t → ¬ Leaves r α c Ξ u) : ∀ u, s ≤ u → u ≤ t → OnRows (placesAt r α c u) w.1.col Ξ := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun _ => h0
  | succ u hu ih =>
    intro h1
    by_contra h2
    exact h u hu (by omega) ⟨ih (by omega), h2⟩

/-- **The returns against the last signals**, even `n`.  The followers rest on the rows of `Ξ` at one time `s` before the first good
view.  Then the `N` returns of the leader `l` are at most `(A + M + 1) (3 n + 6)`: `A` is the number of times, between the first and the
last good view, at which the followers leave the rows, and `M` the number of good views with a follower off its row.  And every off
follower at such a time is at most `1/4` off and is not a far one: only last signals are counted. -/
theorem returns_last (D : Even r α c e) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hR : Varied e w.1.col) {s : ℕ}
    (hs : SevenRowGroups.Rests r α c e Ξ s) {b : ℝ} {l : Fin w.1.n} (hl : Leads (placesAt r α c 0) b l) {N : ℕ} {a d : ℕ → ℕ}
    (hN : Returns r α c l N a d) (h0 : s ≤ d 0) :
    N ≤ (((Finset.Ico (d 0) (d (N - 1))).filter (Leaves r α c Ξ)).card +
        ((Finset.range N).filter fun i => ¬ OnRows (placesAt r α c (d i)) w.1.col Ξ).card + 1) * (3 * w.1.n + 6) ∧
      ∀ u, d 0 ≤ u → u ≤ d (N - 1) → 0 < N → ∀ f, Fol e f → (placesAt r α c u f).2 ≠ rowOf w.1.col Ξ f →
        ¬ Far e w.1.col f ∧ |(placesAt r α c u f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 := by
  constructor
  swap
  · intro u u1 u2 h1 f hf hoff
    have hO : ∀ t ≤ d (N - 1), ¬ Over r α c t := (hN.1 (N - 1) (by omega)).2.2.2.2
    have := (SevenRowGroups.rests_on D hF hR hO hs u (h0.trans u1) u2).place
    exact ⟨fun h => hoff (this.far f h), this.near f hf⟩
  obtain ⟨g, g', hh⟩ := two_own D hR hl.1 0
  set A := (Finset.Ico (d 0) (d (N - 1))).filter (Leaves r α c Ξ) with hA
  set off : ℕ → Prop := fun i => ¬ OnRows (placesAt r α c (d i)) w.1.col Ξ with hoff
  set M := (Finset.range N).filter off with hM
  set cnt : ℕ → ℕ := fun t => ((Finset.Ico (d 0) t).filter (Leaves r α c Ξ)).card with hcnt
  set κ : ℕ → ℕ := fun i => if off i then A.card + 1 + ((Finset.range i).filter off).card else cnt (d i) with hκ
  have le_A : ∀ i < N, cnt (d i) ≤ A.card := fun i hi => by
    refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl ?_))
    exact SevenRayReturns.order_le hN (by omega) (by omega)
  have k1 : ∀ {i}, off i → κ i = A.card + 1 + ((Finset.range i).filter off).card := fun h => ite_eq_left h
  have k2 : ∀ {i}, ¬ off i → κ i = cnt (d i) := fun h => ite_eq_right h
  have grow : ∀ {i k}, i < k → off i → ((Finset.range i).filter off).card < ((Finset.range k).filter off).card := by
    intro i k hik hi
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hik.le))).2 ⟨i, ?_, ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hik, hi⟩
    · exact fun h => lt_irrefl _ (Finset.mem_range.1 (Finset.mem_filter.1 h).1)
  refine SevenColumnReturns.stretch_returns D.pos D.adm D.n5 D.two D.even hF hl hh (κ := κ) (X := fun _ => Ξ) hN
    (fun i hi => ?_) fun i k hik hk he => ?_
  · by_cases h : off i
    · have := grow hi h
      have hc : M.card = ((Finset.range N).filter off).card :=
        congrArg Finset.card (by ext x; simp only [hM, Finset.mem_filter])
      rw [k1 h]; omega
    · have := le_A i hi
      rw [k2 h]; omega
  · have hi := hik.trans hk
    by_cases h : off i <;> by_cases h' : off k
    · have := grow hik h
      rw [k1 h, k1 h'] at he; omega
    · have := le_A k hk
      rw [k1 h, k2 h'] at he; omega
    · have := le_A i hi
      rw [k2 h, k1 h'] at he; omega
    · rw [k2 h, k2 h'] at he
      have hdd : d i ≤ d k := SevenRayReturns.order_le hN hik.le hk
      have hd0 : d 0 ≤ d i := SevenRayReturns.order_le hN (Nat.zero_le _) hi
      refine stay_on (not_not.1 h) fun u u1 u2 hu => ?_
      have : cnt (d i) < cnt (d k) := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl hdd))).2 ⟨u, ?_, ?_⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hd0.trans u1, u2⟩, hu⟩
        · exact fun h => absurd (Finset.mem_Ico.1 (Finset.mem_filter.1 h).1).2 (not_lt.2 u1)
      omega

end runs

/-! ## Item (2): four followers on their rows fix the reading -/

section old

open SevenRowGroups (Ex Shows fol_iff at_col on_col foll_far sg sg_point sig_point two_ranks sig_shift fol_of shows_lead shows_gate
  signal_calm break_flat calm_home calm_self calm_col calm_out quiet_ray offs_base ne_zero col_inj dist_inj part_zero)
open SevenReturns (offs_end offs_mix offs_inj offs_out unsound_goes)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward Looking)
open Settle (Cells le_mix mix_le)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b Ξ v X : ℝ} {i l f g : Fin n}
  {Q S R : GridView m} {s p z : ℝ × ℝ} {a : Fin m}

/-- The follower `g` belongs to the half of `b` and is on its row. -/
def Stand (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : Prop :=
  Fol e g ∧ Own b (colOf e g) ∧ (x g).2 = rowOf col Ξ g

/-- **In each half two colours have two followers each on their rows**, whichever robot `i` is left out.  Nothing is said about
the other followers. -/
def Anchored (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ b, Base n b → ∀ i : Fin n, ∃ g₁ g₂ g₃ g₄, (g₁ ≠ i ∧ g₂ ≠ i ∧ g₃ ≠ i ∧ g₄ ≠ i) ∧
    (g₁ ≠ g₂ ∧ g₃ ≠ g₄) ∧ (col g₂ = col g₁ ∧ col g₄ = col g₃ ∧ col g₁ ≠ col g₃) ∧
    Stand e col Ξ x b g₁ ∧ Stand e col Ξ x b g₂ ∧ Stand e col Ξ x b g₃ ∧ Stand e col Ξ x b g₄

theorem Stand.low (h : Stand e col Ξ x b g) (v : ℝ) :
    (x g).2 - v = Ξ - v - ((rk (palette col) (col g) : ℝ) + 1 / 2) := by
  have : (x g).2 = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := h.2.2
  linarith

theorem stand_good (hg : Stand e col Ξ x b f) (hg' : Stand e col Ξ x b g) (hne : col f ≠ col g)
    (h : Good (palette col) X (((x f).1, (x f).2 - v), col f)) (h' : Good (palette col) X (((x g).1, (x g).2 - v), col g)) :
    X = Ξ - v :=
  two_ranks (fun h => hne (rk_inj (mem_palette col f) (mem_palette col g) h)) (hg.low v) (hg'.low v) h h'

theorem stand_lone (hg : Stand e col Ξ x b f) (hg' : Stand e col Ξ x b g) (hne : col f ≠ col g)
    (h : off (palette col) X (((x f).1, (x f).2 - v), col f) ≠ 0 → off (palette col) X (((x g).1, (x g).2 - v), col g) ≠ 0 →
      col f = col g) : X = Ξ - v := by
  by_contra hcon
  have key : ∀ {g}, Stand e col Ξ x b g → off (palette col) X (((x g).1, (x g).2 - v), col g) ≠ 0 := fun {g} hg h0 => by
    have h0 : (x g).2 - v - (X - ((rk (palette col) (col g) : ℝ) + 1 / 2)) = 0 := h0
    have := hg.low v
    exact hcon (by linarith)
  exact hne (h (key hg) (key hg'))

theorem anch_pattern (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x)
    (hH : ∀ g, g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ R) (hP : OnePattern n (palette col) R X) : X = Ξ - v := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g₁, -, g₃, -, ⟨n1, -, n3, -⟩, -, ⟨-, -, hne⟩, h1, -, h3, -⟩ := hA b hb i
  exact stand_lone h1 h3 hne fun a a' => hP.2 _ (hH _ n1) _ (hH _ n3) ((fol_iff hn hc).1 h1.1).foll
    ((fol_iff hn hc).1 h3.1).foll a a'

theorem anch_own (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hb : Base n b)
    (h : ∀ g, g ≠ i → Fol e g → Foll n (x g).1 → Own b (x g).1 → Good (palette col) X (((x g).1, (x g).2 - v), col g)) :
    X = Ξ - v := by
  obtain ⟨g₁, -, g₃, -, ⟨n1, -, n3, -⟩, -, ⟨-, -, hne⟩, h1, -, h3, -⟩ := hA b hb i
  have key : ∀ {g}, g ≠ i → Stand e col Ξ x b g → Good (palette col) X (((x g).1, (x g).2 - v), col g) := fun {g} hgi hg =>
    h g hgi hg.1 ((fol_iff hn hc).1 hg.1).foll (by rw [at_col hn hc hg.1]; exact hg.2.1)
  exact stand_good h1 h3 hne (key n1 h1) (key n3 h3)

/-- **Every sound view reads the same `Ξ`**, wherever the other followers are. -/
theorem anch_xi (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hV : Shows col x i v S)
    (hX : InService n (palette col) S X ∨ InFinal n (palette col) S X) : X = Ξ - v := by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g₁, g₂, g₃, g₄, ⟨n1, n2, n3, n4⟩, ⟨n12, n34⟩, ⟨c12, c34, hne⟩, h1, h2, h3, h4⟩ := hA b hb i
  have mem : ∀ {g}, g ≠ i → Stand e col Ξ x b g → (((x g).1, (x g).2 - v), col g) ∈ S := fun {g} hgi hg => by
    obtain ⟨c, h, hcc⟩ := hV.all g
    rwa [hcc ((fol_iff hn hc).1 hg.1) hgi] at h
  have foll : ∀ {g}, Stand e col Ξ x b g → Foll n (x g).1 := fun {g} hg => ((fol_iff hn hc).1 hg.1).foll
  rcases hX with ⟨-, hf, -⟩ | ⟨hf, -⟩
  · have desc : ∀ {g}, g ≠ i → Stand e col Ξ x b g → ¬ Good (palette col) X (((x g).1, (x g).2 - v), col g) →
        ∃ l, Leads x b l ∧ ((x l).1, (x l).2 - v) = sig n (palette col).card b X (colOf e g) (rk (palette col) (col g)) :=
      fun {g} hgi hg hno => by
        obtain ⟨b₁, hb₁, ho, -, p, hp, hw, hs⟩ := (hf _ (mem hgi hg) (foll hg)).resolve_left hno
        have ho : Own b₁ (x g).1 := ho
        have hs : p.1 = sig n (palette col).card b₁ X (x g).1 (rk (palette col) (col g)) := hs
        rw [at_col hn hc hg.1] at ho hs
        obtain rfl := own_unique hb₁ hb (on_col g) ho hg.2.1
        obtain ⟨j, hj, -⟩ := hV.back p hp
        rw [hj] at hw hs
        exact ⟨j, ⟨hb₁, hw⟩, hs⟩
    have two : ∀ {g g'}, g ≠ i → g' ≠ i → g ≠ g' → Stand e col Ξ x b g → Stand e col Ξ x b g' →
        Good (palette col) X (((x g).1, (x g).2 - v), col g) ∨ Good (palette col) X (((x g').1, (x g').2 - v), col g') :=
      fun {g g'} hgi hgi' hgg hg hg' => by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨l, hl, e1⟩ := desc hgi hg hcon.1
        obtain ⟨l', hl', e2⟩ := desc hgi' hg' hcon.2
        obtain rfl := Settle.lead_one hn hc hl hl'
        obtain ⟨-, h, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e g, 0)) (T' := (colOf e g', 0)) hb
          (on_col g) (on_col g') ⟨e1, rk_pos (mem_palette col g), rk_le _ _, hg.2.1, foll_far hg.1 hb, by simp⟩
          ⟨e2, rk_pos (mem_palette col g'), rk_le _ _, hg'.2.1, foll_far hg'.1 hb, by simp⟩
        exact hgg (col_inj h)
    rcases two n1 n2 n12 h1 h2 with a | a <;> rcases two n3 n4 n34 h3 h4 with a' | a'
    · exact stand_good h1 h3 hne a a'
    · exact stand_good h1 h4 (by rw [c34]; exact hne) a a'
    · exact stand_good h2 h3 (by rw [c12]; exact hne) a a'
    · exact stand_good h2 h4 (by rw [c12, c34]; exact hne) a a'
  · exact stand_lone h1 h3 hne fun a a' => (((hf _ (mem n3 h3) (foll h3)).2 a').1 _ (mem n1 h1) (foll h1) a)

/-- Where a leader is in a view that is sound for it (`SevenRowGroups.lead_spot`). -/
theorem anch_spot (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x)
    (hl : Leads x b i) (hV : Shows col x i v S) (hS : Sound n (palette col) S) :
    (x i).1 = b ∨ ∃ t f, (0 ≤ t ∧ t ≤ 1) ∧ (Fol e f ∧ Own b (colOf e f)) ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) t := by
  obtain ⟨c, hcS, -⟩ := hV.all i
  obtain ⟨X, hX⟩ := id hS.2
  have eX := anch_xi hn hc hA hV hX
  have arms : Reach n (palette col) S b X ((x i).1, (x i).2 - v) → ((x i).1 = b ∨
      ∃ t f, (0 ≤ t ∧ t ≤ 1) ∧ (Fol e f ∧ Own b (colOf e f)) ∧ x i = partWay (b, Ξ) (sg e col b Ξ f) t) := by
    rintro (h | ⟨p, hp, q1, q2, ⟨t, t0, t1, e1, e2⟩, -⟩)
    · exact .inl (congrArg Prod.fst h)
    · obtain ⟨f, hf, hcf⟩ := hV.back p hp
      rw [hf] at q1 q2
      have h1 := fol_of hn hc hV hS q1
      have hfi : f ≠ i := fun h => by rw [h] at h1; exact (fol_iff hn hc).1 h1 b hl.1 hl.2
      have q2 : Own b (x f).1 := q2
      rw [at_col hn hc h1] at q2
      have hsg : sigOf n (palette col) b X p = ((sg e col b Ξ f).1, (sg e col b Ξ f).2 - v) := by
        unfold sigOf sg
        rw [hcf ((fol_iff hn hc).1 h1) hfi, hf, eX, sig_shift]
        simp only
        rw [at_col hn hc h1]
      rw [hsg] at e1 e2
      refine .inr ⟨t, f, ⟨t0, t1⟩, ⟨h1, q2⟩, Prod.ext ?_ ?_⟩
      · rw [part_fst]
        have e1 : (x i).1 - b = t * ((sg e col b Ξ f).1 - b) := e1
        show (x i).1 = b + t * ((sg e col b Ξ f).1 - b)
        linarith
      · rw [part_snd]
        have e2 : (x i).2 - v - X = t * ((sg e col b Ξ f).2 - v - X) := e2
        show (x i).2 = Ξ + t * ((sg e col b Ξ f).2 - Ξ)
        rw [eX] at e2
        linear_combination e2
  rcases hX with ⟨-, -, hr⟩ | ⟨-, hr⟩
  · exact arms (hr b hl.1 _ hcS hl.2)
  · rcases hr b hl.1 _ hcS hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact .inl h
    · exact .inl (congrArg Prod.fst h)
    · exact .inl h
    · exact arms h
    · exact .inl h

theorem anch_home (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x) (H : ℝ) : ¬ HomeX x H := fun hH => by
  obtain ⟨b, hb⟩ := exists_base n
  obtain ⟨g₁, -, g₃, -, -, -, ⟨-, -, hne⟩, h1, -, h3, -⟩ := hA b hb ⟨0, by omega⟩
  have a1 := h1.low 0
  have a3 := h3.low 0
  rw [hH.1 _ ((fol_iff hn hc).1 h1.1)] at a1
  rw [hH.1 _ ((fol_iff hn hc).1 h3.1)] at a3
  exact hne (rk_inj (mem_palette col _) (mem_palette col _)
    (by exact_mod_cast (show (rk (palette col) (col g₁) : ℝ) = rk (palette col) (col g₃) by linarith)))

/-- **In a good view a leader goes on a calm way** (`SevenRowGroups.good_calm`, with four followers on their rows only). -/
theorem anch_good (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hl : Leads x b i)
    (hQ : Sight (lower (x i).2 x) col i Q) (hS : Sound n (palette col) (insert (((x i).1, 0), a) Q))
    (hs : Three.LeaderStep σ n (palette col) Q b (x i).1 s) : Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := by
  have hb0 := ne_zero hn hodd hl.1
  have hV := shows_lead hQ a
  have hsp := anch_spot hn hc hA hl hV hS
  have hq : SevenRowGroups.Quiet e col b Ξ (x i) := by
    rcases hsp with h | ⟨t, f, ⟨t0, t1⟩, ⟨f1, f2⟩, h⟩
    · exact .inl (by rw [h, offs_base hb0])
    · rw [h]; exact (quiet_ray hn hodd hl.1 f1 f2 t0 t1).1
  have hdisc : (x i).1 = b ∨ (offs b (x i).1) ^ 2 + (Ξ - (x i).2) ^ 2 ≤ 1 / 9 := by
    refine hsp.imp_right ?_
    rintro ⟨t, f, ⟨t0, t1⟩, ⟨f1, f2⟩, h⟩
    have := (quiet_ray (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2 t0 t1).2
    rw [← h] at this
    rw [this]; nlinarith
  have home : ∀ X, X = Ξ - (x i).2 → s = (b, X) → Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := fun X hX h => by
    rw [h, hX]; simp only [sub_add_cancel]; exact calm_home hb0 hq hdisc
  have stay : s = ((x i).1, 0) → Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) := fun h => by
    rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
    exact calm_self hq
  have hno : ¬ Outside b (x i).1 := (hS.1 b hl.1 _ (Finset.mem_insert_self _ _) hl.2).2
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have ownxi : ∀ {X}, (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good (palette col) X q) → X = Ξ - (x i).2 := fun {X} h =>
    anch_own hn hc hA hl.1 fun g hgi _ h1 h2 => h _ (hQ.mem hgi) h1 h2
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, X, hj, ht⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X, hX, ht⟩ |
    ⟨-, ⟨-, X, hX, ht⟩ | ⟨-, w, -, hB⟩⟩⟩⟩⟩
  · exact stay h
  · exfalso
    rcases hB with hB | ⟨l, hlQ, b₁, hb₁, -, hw₁, hB⟩
    · exact hno hB
    · exact (hS.1 b₁ hb₁ l (Finset.mem_insert_of_mem hlQ) hw₁).2 hB
  · obtain rfl := ownxi hj.2.1
    exact signal_calm hn hodd hc hl hq hV hS hQ hj.2 ht
  · exact stay h
  · have eX := anch_pattern hn hc hA (fun g hgi => hQ.mem hgi) hX.1.1
    rcases ht with ⟨-, h⟩ | ⟨h0, ⟨-, k, -, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩⟩
    · exact home X eX h
    · rw [h]
      exact calm_col hb0 (not_not.1 fun h => h0 (.inl h)) rfl
    · exact home X eX h
    · exact stay h
  · have eX := ownxi fun q hq hf _ => hX.1 q hq hf
    rcases ht with ⟨hr, ht⟩ | ⟨-, h⟩
    · subst eX
      have hr1 := hr.1
      rw [hT] at hr1
      exact signal_calm hn hodd hc hl hq hV hS hQ hr1 ht
    · exact home X eX h
  · rcases hB with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd h hno
    · rw [h]
      refine calm_out hb0 hq ?_ fun _ => .inl (zero_add _)
      show _ ≤ offs b (b + outward σ b (x i).1 * (2 / 5))
      rw [offs_out hb0]; exact min_le_left _ _
    · exact absurd (not_not.1 h).1 hno

/-- **One *Look* of a leader, wherever it is**: it goes on a calm way, or it is at a point that is not quiet and keeps its
height. -/
theorem anch_look (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hl : Leads x b i)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    Calm e col b Ξ (x i) (s.1, s.2 + (x i).2) ∨ (¬ SevenRowGroups.Quiet e col b Ξ (x i) ∧ s.2 = 0) := by
  have hb0 := ne_zero hn hodd hl.1
  have hH := anch_home hn hc hA
  by_cases hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)
  · have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd ((homeAt_iff hv).1 h) (hH _)
    · exact absurd hl.2 (h' b hl.1)
    · by_cases hq : SevenRowGroups.Quiet e col b Ξ (x i)
      · left
        rw [h, show (((x i).1, (0 : ℝ) + (x i).2) : ℝ × ℝ) = x i from Prod.ext rfl (zero_add _)]
        exact calm_self hq
      · exact .inr ⟨hq, by rw [h]⟩
    · exact absurd hl.2 (h' b hl.1)
    obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
    · exact .inl (anch_good hn hodd hc hA hl hQ hS hs)
    · exact absurd hG hno
  · have flat : Ξ - 3 / 4 < (x i).2 → offs b (x i).1 < 0 → s.2 = 0 := fun h3 h0 => by
      obtain ⟨g₁, -, -, -, -, -, -, g1, -⟩ := hA b hl.1 i
      have h4 := g1.low 0
      have h5 : (1 : ℝ) ≤ (rk (palette col) (col g₁) : ℕ) := by exact_mod_cast rk_pos (mem_palette col g₁)
      exact break_flat hn hl hQ hs hH hG h0 ((fol_iff hn hc).1 g1.1) (by linarith)
    by_cases hq : SevenRowGroups.Quiet e col b Ξ (x i)
    · left
      obtain ⟨h1, h2, -⟩ := unsound_goes hn hl hb0 hQ rfl hs
        (fun ⟨H, h⟩ => hH H (by
          have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 h
          rwa [add_zero] at this))
        (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ hS⟩)
      refine calm_out hb0 hq h1 fun h0 => ?_
      rcases le_or_gt (x i).2 (Ξ - 3 / 4) with h3 | h3
      · exact .inr ⟨h3, by show s.2 + (x i).2 ≤ _; linarith⟩
      · exact .inl (by show s.2 + (x i).2 = _; rw [flat h3 h0, zero_add])
    · have hq' := hq
      simp only [SevenRowGroups.Quiet, not_or] at hq'
      exact .inr ⟨hq, flat (by linarith [not_lt.1 hq'.2.2.1]) (not_le.1 hq'.1)⟩

/-- The follower `f` is near its row, and on it if it is a far one. -/
def AtRow (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) (f : Fin n) : Prop :=
  |(x f).2 - rowOf col Ξ f| ≤ 1 / 4 ∧ (Far e col f → (x f).2 = rowOf col Ξ f)

/-- **One *Look* of a follower that is near its row and is not called to a wrong row** (`SevenRowGroups.foll_close`, with four
followers on their rows only; the leaders may be anywhere). -/
theorem anch_foll (hn : 5 ≤ n) (hc : Cells x e) (hA : Anchored e col Ξ x) (hi : Fol e i) (hK : AtRow e col Ξ x i)
    (hq : ∀ b l k, Leads x b l → Own b (colOf e i) → 1 ≤ k → k ≤ (palette col).card →
      x l = sig n (palette col).card b Ξ (colOf e i) k → k = rk (palette col) (col i))
    (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    |s.2 + (x i).2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (Far e col i → s.2 + (x i).2 = rowOf col Ξ i) := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 hi
  have eu := at_col hn hc hi
  have stay : s = ((x i).1, 0) →
      |s.2 + (x i).2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (Far e col i → s.2 + (x i).2 = rowOf col Ξ i) := fun h => by
    rw [h]
    simp only [zero_add]
    exact hK
  have hrow : ∀ {X k}, X = Ξ - (x i).2 → k = rk (palette col) (col i) → row X k + (x i).2 = rowOf col Ξ i := fun {X k} h h' => by
    rw [h, h']; unfold rowOf row; ring
  have onrow : ∀ {X k}, X = Ξ - (x i).2 → k = rk (palette col) (col i) → s = ((x i).1, row X k) →
      |s.2 + (x i).2 - rowOf col Ξ i| ≤ 1 / 4 ∧ (Far e col i → s.2 + (x i).2 = rowOf col Ξ i) := fun h h' hs => by
    rw [hs]
    simp only [hrow h h']
    exact ⟨by rw [sub_self, abs_zero]; norm_num, fun _ => trivial⟩
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 h) (anch_home hn hc hA _)
  · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ hW
  swap
  · exact absurd hu h
  rcases hs with ⟨hg, ht⟩ | ⟨-, h⟩
  swap
  · exact stay h
  obtain ⟨S, hV, hS⟩ := shows_gate hQ hg
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b hb _ hcS hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hqQ, hnq, X, k, ⟨hs1, k1, k2, ho, -, hgood⟩, -, -, h⟩ | ⟨-, h⟩⟩ |
    ⟨-, ⟨-, h⟩ | ⟨-, ⟨-, c, hcK, X, hRd, hRp⟩ | ⟨-, h⟩⟩⟩
  · -- a signal
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hqQ
    have hl : Leads x b l := ⟨hb, wide_of_near hnq⟩
    have eX : X = Ξ - (x i).2 := anch_own hn hc hA hb fun g hgi hg h1 h2 =>
      hgood _ (hQ.mem hgi) h1 h2 fun h => hgi (by
        have h : (x g).1 = (x i).1 := (Prod.mk.inj h).1
        rw [at_col hn hc hg, eu] at h
        exact col_inj h)
    have ho : Own b (x i).1 := ho
    have hs1 : ((x l).1, (x l).2 - (x i).2) = sig n (palette col).card b X (x i).1 k := hs1
    rw [eu] at ho hs1
    rw [eX, sig_shift] at hs1
    have hxl : x l = sig n (palette col).card b Ξ (colOf e i) k :=
      Prod.ext (Prod.mk.inj hs1).1 (by
        have h : (x l).2 - (x i).2 = (sig n (palette col).card b Ξ (colOf e i) k).2 - (x i).2 := congrArg Prod.snd hs1
        linarith)
    exact onrow eX (hq b l k hl ho k1 k2 hxl) h
  · exact stay h
  · exact stay h
  · -- the final phase
    have eX := anch_pattern hn hc hA (fun g hgi => Finset.mem_insert_of_mem (hQ.mem hgi)) hRd.1
    have ecol : c = col i := by
      have h1 := (hRd.1.1.2.1 _ (Finset.mem_insert_self _ _) hu.foll).1
      have h1 : |0 - (X - ((rk (palette col) c : ℝ) + 1 / 2))| ≤ 1 / 4 := h1
      have h2 : |(x i).2 - (Ξ - ((rk (palette col) (col i) : ℝ) + 1 / 2))| ≤ 1 / 4 := hK.1
      rw [eX, abs_le] at h1
      rw [abs_le] at h2
      refine rk_inj hcK (mem_palette col i) (le_antisymm ?_ ?_)
      · have : (rk (palette col) c : ℝ) < rk (palette col) (col i) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      · have : (rk (palette col) (col i) : ℝ) < rk (palette col) c + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    subst ecol
    have far : Far e col i → ¬ ∃ b, Needs n (palette col) (insert (((x i).1, 0), col i) Q) X (x i).1 (col i) b := by
      rintro ⟨-, hF⟩ ⟨b, hb, hcl, -⟩
      obtain ⟨g, hg, hgc, hlt⟩ := hF b hb
      have hgi : g ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have h1 : |(x i).1 - b| ≤ |(x g).1 - b| :=
        hcl _ (Finset.mem_insert_of_mem (hQ.mem hgi)) ((fol_iff hn hc).1 hg).foll hgc
      rw [eu, at_col hn hc hg] at h1
      exact absurd hlt (not_lt.2 h1)
    have hr := hrow eX (rfl : rk (palette col) (col i) = _)
    rcases hRp with ⟨-, h⟩ | ⟨-, ⟨⟨hN, -⟩, ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩ | ⟨-, h⟩⟩
    · exact stay h
    · refine ⟨?_, fun hF => absurd hN (far hF)⟩
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · refine ⟨?_, fun hF => absurd hN (far hF)⟩
      rw [h, abs_le]
      simp only
      constructor <;> linarith
    · exact stay h
    · exact onrow eX rfl h
  · exact stay h

/-! ## At most three wrong calls in a half -/

/-- At the point `p` the leader of `b` calls the follower `f` to a row under `Ξ` that is not its own. -/
def Wrong (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (f : Fin n) (p : ℝ × ℝ) : Prop :=
  Fol e f ∧ Own b (colOf e f) ∧ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ k ≠ rk (palette col) (col f) ∧
    p = sig n (palette col).card b Ξ (colOf e f) k

theorem Wrong.loud (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : Wrong e col b Ξ f p) : ¬ SevenRowGroups.Quiet e col b Ξ p := fun hq => by
  obtain ⟨h1, h2, k, k1, k2, hk, rfl⟩ := h
  exact hk (hq.right hn hodd hb h1 h2 k1 k2)

theorem Wrong.circle (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (h : Wrong e col b Ξ f p) :
    offs b p.1 < 0 ∧ (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 = 1 / 9 := by
  obtain ⟨h1, h2, k, k1, k2, -, rfl⟩ := h
  obtain ⟨a1, -, -, a4⟩ := sig_point (Ξ := Ξ) hn hodd hb (on_col f) h2 (foll_far h1 hb) k1 k2
  exact ⟨a1, a4⟩

/-- A point calls one follower. -/
theorem Wrong.one (hb : Base n b) (h : Wrong e col b Ξ f p) (h' : Wrong e col b Ξ g p) : f = g := by
  obtain ⟨h1, h2, k, k1, k2, -, h3⟩ := h
  obtain ⟨h1', h2', k', k1', k2', -, h3'⟩ := h'
  obtain ⟨-, h4, -⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e f, 0)) (T' := (colOf e g, 0)) hb
    (on_col f) (on_col g) ⟨h3, k1, k2, h2, foll_far h1 hb, by simp⟩ ⟨h3', k1', k2', h2', foll_far h1' hb, by simp⟩
  exact col_inj h4

/-- The followers that a leader can call to a wrong row: from a point of its old way, from the place `y` to the target `z`, or
from a point at the height `h b`. -/
def Called (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (y z : Fin n → ℝ × ℝ) (h : ℝ → Option ℝ) (f : Fin n) : Prop :=
  ∃ b l p, Leads y b l ∧ Wrong e col b Ξ f p ∧ ((∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p = partWay (y l) (z l) β) ∨ h b = some p.2)

theorem three_roots {a b c x y z : ℝ} (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : a = 0 := by
  have e1 : a * (x + y) + b = 0 :=
    (mul_eq_zero.1 (show (x - y) * (a * (x + y) + b) = 0 by linear_combination hx - hy)).resolve_left (sub_ne_zero.2 h1)
  have e2 : a * (x + z) + b = 0 :=
    (mul_eq_zero.1 (show (x - z) * (a * (x + z) + b) = 0 by linear_combination hx - hz)).resolve_left (sub_ne_zero.2 h2)
  exact (mul_eq_zero.1 (show a * (y - z) = 0 by linear_combination e1 - e2)).resolve_right (sub_ne_zero.2 h3)

/-- **A way meets the circle of the signal points at most twice.** -/
theorem way_two (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) {f₁ f₂ f₃ : Fin n} {β₁ β₂ β₃ : ℝ} (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃)
    (h23 : f₂ ≠ f₃) (h1 : Wrong e col b Ξ f₁ (partWay p z β₁)) (h2 : Wrong e col b Ξ f₂ (partWay p z β₂))
    (h3 : Wrong e col b Ξ f₃ (partWay p z β₃)) : False := by
  have hb0 := ne_zero hn hodd hb
  have ne : ∀ {f g β γ}, f ≠ g → Wrong e col b Ξ f (partWay p z β) → Wrong e col b Ξ g (partWay p z γ) → β ≠ γ :=
    fun hfg h h' hh => hfg (h.one hb (by rw [hh]; exact h'))
  have eq : ∀ {f β}, Wrong e col b Ξ f (partWay p z β) →
      ((offs b z.1 - offs b p.1) ^ 2 + (z.2 - p.2) ^ 2) * β ^ 2 +
        (2 * offs b p.1 * (offs b z.1 - offs b p.1) - 2 * (Ξ - p.2) * (z.2 - p.2)) * β +
        ((offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 - 1 / 9) = 0 := fun {f β} h => by
    have := (h.circle hn hodd hb).2
    rw [part_fst, part_snd, offs_mix hb0] at this
    linear_combination this
  have h0 := three_roots (eq h1) (eq h2) (eq h3) (ne h12 h1 h2) (ne h13 h1 h3) (ne h23 h2 h3)
  have a1 : offs b p.1 = offs b z.1 := by nlinarith [sq_nonneg (offs b z.1 - offs b p.1), sq_nonneg (z.2 - p.2)]
  have a2 : z.2 = p.2 := by nlinarith [sq_nonneg (offs b z.1 - offs b p.1), sq_nonneg (z.2 - p.2)]
  have a1 := offs_inj hb0 a1
  have same : ∀ β, partWay p z β = p := fun β => Prod.ext (by rw [part_fst, ← a1]; ring) (by rw [part_snd, a2]; ring)
  rw [same] at h1 h2
  exact h12 (h1.one hb h2)

/-- **At most three followers of a half are called to a wrong row**: two from the old way, one from the height. -/
theorem called_card (hn : 5 ≤ n) (hodd : ¬ Odd n) {y w : Fin n → ℝ × ℝ} (hc : Cells y e) (hb : Base n b) (h : ℝ → Option ℝ) :
    (Finset.univ.filter fun f => Own b (colOf e f) ∧ Called e col Ξ y w h f).card ≤ 3 := by
  have hb0 := ne_zero hn hodd hb
  set A := Finset.univ.filter fun f => ∃ l β, Leads y b l ∧ Wrong e col b Ξ f (partWay (y l) (w l) β) with hA
  set B := Finset.univ.filter fun f => ∃ p, Wrong e col b Ξ f p ∧ h b = some p.2 with hB
  have hsub : (Finset.univ.filter fun f => Own b (colOf e f) ∧ Called e col Ξ y w h f) ⊆ A ∪ B := fun f hf => by
    obtain ⟨-, ho, b₁, l, p, hl, hW, hh⟩ := Finset.mem_filter.1 hf
    obtain rfl := own_unique hl.1 hb (on_col f) hW.2.1 ho
    rcases hh with ⟨β, -, -, rfl⟩ | hh
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, β, hl, hW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hW, hh⟩)
  have cA : A.card ≤ 2 := by
    by_contra hcon
    obtain ⟨f₁, f₂, f₃, m1, m2, m3, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
    obtain ⟨-, l₁, β₁, k1, w1⟩ := Finset.mem_filter.1 m1
    obtain ⟨-, l₂, β₂, k2, w2⟩ := Finset.mem_filter.1 m2
    obtain ⟨-, l₃, β₃, k3, w3⟩ := Finset.mem_filter.1 m3
    obtain rfl := Settle.lead_one hn hc k1 k2
    obtain rfl := Settle.lead_one hn hc k1 k3
    exact way_two hn hodd hb h12 h13 h23 w1 w2 w3
  have cB : B.card ≤ 1 := by
    refine Finset.card_le_one.2 fun f hf g hg => ?_
    obtain ⟨-, p, w1, h1⟩ := Finset.mem_filter.1 hf
    obtain ⟨-, q, w2, h2⟩ := Finset.mem_filter.1 hg
    have e1 : p.2 = q.2 := Option.some.inj (h1.symm.trans h2)
    obtain ⟨a1, a2⟩ := w1.circle hn hodd hb
    obtain ⟨b1, b2⟩ := w2.circle hn hodd hb
    rw [e1] at a2
    have e2 : offs b p.1 = offs b q.1 := by nlinarith
    have : p = q := Prod.ext (offs_inj hb0 e2) e1
    rw [this] at w1
    exact w1.one hb w2
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A B
  omega

/-- **In each half two colours have at least six far followers each.** -/
def Full (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop :=
  ∀ b, Base n b → ∃ c c', c ≠ c' ∧ 6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card ∧
    6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c').card

theorem Full.rich (h : Full e col) : Rich e col := fun b hb => by
  obtain ⟨c, c', h1, h2, h3⟩ := h b hb
  exact ⟨c, c', h1, by omega, by omega⟩

/-- **Eight followers of a colour in a half are enough for six far ones.** -/
theorem far_of_eight (hn : 5 ≤ n) (hodd : ¬ Odd n) {c : Fin m}
    (h : 8 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c).card) :
    6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card := by
  set F := Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c with hF
  set A : ℝ → Finset (Fin n) := fun b₀ => F.filter fun f => ∀ g, Fol e g → col g = c → |colOf e f - b₀| ≤ |colOf e g - b₀| with hA
  have one : ∀ b₀, Base n b₀ → (A b₀).card ≤ 1 := fun b₀ hb₀ => by
    refine Finset.card_le_one.2 fun f hf g hg => ?_
    rw [hA] at hf hg
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
    exact dist_inj hn hodd hb₀ (le_antisymm (hf.2 g hg.1.1.1 hg.1.2) (hg.2 f hf.1.1.1 hf.1.2))
  have hsub : F ⊆ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c) ∪ (A (half n) ∪ A (-half n)) := fun f hf => by
    by_cases h1 : f ∈ A (half n)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    by_cases h2 : f ∈ A (-half n)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have hf' := hf
    rw [hF, Finset.mem_filter] at hf'
    obtain ⟨-, ⟨f1, f2⟩, f3⟩ := hf'
    refine ⟨⟨⟨f1, fun b₀ hb₀ => ?_⟩, f2⟩, f3⟩
    have h3 : f ∉ A b₀ := by rcases (base_even hodd).1 hb₀ with rfl | rfl <;> assumption
    rw [hA, Finset.mem_filter] at h3
    by_contra hcon
    refine h3 ⟨hf, fun g hg hgc => ?_⟩
    by_contra hlt
    exact hcon ⟨g, hg, hgc.trans f3.symm, not_le.1 hlt⟩
  have h1 := one _ ((base_even hodd).2 (.inl rfl))
  have h2 := one _ ((base_even hodd).2 (.inr rfl))
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (Finset.univ.filter fun f => Ex e col b f ∧ col f = c) (A (half n) ∪ A (-half n))
  have h5 := Finset.card_union_le (A (half n)) (A (-half n))
  omega

/-- **Two colours with eight followers each, in each half, are enough.** -/
theorem full_of_eight (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : ∀ b, Base n b → ∃ c c', c ≠ c' ∧
    8 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c).card ∧
    8 ≤ (Finset.univ.filter fun f => (Fol e f ∧ Own b (colOf e f)) ∧ col f = c').card) : Full e col := fun b hb => by
  obtain ⟨c, c', hne, h1, h2⟩ := h b hb
  exact ⟨c, c', hne, far_of_eight hn hodd h1, far_of_eight hn hodd h2⟩

/-- **Who is not called to a wrong row fixes the reading.** -/
theorem anchored (hF : Full e col) {C : Fin n → Prop}
    (hC : ∀ b, Base n b → (Finset.univ.filter fun f => Own b (colOf e f) ∧ C f).card ≤ 3)
    (hx : ∀ f, Fol e f → ¬ C f → AtRow e col Ξ x f) : Anchored e col Ξ x := fun b hb i => by
  obtain ⟨c, c', hne, h1, h2⟩ := hF b hb
  have two : ∀ c, 6 ≤ (Finset.univ.filter fun f => Ex e col b f ∧ col f = c).card →
      ∃ g g', g ≠ i ∧ g' ≠ i ∧ g ≠ g' ∧ (Stand e col Ξ x b g ∧ col g = c) ∧ Stand e col Ξ x b g' ∧ col g' = c := fun c h => by
    set F := Finset.univ.filter fun f => Ex e col b f ∧ col f = c with hFd
    set W := Finset.univ.filter fun f => Own b (colOf e f) ∧ C f with hWd
    have h3 : F.card ≤ (F \ W).card + W.card := by
      have := Finset.card_le_card_sdiff_add_card (s := F) (t := W)
      omega
    have h4 : W.card ≤ 3 := by convert hC b hb
    have h5 : 1 < ((F \ W).erase i).card := by
      have := Finset.pred_card_le_card_erase (s := F \ W) (a := i)
      omega
    have st : ∀ g ∈ (F \ W).erase i, g ≠ i ∧ Stand e col Ξ x b g ∧ col g = c := fun g hg => by
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hg
      obtain ⟨a3, a4⟩ := Finset.mem_sdiff.1 a2
      obtain ⟨-, a5, a6⟩ := Finset.mem_filter.1 a3
      have a7 : ¬ C g := fun h => a4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a5.2, h⟩)
      exact ⟨a1, ⟨a5.1.1, a5.2, (hx g a5.1.1 a7).2 a5.1⟩, a6⟩
    obtain ⟨g, hg, g', hg', hgg⟩ := Finset.one_lt_card.1 h5
    obtain ⟨a1, a2, a3⟩ := st g hg
    obtain ⟨b1, b2, b3⟩ := st g' hg'
    exact ⟨g, g', a1, b1, hgg, ⟨a2, a3⟩, b2, b3⟩
  obtain ⟨g₁, g₂, a1, a2, a3, ⟨a4, a5⟩, a6, a7⟩ := two c h1
  obtain ⟨g₃, g₄, b1, b2, b3, ⟨b4, b5⟩, b6, b7⟩ := two c' h2
  exact ⟨g₁, g₂, g₃, g₄, ⟨a1, a2, b1, b2⟩, ⟨a3, b3⟩, ⟨a7.trans a5.symm, b7.trans b5.symm, by rw [a5, b5]; exact hne⟩,
    a4, a6, b4, b6⟩

end old

/-! ## Item (2): the run -/

section oldruns

open SevenRowGroups (fol_iff part_zero calm_self)
open SevenOver (WaitX part_fst part_snd Toward Looking homeAt_iff waitAt_iff view_pts)
open Settle (Cells le_mix mix_le)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ : ℝ}

/-- The followers that can be called to a wrong row from time `s` on. -/
abbrev CalledAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (s : ℕ)
    (h : ℝ → Option ℝ) (f : Fin w.1.n) : Prop :=
  Called e w.1.col Ξ (placesAt r α c s) (aimsAt r α c s) h f

/-- The state at time `t`, seen from time `s`; `h b` is the height of the first *Look* of the leader of `b` after `s`.  Who is
not called to a wrong row is near its row.  A leader that has not looked yet is on its old way; else all points on its way that
are not quiet have the height `h b`. -/
structure Old (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ : ℝ) (s : ℕ)
    (h : ℝ → Option ℝ) (t : ℕ) : Prop where
  foll : ∀ f, Fol e f → ¬ CalledAt r α c e Ξ s h f →
    AtRow e w.1.col Ξ (placesAt r α c t) f ∧ AtRow e w.1.col Ξ (aimsAt r α c t) f
  way : ∀ b l, Leads (placesAt r α c t) b l →
    (h b = none → ∀ β, 0 ≤ β → β ≤ 1 → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧
      partWay (placesAt r α c t l) (aimsAt r α c t l) β = partWay (placesAt r α c s l) (aimsAt r α c s l) γ) ∧
    ∀ y, h b = some y → ∀ β, 0 ≤ β → β ≤ 1 →
      ¬ SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c t l) (aimsAt r α c t l) β) →
      (partWay (placesAt r α c t l) (aimsAt r α c t l) β).2 = y

/-- Whom a leader calls to a wrong row at time `t` is one of the called ones. -/
theorem Old.called (D : Even r α c e) {s t : ℕ} {h : ℝ → Option ℝ} (hO : Old r α c e Ξ s h t) {b : ℝ} {l f : Fin w.1.n}
    (hl : Leads (placesAt r α c t) b l) (hW : Wrong e w.1.col b Ξ f (placesAt r α c t l)) : CalledAt r α c e Ξ s h f := by
  obtain ⟨h1, h2⟩ := hO.way b l hl
  have hz : partWay (placesAt r α c t l) (aimsAt r α c t l) 0 = placesAt r α c t l := part_zero
  refine ⟨b, l, placesAt r α c t l, D.lead s hl, hW, ?_⟩
  cases hh : h b with
  | none =>
    obtain ⟨γ, g0, g1, hg⟩ := h1 hh 0 le_rfl zero_le_one
    exact .inl ⟨γ, g0, g1, by rw [← hg, hz]⟩
  | some y =>
    have := h2 y hh 0 le_rfl zero_le_one (by rw [hz]; exact hW.loud D.n5 D.even hl.1)
    rw [hz] at this
    exact .inr (by rw [this])

/-- The state fixes the reading. -/
theorem Old.anch (D : Even r α c e) (hF : Full e w.1.col) {s t : ℕ} {h : ℝ → Option ℝ} (hO : Old r α c e Ξ s h t) :
    Anchored e w.1.col Ξ (placesAt r α c t) :=
  anchored hF (fun _ hb => called_card D.n5 D.even (D.cells s) hb h) fun f hf hC => (hO.foll f hf hC).1

theorem Calm.next (D : Even r α c e) {t : ℕ} (hA : Anchored e w.1.col Ξ (placesAt r α c t)) {b : ℝ} {l : Fin w.1.n}
    (hl : Leads (placesAt r α c t) b l) (h : Calm e w.1.col b Ξ (placesAt r α c t l) (aimsAt r α c t l)) :
    Calm e w.1.col b Ξ (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) := by
  rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, s, hQ, hs, hT⟩
  · rw [e1, e2]; exact h.move b0 b1
  · rw [e1]
    exact ((anch_look D.n5 D.even (D.cells t) hA hl hQ hs).resolve_right fun h' => h'.1 h.start).toward hT

/-- Later heights only add called followers. -/
theorem called_mono {s : ℕ} {h h' : ℝ → Option ℝ} (hh : ∀ b, h b ≠ none → h' b = h b) {f : Fin w.1.n}
    (hf : CalledAt r α c e Ξ s h f) : CalledAt r α c e Ξ s h' f := by
  obtain ⟨b, l, p, h1, h2, h3⟩ := hf
  refine ⟨b, l, p, h1, h2, h3.imp_right fun h3 => ?_⟩
  rw [hh b (by rw [h3]; exact Option.some_ne_none _)]; exact h3

/-- **One event keeps the state.** -/
theorem Old.next (D : Even r α c e) (hF : Full e w.1.col) {s t : ℕ} {h : ℝ → Option ℝ}
    (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) (hO : Old r α c e Ξ s h t) :
    ∃ h', (∀ b, h b ≠ none → h' b = h b) ∧ Old r α c e Ξ s h' (t + 1) := by
  have hA := hO.anch D hF
  have ways : ∀ b, ∃ o : Option ℝ, (h b ≠ none → o = h b) ∧ ∀ l, Leads (placesAt r α c (t + 1)) b l →
      (o = none → ∀ β, 0 ≤ β → β ≤ 1 → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧
        partWay (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) β = partWay (placesAt r α c s l) (aimsAt r α c s l) γ) ∧
      ∀ y, o = some y → ∀ β, 0 ≤ β → β ≤ 1 →
        ¬ SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) β) →
        (partWay (placesAt r α c (t + 1) l) (aimsAt r α c (t + 1) l) β).2 = y := by
    intro b
    by_cases hex : ∃ l, Leads (placesAt r α c (t + 1)) b l
    swap
    · exact ⟨h b, fun _ => rfl, fun l hl => absurd ⟨l, hl⟩ hex⟩
    obtain ⟨l, hl⟩ := hex
    have hlt := D.lead t hl
    obtain ⟨w1, w2⟩ := hO.way b l hlt
    have hz : partWay (placesAt r α c t l) (aimsAt r α c t l) 0 = placesAt r α c t l := part_zero
    rcases D.event t l with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, hT⟩
    · refine ⟨h b, fun _ => rfl, fun l' hl' => ?_⟩
      obtain rfl := Settle.lead_one D.n5 (D.cells (t + 1)) hl hl'
      have hp : ∀ γ, partWay (partWay (placesAt r α c t l) (aimsAt r α c t l) β) (aimsAt r α c t l) γ =
          partWay (placesAt r α c t l) (aimsAt r α c t l) (β + γ * (1 - β)) := fun γ =>
        Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)
      rw [e1, e2]
      refine ⟨fun hn γ g0 g1 => ?_, fun y hy γ g0 g1 => ?_⟩
      · rw [hp]; exact w1 hn _ (by nlinarith) (by nlinarith)
      · rw [hp]; exact w2 y hy _ (by nlinarith) (by nlinarith)
    · have key : ∀ γ, 0 ≤ γ → γ ≤ 1 → ¬ SevenRowGroups.Quiet e w.1.col b Ξ (partWay (placesAt r α c t l) (aimsAt r α c (t + 1) l) γ) →
          ¬ SevenRowGroups.Quiet e w.1.col b Ξ (placesAt r α c t l) ∧
            (partWay (placesAt r α c t l) (aimsAt r α c (t + 1) l) γ).2 = (placesAt r α c t l).2 := fun γ g0 g1 hq => by
        rcases anch_look D.n5 D.even (D.cells t) hA hlt hQ hd with h1 | ⟨h1, h2⟩
        · exact absurd (h1.toward hT γ g0 g1) hq
        · obtain ⟨β, -, -, hz, -⟩ := hT
          refine ⟨h1, ?_⟩
          rw [hz]
          simp only [part_snd, h2]
          ring
      cases hh : h b with
      | none =>
        refine ⟨some (placesAt r α c t l).2, fun h => absurd rfl h, fun l' hl' => ?_⟩
        obtain rfl := Settle.lead_one D.n5 (D.cells (t + 1)) hl hl'
        refine ⟨fun h => absurd h (Option.some_ne_none _), fun y hy γ g0 g1 hq => ?_⟩
        rw [e1] at hq ⊢
        rw [(key γ g0 g1 hq).2]
        exact Option.some.inj hy
      | some y₀ =>
        refine ⟨some y₀, fun _ => rfl, fun l' hl' => ?_⟩
        obtain rfl := Settle.lead_one D.n5 (D.cells (t + 1)) hl hl'
        refine ⟨fun h => absurd h (Option.some_ne_none _), fun y hy γ g0 g1 hq => ?_⟩
        rw [e1] at hq ⊢
        obtain ⟨k1, k2⟩ := key γ g0 g1 hq
        have := w2 y₀ hh 0 le_rfl zero_le_one (by rw [hz]; exact k1)
        rw [hz] at this
        rw [k2, this]
        exact Option.some.inj hy
  choose h' h1 h2 using ways
  refine ⟨h', h1, fun f hf hC => ?_, h2⟩
  have hC0 : ¬ CalledAt r α c e Ξ s h f := fun hx => hC (called_mono h1 hx)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hO.foll f hf hC0
  have mix : ∀ {β a z ρ : ℝ}, 0 ≤ β → β ≤ 1 → |a - ρ| ≤ 1 / 4 → |z - ρ| ≤ 1 / 4 → |a + β * (z - a) - ρ| ≤ 1 / 4 :=
    fun {β a z ρ} b0 b1 h1 h2 => by
      rw [abs_le] at h1 h2 ⊢
      have a1 := le_mix (r := ρ - 1 / 4) b0 b1 (by linarith [h1.1] : ρ - 1 / 4 ≤ a) (by linarith [h2.1] : ρ - 1 / 4 ≤ z)
      have a2 := mix_le (r := ρ + 1 / 4) b0 b1 (by linarith [h1.2] : a ≤ ρ + 1 / 4) (by linarith [h2.2] : z ≤ ρ + 1 / 4)
      constructor <;> linarith
  unfold AtRow
  rcases D.event t f with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, -, -, Q, σ, d, hQ, hd, β, b0, b1, hz, -⟩
  · rw [e1, e2, part_snd]
    refine ⟨⟨mix b0 b1 a1 a3, fun hF => ?_⟩, a3, a4⟩
    rw [a2 hF, a4 hF]; ring
  · obtain ⟨s1, s2⟩ := anch_foll D.n5 (D.cells t) hA hf ⟨a1, a2⟩ (fun b l k hl ho k1 k2 hxl => by
      by_contra hk
      exact hC0 (hO.called D hl ⟨hf, ho, k, k1, k2, hk, hxl⟩)) hW hQ hd
    rw [e1, hz, part_snd]
    refine ⟨⟨a1, a2⟩, mix b0 b1 a1 s1, fun hF => ?_⟩
    show _ + β * (d.2 + (placesAt r α c t f).2 - _) = _
    rw [s2 hF, a2 hF]; ring

/-- **Old targets do not matter for the reading.**  Even `n`, an admitted run from a frame, in each half two colours with six far
followers (`full_of_eight`: eight followers are enough).  At time `s` places and targets of all followers are near the rows of
`Ξ`; **the leaders are anywhere, with any old targets**.  Then there is a set `C` with at most three followers of each half such
that, from `s` on until the start is over:

1. every follower outside `C` is within `1/4` of its row, and on it if it is a far one, and so is its target;
2. every reading that makes the view of a robot sound is `Ξ`;
3. whom a leader calls to a wrong row under `Ξ` is in `C`;
4. from its first good view on a leader is on a calm way, so it calls nobody to a wrong row any more. -/
theorem old_calls (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : Full e w.1.col) {s T : ℕ}
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : Close e w.1.col Ξ (aimsAt r α c s)) :
    ∃ C : Finset (Fin w.1.n), (∀ b, Base w.1.n b → (C.filter fun f => Own b (colOf e f)).card ≤ 3) ∧
      ∀ t, s ≤ t → t ≤ T →
        (∀ f, Fol e f → f ∉ C → AtRow e w.1.col Ξ (placesAt r α c t) f ∧ AtRow e w.1.col Ξ (aimsAt r α c t) f) ∧
        (∀ i S X v, SevenRowGroups.Shows w.1.col (placesAt r α c t) i v S →
          (InService w.1.n (palette w.1.col) S X ∨ InFinal w.1.n (palette w.1.col) S X) → X = Ξ - v) ∧
        (∀ b l f, Leads (placesAt r α c t) b l → Wrong e w.1.col b Ξ f (placesAt r α c t l) → f ∈ C) ∧
        ∀ b l u, Leads (placesAt r α c t) b l → s ≤ u → u < t → Looking r α c u l → Sees r α c u l →
          Calm e w.1.col b Ξ (placesAt r α c t l) (aimsAt r α c t l) := by
  have noW : ∀ t ≤ T, ¬ ∃ h, WaitX (placesAt r α c t) h := fun t ht =>
    SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv ht
  -- the states
  have run : ∀ t, s ≤ t → t ≤ T → ∃ h : ℝ → Option ℝ, Old r α c e Ξ s h t ∧ ∀ u, s ≤ u → u ≤ t →
      (∀ f, Fol e f → ¬ CalledAt r α c e Ξ s h f →
        AtRow e w.1.col Ξ (placesAt r α c u) f ∧ AtRow e w.1.col Ξ (aimsAt r α c u) f) ∧
      ∀ b l f, Leads (placesAt r α c u) b l → Wrong e w.1.col b Ξ f (placesAt r α c u l) → CalledAt r α c e Ξ s h f := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have h0 : Old r α c e Ξ s (fun _ => none) s :=
        ⟨fun f hf _ => ⟨⟨h1.near f hf, h1.far f⟩, h2.near f hf, h2.far f⟩, fun b l _ =>
          ⟨fun _ β b0 b1 => ⟨β, b0, b1, rfl⟩, fun y hy => absurd hy.symm (Option.some_ne_none _)⟩⟩
      refine ⟨_, h0, fun u u1 u2 => ?_⟩
      obtain rfl := le_antisymm u2 u1
      exact ⟨h0.foll, fun b l f hl hW => h0.called D hl hW⟩
    | succ t ht ih =>
      intro ht1
      obtain ⟨h, hO, hist⟩ := ih (by omega)
      obtain ⟨h', hh, hO'⟩ := hO.next D hF (noW t (by omega))
      refine ⟨h', hO', fun u u1 u2 => ?_⟩
      rcases Nat.lt_or_ge t u with hu | hu
      · obtain rfl : u = t + 1 := by omega
        exact ⟨hO'.foll, fun b l f hl hW => hO'.called D hl hW⟩
      · obtain ⟨k1, k2⟩ := hist u u1 hu
        exact ⟨fun f hf hC => k1 f hf fun hx => hC (called_mono hh hx), fun b l f hl hW => called_mono hh (k2 b l f hl hW)⟩
  rcases Nat.lt_or_ge T s with hs | hs
  · exact ⟨∅, fun b _ => by simp, fun t t1 t2 => by omega⟩
  obtain ⟨h, -, hist⟩ := run T hs le_rfl
  have hcard : ∀ b, Base w.1.n b → (Finset.univ.filter fun f => Own b (colOf e f) ∧ CalledAt r α c e Ξ s h f).card ≤ 3 :=
    fun b hb => called_card D.n5 D.even (D.cells s) hb h
  have hA : ∀ t, s ≤ t → t ≤ T → Anchored e w.1.col Ξ (placesAt r α c t) := fun t t1 t2 =>
    anchored hF hcard fun f hf hC => ((hist t t1 t2).1 f hf hC).1
  refine ⟨Finset.univ.filter fun f => CalledAt r α c e Ξ s h f, fun b hb => ?_, fun t t1 t2 => ⟨fun f hf hC => ?_, fun i S X v hV hX =>
    anch_xi D.n5 (D.cells t) (hA t t1 t2) hV hX, fun b l f hl hW => ?_, fun b l u hl u1 u2 hL hS => ?_⟩⟩
  · refine (Finset.card_le_card fun f hf => ?_).trans (hcard b hb)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a2, (Finset.mem_filter.1 a1).2⟩
  · exact (hist t t1 t2).1 f hf fun hx => hC (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hist t t1 t2).2 b l f hl hW⟩
  · -- a good view makes the leader calm
    have start : Calm e w.1.col b Ξ (placesAt r α c (u + 1) l) (aimsAt r α c (u + 1) l) := by
      have hlu := D.lead u hl
      have hAu := hA u u1 (by omega)
      have hH := anch_home D.n5 (D.cells u) hAu
      rcases hS with ⟨H, h⟩ | ⟨a, ha, hS⟩
      · exact absurd ((SevenCalls.Even.home_iff u H).1 h) (hH H)
      obtain ⟨e1, -, -, Q, σ, d, hQ, hs, hT⟩ := hL
      rw [e1]
      have hv := view_pts hQ
      rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
      · exact absurd ((homeAt_iff hv).1 h) (hH _)
      · exact absurd ⟨_, (waitAt_iff hv).1 hW'⟩ (noW u (by omega))
      · exact absurd hlu.2 (h' b hlu.1)
      obtain rfl := wide_unique D.n5 hb₁ hlu.1 hw₁ hlu.2
      rcases hs with ⟨⟨a, -, hS⟩, hs⟩ | ⟨hno, -⟩
      · exact (anch_good D.n5 D.even (D.cells u) hAu hlu hQ hS hs).toward hT
      · refine absurd ⟨a, ha, ?_⟩ hno
        rw [Length.sight_insert _ hQ rfl]
        exact Length.sound_down _ hS
    have go : ∀ v, u + 1 ≤ v → v ≤ T → Calm e w.1.col b Ξ (placesAt r α c v l) (aimsAt r α c v l) := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => start
      | succ v v1 ih => exact fun v2 => Calm.next D (hA v (by omega) (by omega)) (D.lead v hl) (ih (by omega))
    exact go t u2 t2

/-- **`Rests` without the premise `Calm`.**  In the setting of `old_calls`: as soon as each leader has had a good view after `s`
and the called followers (at most three in each half) are near their rows again, places and targets, `Rests` holds; it then lasts
until the start is over, and `SevenRowGroups.xi_fixed` and `returns_last` apply.  That the called ones come back is a hypothesis
here. -/
theorem rests_again (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : Full e w.1.col) {s T : ℕ}
    (hOv : ∀ t ≤ T, ¬ Over r α c t) (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : Close e w.1.col Ξ (aimsAt r α c s)) :
    ∃ C : Finset (Fin w.1.n), (∀ b, Base w.1.n b → (C.filter fun f => Own b (colOf e f)).card ≤ 3) ∧
      ∀ t, s ≤ t → t ≤ T → (∀ b l, Leads (placesAt r α c t) b l → ∃ u, s ≤ u ∧ u < t ∧ Looking r α c u l ∧ Sees r α c u l) →
        (∀ f ∈ C, Fol e f → AtRow e w.1.col Ξ (placesAt r α c t) f ∧ AtRow e w.1.col Ξ (aimsAt r α c t) f) →
        ∀ t', t ≤ t' → t' ≤ T → SevenRowGroups.Rests r α c e Ξ t' := by
  obtain ⟨C, hC, hrun⟩ := old_calls D hFr hF hOv h1 h2
  refine ⟨C, hC, fun t t1 t2 hL hb t' t3 t4 => SevenRowGroups.rests_on D hFr hF.rich hOv ?_ t' t3 t4⟩
  obtain ⟨k1, -, -, k4⟩ := hrun t t1 t2
  have all : ∀ f, Fol e f → AtRow e w.1.col Ξ (placesAt r α c t) f ∧ AtRow e w.1.col Ξ (aimsAt r α c t) f := fun f hf => by
    by_cases hx : f ∈ C
    · exact hb f hx hf
    · exact k1 f hf hx
  refine ⟨⟨fun f hf => (all f hf).1.1, fun f hf => (all f hf.1).1.2 hf⟩,
    ⟨fun f hf => (all f hf).2.1, fun f hf => (all f hf.1).2.2 hf⟩, fun b l hl => ?_⟩
  obtain ⟨u, u1, u2, u3, u4⟩ := hL b l hl
  exact k4 b l u hl u1 u2 u3 u4

end oldruns

/-! ## Item (1): the witness -/

/-- The colours: alternating. -/
def hue (j : Fin 34) : Fin 2 := ⟨(j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The abscissae in the plane: robot `j` is in the column number `j` of the folded frame. -/
def absc (j : Fin 34) : ℝ :=
  if (j : ℕ) = 0 then -1 else if (j : ℕ) = 33 then 1 else if (j : ℕ) ≤ 16 then -((j : ℕ) : ℝ) - 1 / 2 else 67 / 2 - ((j : ℕ) : ℝ)

/-- The folded abscissae. -/
def fabs (j : Fin 34) : ℝ := if (j : ℕ) = 0 then -17 else if (j : ℕ) = 33 then 17 else ((j : ℕ) : ℝ) - 33 / 2

/-- The heights: the leaders at `0`, each follower on the row of its colour under `Ξ = 0`. -/
def hgt (j : Fin 34) : ℝ := if (j : ℕ) = 0 ∨ (j : ℕ) = 33 then 0 else -((((j : ℕ) % 2 : ℕ) : ℝ) + 3 / 2)

theorem half_w : half 34 = 33 / 2 := by unfold half; norm_num

theorem even_w : ¬ Odd 34 := by decide

theorem cases_w (j : Fin 34) : (j : ℕ) = 0 ∨ (j : ℕ) = 33 ∨ (1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 16) ∨ (17 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 32) := by
  have := j.isLt
  omega

theorem fold_w (j : Fin 34) : fold 34 (absc j) = fabs j := by
  unfold fold
  rw [ite_eq_right even_w]
  unfold absc fabs
  rcases cases_w j with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by norm_num), Real.sign_of_neg (by norm_num)]; norm_num
  · have h0 : ¬ (j : ℕ) = 0 := by omega
    simp only [ite_eq_right h0, ite_eq_left h]
    rw [ite_eq_left (by norm_num), Real.sign_of_pos (by norm_num)]
    norm_num
  · have a1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
    have a2 : ((j : ℕ) : ℝ) ≤ 16 := by exact_mod_cast h2
    have h0 : ¬ (j : ℕ) = 0 := by omega
    have h3 : ¬ (j : ℕ) = 33 := by omega
    simp only [ite_eq_right h0, ite_eq_right h3, ite_eq_left h2]
    rw [abs_of_neg (by linarith), ite_eq_right (by linarith), ite_eq_left (by push_cast; linarith), Real.sign_of_neg (by linarith)]
    push_cast; ring
  · have a1 : (17 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
    have a2 : ((j : ℕ) : ℝ) ≤ 32 := by exact_mod_cast h2
    have h0 : ¬ (j : ℕ) = 0 := by omega
    have h3 : ¬ (j : ℕ) = 33 := by omega
    have h4 : ¬ (j : ℕ) ≤ 16 := by omega
    simp only [ite_eq_right h0, ite_eq_right h3, ite_eq_right h4]
    rw [abs_of_pos (by linarith), ite_eq_right (by linarith), ite_eq_left (by push_cast; linarith), Real.sign_of_pos (by linarith)]
    push_cast; ring

theorem base_w (b : ℝ) : Base 34 b ↔ b = 33 / 2 ∨ b = -(33 / 2) := by rw [base_even even_w, half_w]

theorem fcol_w (j : Fin 34) : FCol 34 j (fabs j) := by
  unfold FCol Sel fabs
  rw [half_w, base_w]
  rcases cases_w j with h | h | h | h
  · left
    rw [ite_eq_left h, h]
    refine ⟨.inr (by norm_num), ?_⟩
    rw [show (((0 : ℕ) : ℝ) - 33 / 2) = -(33 / 2) by norm_num, wide_neg_half (by norm_num)]
    constructor <;> norm_num
  · left
    rw [ite_eq_right (by omega), ite_eq_left h, h]
    refine ⟨.inl (by norm_num), ?_⟩
    rw [show (((33 : ℕ) : ℝ) - 33 / 2) = 33 / 2 by norm_num, wide_half (by norm_num)]
    constructor <;> norm_num
  all_goals
    right
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨?_, rfl⟩
    have a1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (j : ℕ) by omega)
    have a2 : ((j : ℕ) : ℝ) ≤ 32 := by exact_mod_cast (show (j : ℕ) ≤ 32 by omega)
    rintro (h | h) <;> linarith

/-- The start. -/
abbrev team : ColouredWorld := ⟨34, 2, hue, fun j => pt (absc j) (hgt j)⟩

theorem team_wf : team.WellFormed := by
  refine ⟨by show 0 < 34; norm_num, fun i j h => ?_, ?_⟩
  · have h1 : absc i = absc j := by
      have := congrArg (fun p : P => p 0) h
      simpa only [pt_zero] using this
    have h2 := fcol_w i
    rw [← fold_w, h1, fold_w] at h2
    exact Fin.ext (h2.index (by norm_num) (fcol_w j))
  · show ∀ i : Fin 34, ∃ j, j ≠ i ∧ hue j = hue i
    decide

/-- The start, with its conditions. -/
abbrev tw : SepWorld := ⟨team, team_wf⟩

theorem two_w : ∃ i j : Fin 34, hue i ≠ hue j := by decide

theorem frame_w : IsFrame tw.1.n 1 0 (Finset.univ.image tw.1.start) := by
  refine ⟨one_pos, fun i hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin 34)), ?_⟩⟩
  show FCol 34 i (fold 34 ((pt (absc ⟨i, hi⟩) (hgt ⟨i, hi⟩) 0 - 0) / 1))
  rw [pt_zero, sub_zero, div_one, fold_w]
  exact fcol_w ⟨i, hi⟩

theorem pal_w : palette hue = Finset.univ := by unfold palette; decide

theorem rk_w (c : Fin 2) : rk (palette hue) c = (c : ℕ) + 1 := by
  rw [pal_w]; unfold rk; revert c; decide

theorem row_w {j : Fin 34} (h : (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 33) : hgt j = rowOf hue 0 j := by
  unfold hgt rowOf row
  rw [ite_eq_right (by omega), rk_w]
  show _ = 0 - ((((j : ℕ) % 2 + 1 : ℕ) : ℝ) + 1 / 2)
  push_cast; ring

/-- Eight followers of one colour in one half. -/
theorem eight_w {b : ℝ} {c : Fin 2} (o : ℕ) (ho : 1 ≤ o ∧ o ≤ 18) (hc : ∀ i : Fin 8, hue ⟨2 * (i : ℕ) + o, by omega⟩ = c)
    (hb : ∀ i : Fin 8, 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - 33 / 2) * b) :
    8 ≤ (Finset.univ.filter fun f : Fin 34 => (Fol (Equiv.refl _) f ∧ Own b (colOf (Equiv.refl _) f)) ∧ hue f = c).card := by
  have hinj : Function.Injective fun i : Fin 8 => (⟨2 * (i : ℕ) + o, by omega⟩ : Fin 34) := fun i k h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)
  have h5 := Finset.card_image_of_injective (Finset.univ : Finset (Fin 8)) hinj
  rw [Finset.card_univ, Fintype.card_fin] at h5
  rw [← h5]
  refine Finset.card_le_card fun f hf => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun hB => ?_, ?_⟩, hc i⟩
  · have hB : Base 34 (((2 * (i : ℕ) + o : ℕ) : ℝ) - half 34) := hB
    rw [half_w, base_w] at hB
    have a1 : (1 : ℝ) ≤ ((2 * (i : ℕ) + o : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * (i : ℕ) + o by omega)
    have a2 : ((2 * (i : ℕ) + o : ℕ) : ℝ) ≤ 32 := by exact_mod_cast (show 2 * (i : ℕ) + o ≤ 32 by omega)
    rcases hB with h | h <;> linarith
  · show 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - half 34) * b
    rw [half_w]; exact hb i

theorem full_w : Full (Equiv.refl (Fin 34)) hue := by
  refine full_of_eight (by norm_num) even_w fun b hb => ⟨0, 1, by decide, ?_⟩
  rcases (base_w b).1 hb with rfl | rfl
  · have pos : ∀ o, 17 ≤ o → ∀ i : Fin 8, 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - 33 / 2) * (33 / 2) := fun o ho i => by
      have : (17 : ℝ) ≤ ((2 * (i : ℕ) + o : ℕ) : ℝ) := by exact_mod_cast (show 17 ≤ 2 * (i : ℕ) + o by omega)
      nlinarith
    exact ⟨eight_w 18 (by norm_num) (by decide) (pos 18 (by norm_num)), eight_w 17 (by norm_num) (by decide) (pos 17 le_rfl)⟩
  · have neg : ∀ o, o ≤ 2 → ∀ i : Fin 8, 0 ≤ (((2 * (i : ℕ) + o : ℕ) : ℝ) - 33 / 2) * -(33 / 2) := fun o ho i => by
      have : ((2 * (i : ℕ) + o : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show 2 * (i : ℕ) + o ≤ 16 by omega)
      nlinarith
    exact ⟨eight_w 2 (by norm_num) (by decide) (neg 2 le_rfl), eight_w 1 (by norm_num) (by decide) (neg 1 (by norm_num))⟩

theorem rich_w : Rich (Equiv.refl (Fin 34)) hue := full_w.rich

section witness

variable {δ : ℝ} {r : SepERun (axesAt δ) program tw.1 tw.junk}

/-- The places of the team in the folded frame. -/
theorem places_w {t : ℕ} (h : r.posAt t = tw.1.start) (j : Fin 34) : placesAt r 1 0 t j = (fabs j, hgt j) := by
  show ((fold 34 ((r.posAt t j 0 - 0) / 1), (r.posAt t j 1 - 0) / 1) : ℝ × ℝ) = _
  rw [h]
  show ((fold 34 ((pt (absc j) (hgt j) 0 - 0) / 1), (pt (absc j) (hgt j) 1 - 0) / 1) : ℝ × ℝ) = _
  rw [pt_zero, pt_one, sub_zero, sub_zero, div_one, div_one, fold_w]

/-- **Whenever all robots are at rest at the places of the start**, `Rests` holds and the start is not over. -/
theorem rests_w (D : Even r 1 0 (Equiv.refl _)) {t : ℕ} (h : r.posAt t = tw.1.start) (h' : aimAt r t = r.posAt t) :
    SevenRowGroups.Rests r 1 0 (Equiv.refl _) 0 t ∧ ¬ Over r 1 0 t := by
  have hp := places_w h
  have ha : aimsAt r 1 0 t = placesAt r 1 0 t := by
    show shape _ 1 0 (aimAt r t) = shape _ 1 0 (r.posAt t)
    rw [h']
  have out : ∀ b l, Leads (placesAt r 1 0 t) b l → offs b (placesAt r 1 0 t l).1 = 1 / 2 := fun b l hl => by
    have h1 := ((Settle.lead_iff D.n5 (D.cells t)).1 hl).2
    have h1 : b = (((l : Fin 34) : ℕ) : ℝ) - half 34 := h1
    have h2 := (base_w b).1 hl.1
    rw [half_w] at h1
    have e1 : (placesAt r 1 0 t l).1 = fabs l := by rw [hp l]
    rw [e1]
    unfold fabs offs
    rcases h2 with h2 | h2
    · have h3 : (((l : Fin 34) : ℕ) : ℝ) = (33 : ℕ) := by push_cast; linarith
      have h3 : ((l : Fin 34) : ℕ) = 33 := by exact_mod_cast h3
      rw [ite_eq_right (by rw [h2]; norm_num), ite_eq_right (by omega), ite_eq_left h3, h2, Real.sign_of_pos (by norm_num)]
      norm_num
    · have h3 : (((l : Fin 34) : ℕ) : ℝ) = (0 : ℕ) := by push_cast; linarith
      have h3 : ((l : Fin 34) : ℕ) = 0 := by exact_mod_cast h3
      rw [ite_eq_right (by rw [h2]; norm_num), ite_eq_left h3, h2, Real.sign_of_neg (by norm_num)]
      norm_num
  have onrow : ∀ f : Fin 34, Fol (Equiv.refl _) f → (placesAt r 1 0 t f).2 = rowOf hue 0 f := fun f hf => by
    rw [hp f]
    refine row_w ⟨fun h0 => hf ?_, fun h0 => hf ?_⟩
    · show Base 34 (((f : ℕ) : ℝ) - half 34)
      rw [h0, half_w, base_w]; right; norm_num
    · show Base 34 (((f : ℕ) : ℝ) - half 34)
      rw [h0, half_w, base_w]; left; norm_num
  have close : Close (Equiv.refl _) hue 0 (placesAt r 1 0 t) :=
    ⟨fun f hf => by rw [onrow f hf, sub_self, abs_zero]; norm_num, fun f hf => onrow f hf.1⟩
  refine ⟨⟨close, by rw [ha]; exact close, fun b l hl => ?_⟩, ?_⟩
  · rw [ha]
    exact SevenRowGroups.calm_self (.inl (by rw [out b l hl]; norm_num))
  · obtain ⟨l, hl⟩ := SevenColumnReturns.lead_at D.n5 (D.cells t) ((base_w _).2 (.inl rfl))
    exact open_of_out hl (by rw [out _ l hl]; norm_num)

/-- In every admitted run the cell of robot `j` is number `j`. -/
theorem even_w' (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) tw.1 r) : Even r 1 0 (Equiv.refl _) := by
  obtain ⟨e, D⟩ := even_of hδ hr (by show 5 ≤ 34; norm_num) two_w even_w frame_w
  have : e = Equiv.refl _ := Equiv.ext fun j => Fin.ext (by
    have h1 : FCol 34 (e j) (placesAt r 1 0 0 j).1 := D.cells 0 j
    rw [places_w (start_at hr) j] at h1
    exact h1.index (by norm_num) (fcol_w j))
  rw [this] at D
  exact D

/-- **Item (1), the witness.**  The start `tw` has 34 robots, two colours, and is a frame; in every admitted run from it `Full` holds (so `Rich`, by `Full.rich`), and at time
`0` the followers rest on the rows of `Ξ = 0`, the leaders are calm, and the start is not over. -/
theorem witness (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) tw.1 r) :
    IsFrame tw.1.n 1 0 (Finset.univ.image tw.1.start) ∧ Even r 1 0 (Equiv.refl _) ∧ Full (Equiv.refl (Fin tw.1.n)) tw.1.col ∧
      SevenRowGroups.Rests r 1 0 (Equiv.refl _) 0 0 ∧ ¬ Over r 1 0 0 := by
  have D := even_w' hδ hr
  exact ⟨frame_w, D, full_w, rests_w D (start_at hr) rfl⟩

/-- **In every admitted run from `tw`** the rest lasts, and the start is not over, as long as at each time some leader is more than `2/5` outside
its base. -/
theorem witness_lasts (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) tw.1 r) {T : ℕ}
    (hT : ∀ t ≤ T, ∃ b l, Leads (placesAt r 1 0 t) b l ∧ 2 / 5 < offs b (placesAt r 1 0 t l).1) :
    ∀ t ≤ T, SevenRowGroups.Rests r 1 0 (Equiv.refl _) 0 t ∧ ¬ Over r 1 0 t := by
  obtain ⟨hF, D, hR, h0, -⟩ := witness hδ hr
  have hO : ∀ t ≤ T, ¬ Over r 1 0 t := fun t ht => by
    obtain ⟨b, l, hl, ho⟩ := hT t ht
    exact open_of_out hl ho
  exact fun t ht => ⟨SevenRowGroups.rests_on D hF hR.rich hO h0 t (Nat.zero_le t) ht, hO t ht⟩

/-- The run `r`, delayed by `T` idle events. -/
def delay (r : SepERun (axesAt δ) program tw.1 tw.junk) (T : ℕ) : SepERun (axesAt δ) program tw.1 tw.junk where
  c₀ := r.c₀
  ev k := if k < T then .idle else r.ev (k - T)
  adv k := if k < T then r.adv 0 else r.adv (k - T)

theorem delay_before (r : SepERun (axesAt δ) program tw.1 tw.junk) (T : ℕ) : ∀ k ≤ T, (delay r T).state k = r.state 0
  | 0, _ => rfl
  | k + 1, h => by
    have h1 : (delay r T).ev k = .idle := ite_eq_left h
    show ((delay r T).state k).run _ _ ((delay r T).adv k) ((delay r T).ev k) = _
    rw [h1, delay_before r T k (Nat.le_of_succ_le h)]
    rfl

theorem delay_after (r : SepERun (axesAt δ) program tw.1 tw.junk) (T : ℕ) : ∀ k, (delay r T).state (T + k) = r.state k
  | 0 => delay_before r T T le_rfl
  | k + 1 => by
    have h1 : (delay r T).ev (T + k) = r.ev k := (ite_eq_right (by omega)).trans (by rw [Nat.add_sub_cancel_left])
    have h2 : (delay r T).adv (T + k) = r.adv k := (ite_eq_right (by omega)).trans (by rw [Nat.add_sub_cancel_left])
    show ((delay r T).state (T + k)).run _ _ ((delay r T).adv (T + k)) ((delay r T).ev (T + k)) = _
    rw [h1, h2, delay_after r T k]
    rfl

theorem delay_admitted (hr : EAdmitted (axesAt δ) tw.1 r) (T : ℕ) : EAdmitted (axesAt δ) tw.1 (delay r T) := by
  refine ⟨hr.1, fun i s => ?_, fun k => ?_⟩
  · obtain ⟨u, hu, h1, y, h2⟩ := hr.2.1 i s
    refine ⟨T + u, by omega, ?_, y, ?_⟩
    · exact ((ite_eq_right (by omega)).trans (by rw [Nat.add_sub_cancel_left])).trans h1
    · rw [delay_after]; exact h2
  · by_cases hk : k < T
    · have : (delay r T).adv k = r.adv 0 := ite_eq_left hk
      rw [this]; exact hr.2.2 0
    · have : (delay r T).adv k = r.adv (k - T) := ite_eq_right hk
      rw [this]; exact hr.2.2 _

/-- **For every `T` there is an admitted run** from `tw` with `Rich`, in which `Rests` holds and the start is not over at all times up to `T`.  (Up
to `T` no robot does anything in it.) -/
theorem witness_long (hδ : 0 < δ) (T : ℕ) : ∃ r : SepERun (axesAt δ) program tw.1 tw.junk, EAdmitted (axesAt δ) tw.1 r ∧
    Rich (Equiv.refl (Fin tw.1.n)) tw.1.col ∧ ∀ t ≤ T, SevenRowGroups.Rests r 1 0 (Equiv.refl _) 0 t ∧ ¬ Over r 1 0 t := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt δ) program team tw.junk (by show 0 < 34; norm_num)
  have hr' := delay_admitted hr T
  have D := even_w' hδ hr'
  refine ⟨delay r T, hr', rich_w, fun t ht => ?_⟩
  have hst := delay_before r T t ht
  have hp : (delay r T).posAt t = r.posAt 0 := by
    funext i
    show (((delay r T).state t).conf i).1.1 = ((r.state 0).conf i).1.1
    rw [hst]
  have ha : aimAt (delay r T) t = aimAt r 0 := by
    funext i
    show Two.aimBy program ((delay r T).state t) i = Two.aimBy program (r.state 0) i
    rw [hst]
  refine rests_w D (hp.trans (start_at (w := tw) hr)) ?_
  rw [ha, hp]
  rfl

end witness

end SevenRowCalm

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
