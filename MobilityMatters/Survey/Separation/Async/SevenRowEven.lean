module

public import MobilityMatters.Survey.Separation.Async.SevenRowRest

@[expose] public section

/-!
# Seventh revision for `separation/async`: `RowOver` for even `n`, a leader that stays outside its base

Hub task 7183.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`RowOverFor` for even `n` is neither proved nor refuted here.**  It is proved in three cases and reduced to the two
others, `InsideEnds` and `CrossEnds`.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188, `n` even: while a leader is outside its base no view is sound | `SevenRowEven.unsound_out` | PROVED |
| ours, `n` even: with the followers on the row and a leader outside its base, followers stay and leaders break | `SevenRowEven.look_foll`, `SevenRowEven.look_lead` | PROVED |
| ours, `n` even, `4 N` epochs: one leader stays outside its base, the old way of one leader misses the place `2/5` | `SevenRowEven.out_ends`, `SevenRowEven.rowOver_even_out` | PROVED, a special case of `RowOver` |
| ours, `n` even: both leaders have their old targets at `2/5`, and one leader has its place and its target outside its base (`Outer`) | `SevenRowEven.rowOver_even_wait` | PROVED, a special case of `RowOver` |
| ours, `n` even: both leaders rest on their bases | `SevenRowEven.rowOver_even_home` | PROVED, a special case of `RowOver` |
| ours, `n` even: both leaders rest at the start, one of them outside its base, or both on their bases | `SevenRowEven.rowOver_even_idle` | PROVED, a special case of `RowOver` |
| ours: no leader has its place and its target outside its base, and not both rest at home | `SevenRowEven.InsideEnds` | REFUTED: `not_insideEnds` (`Async/SevenRowInside.lean`, task 7193); a larger distance is open |
| ours: one leader has its place and its target outside its base (`Outer`), the old way of every leader meets `2/5`, and one of them does not end there | `SevenRowEven.CrossEnds` | REFUTED: `not_crossEnds` (`Async/SevenRowCross.lean`, task 7194); a larger distance is open |
| ours, S5 for all even `n` | `SevenRowEven.rowOver_even_of : InsideEnds → CrossEnds → RowOverFor (¬ Odd)` | PROVED (CONDITIONAL: `InsideEnds`, `CrossEnds`); both hypotheses and the conclusion are false |

The constant is `C = 120` in the cases that are proved.  `N` is a number of least moves with `2 κ + 2 ≤ N δ / α` and
`1 ≤ N δ / α`, `κ` the number of colours.  The excluded cases are gaps of our proof, not restrictions of the paper.

## Why

For even `n` the abscissae are folded, so the two leaders are the end columns of the folded grid.  `Sound` asks every
leader to be not outside its base (`offs ≤ 0`).  So a leader with `offs > 0` makes the views of all robots unsound, and
it stays outside: a break moves it down, or towards `2/5`.  There is no homecoming, since then a leader outside its base
is above the followers.  So followers only move in a complete break.  On the row that needs both leaders at `2/5` at one
time; if the way of one of them misses `2/5`, it does not happen.  That leader goes down to `2 κ + 2` below the row and
out to `2/5`, and waits there; the other one comes to it.

## What is left (a flat list)

1. `InsideEnds`.  A leader inside its base passes places in which the views are sound while it goes down, so a follower
   can be called and the other leader can serve.  The start with both leaders at rest, none outside its base and one of
   them inside, belongs here, and so does a start with both old targets at `2/5` while no leader stands outside its base
   (`Outer` fails).  A bound by the followers already served by each leader is missing.
2. `CrossEnds` with a larger distance (as stated it is false, `SevenRowCross.not_crossEnds`).  Both leaders can be at `2/5` at one time while a move is pending; then rule W sends followers to `1/10`
   below the row, and a transient homecoming (as in `SevenPhi.bad_run`) can call a leader home.

Which lemmas for odd `n` carry over: `row_units`, `budget`, `near_plane`, `cells_run`, `epochs_falls`, `Toward.vert` are
used here.  `SevenRow.way_ends`, `SevenRowRest.far_ends`, `unsound`, `unsound_above`, `break_dest` do not: they use that
there is one leader and that its base is the middle column.

## Search: evidence, not a proof

Own C++ program with the literal rule, **doubles, tolerance `10⁻⁷`, not exact arithmetic**, about 26 CPU-minutes, starts:
level rows, leaders at any level offset, with or without an old target of rule C.

* **State graphs**, `n = 6, 8` with two and three colours, `n = 10` with three: 515 starts, 67 cut off at the limit of
  states; no fair loop; lowest target `3 κ + 5/2` below the row, the statement allows `3 κ + 3`.  Only the last 34 starts
  (16 cut off) had leaders inside their bases, so the evidence for `InsideEnds` is weak.
* **Time**, about 37000 walks in rounds, least move `1/4` or `1/8`, `n = 6, 8, 10`: at most `1.3 ⌈(n - 1)/δ⌉` epochs.
  These are random walks and no worst case.
* **Control**: transient complete breaks and the rise of `phi` by `2` of task 7160 are met.
* **Not searched**: `n > 10`, more than three colours, old targets of followers, the start of `SevenPhi.bad_run` (no level
  row).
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

namespace SevenRowEven

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts offs_mix offs_self offs_zero part_fst part_snd Toward)
open SevenRow (abs_mix side_mix Close)
open SevenRowRest (RowOverFor OverNear row_units near_plane budget cells_run)

variable {n m : ℕ}

/-! ## A leader outside its base -/

theorem base_ne (ho : ¬ Odd n) (hn : 5 ≤ n) {b : ℝ} (hb : Base n b) : b ≠ 0 := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  rcases (base_even ho).1 hb with rfl | rfl
  · rw [hh]; intro h; linarith
  · rw [hh]; intro h; linarith

theorem offs_eq {b : ℝ} (hb : b ≠ 0) (u : ℝ) : offs b u = Real.sign b * (u - b) := by
  unfold offs; rw [ite_eq_right hb]

/-- **A leader outside its base makes every view unsound**, for a base that is not the middle column. -/
theorem unsound_out {K : Finset (Fin m)} {S : GridView m} {b : ℝ} (hb : Base n b) (h0 : b ≠ 0) {l : (ℝ × ℝ) × Fin m}
    (hl : l ∈ S) (hw : Wide l.1.1 b) (h : 0 < offs b l.1.1) : ¬ Sound n K S := fun hS =>
  (hS.1 b hb l hl hw).2 (by unfold Outside; rw [ite_eq_right h0, ← offs_eq h0]; exact h)

/-- Leaders are at most `1` from the place `2/5`. -/
theorem offs_near {b u : ℝ} (h0 : b ≠ 0) (hw : Wide u b) : |offs b u - 2 / 5| ≤ 1 := by
  unfold Wide at hw
  rw [ite_eq_right h0, ← offs_eq h0] at hw
  rw [abs_le]; constructor <;> linarith [hw.1, hw.2]

/-- A target on the way sideways to `2/5`. -/
theorem toward_lane {q b : ℝ} (hq : 0 ≤ q) (h0 : b ≠ 0) {a z s : ℝ × ℝ} (h : Toward q a z s)
    (h1 : offs b s.1 = 2 / 5) (h2 : s.2 = 0) : z.2 = a.2 ∧ (0 < offs b a.1 → 0 < offs b z.1) ∧
      |offs b z.1 - 2 / 5| ≤ |offs b a.1 - 2 / 5| ∧ 0 ≤ (offs b a.1 - 2 / 5) * (offs b z.1 - 2 / 5) ∧
      |offs b z.1 - 2 / 5| ≤ max 0 (|offs b a.1 - 2 / 5| - q) := by
  obtain ⟨β, b0, b1, rfl, hd⟩ := h
  have e1 : offs b (partWay a (s.1, s.2 + a.2) β).1 = offs b a.1 + β * (2 / 5 - offs b a.1) := by
    rw [part_fst, offs_mix (fun h => absurd h h0) b0 b1, h1]
  have e2 : (partWay a (s.1, s.2 + a.2) β).2 = a.2 := by rw [part_snd, h2]; ring
  have e3 : offs b a.1 + β * (2 / 5 - offs b a.1) - 2 / 5 = (1 - β) * (offs b a.1 - 2 / 5) := by ring
  have b1' : 0 ≤ 1 - β := sub_nonneg.2 b1
  have p0 := abs_nonneg (offs b a.1 - 2 / 5)
  have p1 := mul_nonneg b0 p0
  have hd : β = 1 ∨ q ≤ β * |offs b a.1 - 2 / 5| := by
    refine hd.imp id fun hd => (sq_le_sq₀ hq p1).1 (hd.trans (le_of_eq ?_))
    unfold Six.Service.sqDist
    have e4 : (partWay a (s.1, s.2 + a.2) β).1 - a.1 = β * (s.1 - a.1) := by rw [part_fst]; ring
    have e5 : (s.1 - a.1) ^ 2 = (offs b a.1 - 2 / 5) ^ 2 := by
      rw [← h1, offs_eq h0, offs_eq h0]
      rcases sign_cases h0 with e | e <;> rw [e] <;> ring
    rw [e2, e4, mul_pow, mul_pow, sq_abs, e5]; ring
  rw [e1, e2, e3, abs_mul, abs_of_nonneg b1']
  refine ⟨rfl, fun hp => ?_, by linarith, ?_, ?_⟩
  · rcases b0.eq_or_lt with rfl | h
    · linarith
    · have := mul_nonneg b1' hp.le
      linarith
  · have := mul_nonneg b1' (mul_self_nonneg (offs b a.1 - 2 / 5))
    linarith
  · rcases hd with rfl | hd
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

/-! ## The states -/

/-- **The pending move of a leader** at base `b`, from `a` to `z`: along the row `ρ`; or down, not below `D`; or sideways
towards `2/5` at the height `D`. -/
def Kind (D ρ b : ℝ) (a z : ℝ × ℝ) : Prop :=
  (a.2 = ρ ∧ z.2 = ρ) ∨ (z.1 = a.1 ∧ D ≤ z.2 ∧ z.2 ≤ a.2 ∧ a.2 ≤ ρ) ∨
    (a.2 = D ∧ z.2 = D ∧ |offs b z.1 - 2 / 5| ≤ |offs b a.1 - 2 / 5| ∧ 0 ≤ (offs b a.1 - 2 / 5) * (offs b z.1 - 2 / 5))

theorem Kind.le {D ρ b : ℝ} {a z : ℝ × ℝ} (hD : D < ρ) (h : Kind D ρ b a z) :
    a.2 ≤ ρ ∧ D ≤ a.2 ∧ D ≤ z.2 ∧ z.2 ≤ a.2 := by
  rcases h with ⟨h, h'⟩ | ⟨-, h1, h2, h3⟩ | ⟨h, h', -⟩
  · rw [h, h']; exact ⟨le_rfl, hD.le, hD.le, le_rfl⟩
  · exact ⟨h3, h1.trans h2, h1, h2⟩
  · rw [h, h']; exact ⟨hD.le, le_rfl, le_rfl, le_rfl⟩

theorem Kind.move {D ρ b β : ℝ} {a z : ℝ × ℝ} (h0 : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : Kind D ρ b a z) :
    Kind D ρ b (partWay a z β) z := by
  rcases h with ⟨h, h'⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h', h1, h2⟩
  · exact .inl ⟨by rw [part_snd, h, h']; ring, h'⟩
  · have p1 := mul_nonneg b0 (sub_nonneg.2 h2)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
    refine .inr (.inl ⟨by rw [part_fst, h]; ring, h1, ?_, ?_⟩) <;> rw [part_snd] <;> linarith
  · have e : offs b (partWay a z β).1 - 2 / 5 =
        offs b a.1 - 2 / 5 + β * (offs b z.1 - 2 / 5 - (offs b a.1 - 2 / 5)) := by
      rw [part_fst, offs_mix (fun h => absurd h h0) b0 b1]; ring
    refine .inr (.inr ⟨by rw [part_snd, h, h']; ring, h', ?_, ?_⟩) <;> rw [e]
    · rw [abs_mix h2 b0 b1]
      have := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)
      linarith
    · exact (side_mix h2 b0 b1).1

/-- **The row with a leader outside its base**: the followers rest on `ρ`, the leaders have moves of the three kinds, and
the leader `l` has its place and its target outside its base `b`. -/
structure Row (D ρ : ℝ) (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop where
  foll : ∀ f, Inner n (x f).1 → (x f).2 = ρ ∧ (y f).2 = ρ
  lead : ∀ b l, Leads x b l → Kind D ρ b (x l) (y l)
  out : Leads x b l ∧ 0 < offs b (x l).1 ∧ 0 < offs b (y l).1

/-- **The leader `l` misses `2/5` on the row**: it is at the height `D`, or its place and its target are on one side of
`2/5`. -/
def Miss (D : ℝ) (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop :=
  Leads x b l ∧ ((x l).2 = D ∨ 0 < (offs b (x l).1 - 2 / 5) * (offs b (y l).1 - 2 / 5))

variable {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {D ρ b₁ b₂ : ℝ} {l₁ l₂ : Fin n}

theorem Row.not_home (hD : D < ρ) (hn : 5 ≤ n) (hc : Cells x e) (h : Row D ρ x y b₁ l₁) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨f, hf⟩ := inner_ex hn hc
  obtain ⟨hl, a, -⟩ := h.out
  have e1 := h1 f hf
  rw [(h.foll f hf).1] at e1
  linarith [(h2 b₁ l₁ hl).2, ((h.lead b₁ l₁ hl).le hD).1]

theorem Row.settled (hD : D < ρ) (h : Row D ρ x y b₁ l₁) (hM : Miss D x y b₂ l₂) (hW : ∃ h, WaitX x h) : Settled x y := by
  obtain ⟨k, w1, w2⟩ := hW
  have ek : k = D := by
    obtain ⟨hl, h' | h'⟩ := hM
    · rw [← (w1 b₂ l₂ hl).2, h']
    · rw [(w1 b₂ l₂ hl).1, sub_self, zero_mul] at h'
      exact absurd h' (lt_irrefl _)
  intro b l hl
  obtain ⟨a, a'⟩ := w1 b l hl
  rw [ek] at a'
  refine ⟨⟨a, ?_⟩, fun f hf => ?_⟩
  · rcases h.lead b l hl with ⟨d, -⟩ | ⟨d, -⟩ | ⟨-, -, d, -⟩
    · linarith
    · rw [d]; exact a
    · rw [a, sub_self, abs_zero] at d
      linarith [abs_eq_zero.1 (le_antisymm d (abs_nonneg _))]
  · obtain ⟨d, d'⟩ := h.foll f hf
    rw [a', d, d']; constructor <;> linarith

/-! ## What the robots do -/

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

/-- Every robot is in the view. -/
theorem in_view (hQ : Sight (lower (x i).2 x) col i Q) (c : Fin m) (j : Fin n) :
    ∃ q ∈ insert (((x i).1, 0), c) Q, q.1.1 = (x j).1 := by
  by_cases hj : j = i
  · subst hj; exact ⟨_, Finset.mem_insert_self _ _, rfl⟩
  · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩

/-- **A follower stays** while a leader is outside its base and the break is not complete. -/
theorem look_foll (ho : ¬ Odd n) (hn : 5 ≤ n) (hD : D < ρ) (hc : Cells x e) (h : Row D ρ x y b₁ l₁)
    (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hi : Inner n (x i).1) : s = ((x i).1, 0) := by
  have hv := view_pts hQ
  obtain ⟨hl, h1, -⟩ := h.out
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home hD hn hc)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨⟨c, -, f, -, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      obtain ⟨q, hq, e1⟩ := in_view hQ c l₁
      have hm := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1)) hq
      exact unsound_out hl.1 (base_ne ho hn hl.1) hm (by show Wide q.1.1 b₁; rw [e1]; exact hl.2)
        (by show 0 < offs b₁ q.1.1; rw [e1]; exact h1) hS
    · exact hs
  · exact absurd hi hi'

/-- **The destinations of a leader** at base `b`: at `2/5` a height `L` between `D` and its own, the height of some
leader, and `D` if the other leader waits at `D`; else sideways to `2/5` if it is at `D`, and else down to `D`. -/
theorem lead_dest (ho : ¬ Odd n) (hn : 5 ≤ n) (hD : D = ρ - 2 * ((palette col).card : ℝ) - 2) (hc : Cells x e)
    (h : Row D ρ x y b₁ l₁) (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) {b : ℝ} (hi : Leads x b i) :
    (offs b (x i).1 = 2 / 5 ∧ ∃ L, D ≤ L ∧ L ≤ (x i).2 ∧ (∃ b' j, Leads x b' j ∧ L = (x j).2) ∧
      (∀ b' l', Leads x b' l' → l' ≠ i → offs b' (x l').1 = 2 / 5 → (x l').2 = D → L = D) ∧ s = ((x i).1, L - (x i).2)) ∨
    (offs b (x i).1 ≠ 2 / 5 ∧ (((x i).2 = D ∧ offs b s.1 = 2 / 5 ∧ s.2 = 0) ∨
      (D < (x i).2 ∧ s = ((x i).1, D - (x i).2)))) := by
  have k0 : (0 : ℝ) ≤ ((palette col).card : ℝ) := Nat.cast_nonneg _
  have hD' : D < ρ := by linarith
  have hv := view_pts hQ
  have h0 := base_ne ho hn hi.1
  obtain ⟨hl, h1, -⟩ := h.out
  have hle := fun {b l} (hl : Leads x b l) => (h.lead b l hl).le hD'
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨hi', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home hD' hn hc)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · exact absurd hi.2 (hi' b hi.1)
  obtain rfl := wide_unique hn hi.1 hb' hi.2 hw'
  rcases hs with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, v, ⟨⟨q, hq, hf, hv1⟩, -⟩, hB⟩
  · obtain ⟨q, hq, e1⟩ := in_view hQ c l₁
    exact absurd hS (unsound_out hl.1 (base_ne ho hn hl.1) hq (by rw [e1]; exact hl.2) (by rw [e1]; exact h1))
  obtain ⟨q1, q2⟩ := tidy_inner hn hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 q1
  have ev : v = ρ - (x i).2 := by
    have e1 : (x j).2 - (x i).2 = v := hv1
    rw [← e1, (h.foll j q2).1]
  subst ev
  have xi := hle hi
  rcases hB with ⟨a, ⟨-, l, hl', ⟨b₃, hb₃, hne, hw₃, h25, hlt, -⟩, rfl⟩ | ⟨hnl, ⟨-, rfl⟩ | ⟨hno, -⟩⟩⟩ |
    ⟨a, ⟨hd, rfl⟩ | ⟨hd, ⟨hh, -⟩ | ⟨-, rfl⟩⟩⟩
  · obtain ⟨j', -, rfl⟩ := (hQ l).1 hl'
    have hlt : (x j').2 - (x i).2 < 0 := hlt
    have hj : Leads x b₃ j' := ⟨hb₃, hw₃⟩
    refine .inl ⟨a, (x j').2, (hle hj).2.1, by linarith, ⟨b₃, j', hj, rfl⟩, fun b' l' hl'' hne' _ e2 => ?_, rfl⟩
    have hbb : b' ≠ b := fun e => hne' (lead_one hn hc (e ▸ hl'') hi)
    obtain rfl := base_third hi.1 hl''.1 hb₃ hbb hne
    rw [← lead_one hn hc hl'' hj]; exact e2
  · refine .inl ⟨a, (x i).2, xi.2.1, le_rfl, ⟨b, i, hi, rfl⟩, fun b' l' hl'' hne' e1 e2 => ?_, by rw [sub_self]⟩
    by_contra hneD
    have hlt : D < (x i).2 := lt_of_le_of_ne xi.2.1 (Ne.symm hneD)
    refine hnl ⟨_, hQ.mem hne', b', hl''.1, fun e => hne' (lead_one hn hc (e ▸ hl'') hi), hl''.2, e1, ?_, ?_⟩
    · show (x l').2 - (x i).2 < 0; linarith
    · show (x l').2 - (x i).2 ≤ ρ - (x i).2 + 1 / 10; linarith
  · exact absurd (by linarith [xi.1]) hno
  · refine .inr ⟨a, .inl ⟨by linarith [xi.2.1], ?_, rfl⟩⟩
    show offs b (b + outward σ b (x i).1 * (2 / 5)) = 2 / 5
    unfold outward
    rw [offs_eq h0, ite_eq_right h0]
    rcases sign_cases h0 with e | e <;> rw [e] <;> ring
  · exact absurd hh.2 (by linarith [xi.1])
  · refine .inr ⟨a, .inr ⟨by linarith, Prod.ext rfl ?_⟩⟩
    show ρ - (x i).2 - 2 * _ - 2 = D - (x i).2
    linarith

/-- What a *Look* does to the target `z` of the leader `i` at base `b`; `q` is the least move. -/
def Seen (D q : ℝ) (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop :=
  (offs b (x i).1 = 2 / 5 ∧ ∃ L, D ≤ L ∧ L ≤ (x i).2 ∧ (∃ b' j, Leads x b' j ∧ L = (x j).2) ∧
      (∀ b' l', Leads x b' l' → l' ≠ i → offs b' (x l').1 = 2 / 5 → (x l').2 = D → L = D) ∧
      z.1 = (x i).1 ∧ L ≤ z.2 ∧ z.2 ≤ (x i).2 ∧ z.2 - L ≤ max 0 ((x i).2 - L - q)) ∨
  (offs b (x i).1 ≠ 2 / 5 ∧ (((x i).2 = D ∧ z.2 = D ∧ (0 < offs b (x i).1 → 0 < offs b z.1) ∧
      |offs b z.1 - 2 / 5| ≤ |offs b (x i).1 - 2 / 5| ∧ 0 ≤ (offs b (x i).1 - 2 / 5) * (offs b z.1 - 2 / 5) ∧
      |offs b z.1 - 2 / 5| ≤ max 0 (|offs b (x i).1 - 2 / 5| - q)) ∨
    (D < (x i).2 ∧ z.1 = (x i).1 ∧ D ≤ z.2 ∧ z.2 ≤ (x i).2 ∧ z.2 - D ≤ max 0 ((x i).2 - D - q))))

theorem look_lead {q : ℝ} (hq : 0 ≤ q) (ho : ¬ Odd n) (hn : 5 ≤ n) (hD : D = ρ - 2 * ((palette col).card : ℝ) - 2)
    (hc : Cells x e) (h : Row D ρ x y b₁ l₁) (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) {z : ℝ × ℝ} (hT : Toward q (x i) z s) {b : ℝ} (hi : Leads x b i) :
    Seen D q x b i z := by
  rcases lead_dest ho hn hD hc h hW hQ hs hi with ⟨a, L, a1, a2, a3, a4, rfl⟩ | ⟨a, ⟨a1, a2, a3⟩ | ⟨a1, rfl⟩⟩
  · exact .inl ⟨a, L, a1, a2, a3, a4, hT.vert hq a2⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := toward_lane hq (base_ne ho hn hi.1) hT a2 a3
    exact .inr ⟨a, .inl ⟨a1, c1.trans a1, c2, c3, c4, c5⟩⟩
  · exact .inr ⟨a, .inr ⟨a1, hT.vert hq a1.le⟩⟩

/-- A *Look* keeps the row. -/
theorem row_look {q : ℝ} (hq : 0 ≤ q) (ho : ¬ Odd n) (hn : 5 ≤ n) (hD : D = ρ - 2 * ((palette col).card : ℝ) - 2)
    (hc : Cells x e) (h : Row D ρ x y b₁ l₁) (hW : ¬ ∃ h, WaitX x h) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) (y' i) s) (hne : ∀ j, j ≠ i → y' j = y j) :
    Row D ρ x y' b₁ l₁ := by
  have k0 : (0 : ℝ) ≤ ((palette col).card : ℝ) := Nat.cast_nonneg _
  have hD' : D < ρ := by linarith
  have see := fun {b} (hi : Leads x b i) => look_lead hq ho hn hD hc h hW hQ hs hT hi
  refine ⟨fun f hf => ?_, fun b l hl => ?_, h.out.1, h.out.2.1, ?_⟩
  · obtain ⟨a, a'⟩ := h.foll f hf
    by_cases hj : f = i
    · subst hj
      rw [look_foll ho hn hD' hc h hW hQ hs hf] at hT
      obtain ⟨-, c2, c3, -⟩ := Toward.vert (k := (x f).2) hq (by rwa [sub_self]) le_rfl
      exact ⟨a, by linarith⟩
    · rw [hne f hj]; exact ⟨a, a'⟩
  · by_cases hj : l = i
    · subst hj
      have a0 := ((h.lead b l hl).le hD').1
      rcases see hl with ⟨-, L, a1, -, -, -, c1, c2, c3, -⟩ | ⟨-, ⟨a1, c1, -, c3, c4, -⟩ | ⟨-, c1, c2, c3, -⟩⟩
      · exact .inr (.inl ⟨c1, a1.trans c2, c3, a0⟩)
      · exact .inr (.inr ⟨a1, c1, c3, c4⟩)
      · exact .inr (.inl ⟨c1, c2, c3, a0⟩)
    · rw [hne l hj]; exact h.lead b l hl
  · obtain ⟨hl, a, a'⟩ := h.out
    by_cases hj : l₁ = i
    · subst hj
      rcases see hl with ⟨-, L, -, -, -, -, c1, -⟩ | ⟨-, ⟨-, -, c1, -⟩ | ⟨-, c1, -⟩⟩
      · rw [c1]; exact a
      · exact c1 a
      · rw [c1]; exact a
    · rw [hne l₁ hj]; exact a'

theorem miss_look {q : ℝ} (hM : Miss D x y b₂ l₂) (hne : ∀ j, j ≠ i → y' j = y j)
    (see : ∀ b, Leads x b i → Seen D q x b i (y' i)) : Miss D x y' b₂ l₂ := by
  obtain ⟨hl, h⟩ := hM
  refine ⟨hl, ?_⟩
  by_cases hj : l₂ = i
  · subst hj
    rcases see b₂ hl with ⟨a, -⟩ | ⟨a, ⟨a1, -⟩ | ⟨-, c1, -⟩⟩
    · rw [a, sub_self, zero_mul] at h
      exact .inl (h.resolve_right (lt_irrefl _))
    · exact .inl a1
    · right; rw [c1]; exact mul_self_pos.2 (sub_ne_zero.2 a)
  · rw [hne l₂ hj]; exact h

end views

/-! ## The moves -/

theorem mix_pos {u v β : ℝ} (hu : 0 < u) (hv : 0 < v) (b0 : 0 ≤ β) (b1 : β ≤ 1) : 0 < u + β * (v - u) := by
  rcases b0.eq_or_lt with rfl | h
  · linarith
  · have := mul_nonneg (sub_nonneg.2 b1) hu.le
    linarith [mul_pos h hv]

theorem row_move (ho : ¬ Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Row D ρ x y b₁ l₁) {i : Fin n}
    {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    Row D ρ x' y b₁ l₁ := by
  refine ⟨fun f hf => ?_, fun b l hl => ?_, same_lead hn hc hc' h.out.1, ?_, h.out.2.2⟩
  · obtain ⟨a, a'⟩ := h.foll f (same_inner hn hc' hc hf)
    by_cases hj : f = i
    · subst hj; exact ⟨by rw [hi, part_snd, a, a']; ring, a'⟩
    · rw [hne f hj]; exact ⟨a, a'⟩
  · have a := h.lead b l (same_lead hn hc' hc hl)
    by_cases hj : l = i
    · subst hj; rw [hi]; exact a.move (base_ne ho hn hl.1) b0 b1
    · rw [hne l hj]; exact a
  · obtain ⟨hl, a, a'⟩ := h.out
    by_cases hj : l₁ = i
    · subst hj
      rw [hi, part_fst, offs_mix (fun h => absurd h (base_ne ho hn hl.1)) b0 b1]
      exact mix_pos a a' b0 b1
    · rw [hne l₁ hj]; exact a

theorem miss_move (ho : ¬ Odd n) (hn : 5 ≤ n) (hD : D < ρ) (hc : Cells x e) (hc' : Cells x' e) (h : Row D ρ x y b₁ l₁)
    (hM : Miss D x y b₂ l₂) {i : Fin n} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β)
    (hne : ∀ j, j ≠ i → x' j = x j) : Miss D x' y b₂ l₂ := by
  obtain ⟨hl, a⟩ := hM
  refine ⟨same_lead hn hc hc' hl, ?_⟩
  by_cases hj : l₂ = i
  · subst hj
    rw [hi]
    refine a.imp (fun a => ?_) fun a => ?_
    · obtain ⟨-, -, c1, c2⟩ := (h.lead b₂ l₂ hl).le hD
      rw [part_snd, show (y l₂).2 = (x l₂).2 by linarith, a]; ring
    · rw [part_fst, offs_mix (fun h => absurd h (base_ne ho hn hl.1)) b0 b1]
      have := mix_pos a (mul_self_pos.2 (right_ne_zero_of_mul a.ne')) b0 b1
      refine this.trans_le (le_of_eq ?_); ring
  · rw [hne l₂ hj]; exact a

/-! ## The run -/

section runs

open SevenOver (Looking unit_event robot_event completes_aims epochs_falls part_le_max)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- One event keeps the row, if the break is not complete. -/
theorem row_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {D ρ b₁ : ℝ} {l₁ : Fin w.1.n}
    (hD : D = ρ - 2 * ((palette w.1.col).card : ℝ) - 2)
    (h : Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    Row D ρ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) b₁ l₁ ∧
      ∀ b₂ l₂, Miss D (placesAt r α c t) (aimsAt r α c t) b₂ l₂ →
        Miss D (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) b₂ l₂ := by
  have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact ⟨h, fun _ _ h => h⟩
  · rw [h3]
    exact ⟨row_move ho hn hc hc' h b0 b1 hj hne, fun _ _ hM => miss_move ho hn (by linarith) hc hc' h hM b0 b1 hj hne⟩
  · rw [h1]
    exact ⟨row_look hq ho hn hD hc h hW hQ hs hT hne, fun _ _ hM => miss_look hM hne fun _ hi =>
      look_lead hq ho hn hD hc h hW hQ hs hT hi⟩

theorem epochs_later : ∀ {a s B T : ℕ}, r.EpochsBetween a s B → B ≤ T → r.EpochsBetween a s T
  | 0, _, _, _, h, hB => le_trans h hB
  | _ + 1, _, _, _, ⟨u, hu, h⟩, hB => ⟨u, hu, epochs_later h hB⟩

/-- The leader `p` at base `b` is **free** to go down: it is at `D`, or not at `2/5`, or the other leader waits at `D`. -/
def Free (D : ℝ) (x : Fin n → ℝ × ℝ) (b : ℝ) (p : Fin n) : Prop :=
  (x p).2 = D ∨ offs b (x p).1 ≠ 2 / 5 ∨ ∃ b' l', Leads x b' l' ∧ l' ≠ p ∧ offs b' (x l').1 = 2 / 5 ∧ (x l').2 = D

/-- **A free leader comes to `2/5` at the height `D`** in `2 N` epochs. -/
theorem free_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hα : 0 < α)
    (fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t)) {D ρ b₁ : ℝ} {l₁ : Fin w.1.n}
    (hD : D = ρ - 2 * ((palette w.1.col).card : ℝ) - 2)
    (h : ∀ t, s ≤ t → t ≤ T → Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁ ∧ ¬ ∃ h, WaitX (placesAt r α c t) h)
    {b : ℝ} {p : Fin w.1.n} (hp : ∀ t ≥ s, Leads (placesAt r α c t) b p)
    (hfree : ∀ t, s ≤ t → t ≤ T → Free D (placesAt r α c t) b p)
    (hN : 2 * ((palette w.1.col).card : ℝ) + 2 ≤ N * (δ / α)) (hT : r.EpochsBetween (N + N) s T) :
    (placesAt r α c T p).2 = D ∧ offs b (placesAt r α c T p).1 = 2 / 5 := by
  have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
  have hD' : D < ρ := by linarith
  have hq : 0 < δ / α := div_pos hδ hα
  have b0' := base_ne ho hn (hp s le_rfl).1
  have hle := fun t (ht : s ≤ t) (htT : t ≤ T) => ((h t ht htT).1.lead b p (hp t ht)).le hD'
  -- a Look of the leader
  have look : ∀ t, s ≤ t → t ≤ T → Looking r α c t p →
      (aimsAt r α c (t + 1) p).2 - D ≤ max 0 ((placesAt r α c t p).2 - D - δ / α) ∧ ((placesAt r α c t p).2 = D →
        |offs b (aimsAt r α c (t + 1) p).1 - 2 / 5| ≤ |offs b (placesAt r α c t p).1 - 2 / 5| ∧
        |offs b (aimsAt r α c (t + 1) p).1 - 2 / 5| ≤ max 0 (|offs b (placesAt r α c t p).1 - 2 / 5| - δ / α)) := by
    rintro t ht htT ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    obtain ⟨a, a'⟩ := h t ht htT
    obtain ⟨⟨e, hc, -⟩, -⟩ := unit_event hδ hr hn h2 (fr t ht)
    have x0 := (hle t ht htT).2.1
    rcases look_lead hq.le ho hn hD hc a a' hQ hs hTo (hp t ht) with
      ⟨d, L, a1, a2, -, a4, c1, c2, c3, c4⟩ | ⟨d, ⟨a1, c1, -, c3, -, c5⟩ | ⟨a1, c1, c2, c3, c4⟩⟩
    · refine ⟨?_, fun _ => by rw [c1, d, sub_self, abs_zero]; exact ⟨le_rfl, le_max_left _ _⟩⟩
      have : L = D := by
        rcases hfree t ht htT with f | f | ⟨b', l', f1, f2, f3, f4⟩
        · linarith
        · exact absurd d f
        · exact a4 b' l' f1 f2 f3 f4
      rw [← this]; exact c4
    · exact ⟨le_max_of_le_left (by linarith), fun _ => ⟨c3, c5⟩⟩
    · exact ⟨c4, fun h' => absurd h' a1.ne'⟩
  obtain ⟨B, hB, hBT⟩ := epochs_add N hT
  have sB := epochs_le hB
  have BT := epochs_le hBT
  -- down
  have low : ∀ u, B ≤ u → u ≤ T → (placesAt r α c u p).2 = D ∧ (aimsAt r α c u p).2 = D := by
    intro u Bu uT
    have f := epochs_falls (i := p) (d := δ / α) hq.le (X := fun t => (placesAt r α c t p).2 - D)
      (Y := fun t => (aimsAt r α c t p).2 - D) N (epochs_later hB Bu)
      (fun t h1 h3 => by
        rcases robot_event hδ hr hn h2 (fr t h1) p with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          show (placesAt r α c (t + 1) p).2 - D ≤ _
          rw [k1, part_snd]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) p).2 - D ≤ (aimsAt r α c t p).2 - D
          rw [hk.2.1]
          refine (look t h1 (by omega) hk).1.trans (max_le ?_ (by linarith))
          linarith [(hle t h1 (by omega)).2.1])
      (fun t h1 h3 => ⟨fun hk => (look t h1 (by omega) ((unit_event hδ hr hn h2 (fr t h1)).2.2 p hk)).1,
        fun hk => by simp only [completes_aims hk]⟩)
    obtain ⟨g1, g2, g3, g4⟩ := hle s le_rfl (by omega)
    have b1 : max ((placesAt r α c s p).2 - D) ((aimsAt r α c s p).2 - D) - N * (δ / α) ≤ 0 := by
      rw [sub_nonpos]; exact max_le (by linarith) (by linarith)
    rw [max_eq_left b1] at f
    obtain ⟨-, g6, g7, -⟩ := hle u (by omega) uT
    exact ⟨le_antisymm (by linarith [(le_max_left _ _).trans f]) g6,
      le_antisymm (by linarith [(le_max_right _ _).trans f]) g7⟩
  refine ⟨(low T BT le_rfl).1, ?_⟩
  -- sideways
  have f := epochs_falls (i := p) (d := δ / α) hq.le (X := fun t => |offs b (placesAt r α c t p).1 - 2 / 5|)
    (Y := fun t => |offs b (aimsAt r α c t p).1 - 2 / 5|) N hBT
    (fun t h1 h3 => by
      rcases robot_event hδ hr hn h2 (fr t (by omega)) p with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        show |offs b (placesAt r α c (t + 1) p).1 - 2 / 5| ≤ _
        rw [k1, part_fst, offs_mix (fun h => absurd h b0') b0 b1]
        refine le_trans ?_ (part_le_max b0 b1)
        have e1 : offs b (placesAt r α c t p).1 + β * (offs b (aimsAt r α c t p).1 - offs b (placesAt r α c t p).1) -
            2 / 5 = (1 - β) * (offs b (placesAt r α c t p).1 - 2 / 5) + β * (offs b (aimsAt r α c t p).1 - 2 / 5) := by
          ring
        rw [e1]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |offs b (aimsAt r α c (t + 1) p).1 - 2 / 5| ≤ |offs b (aimsAt r α c t p).1 - 2 / 5|
        rw [hk.2.1]
        exact ((look t (by omega) (by omega) hk).2 (low t h1 (by omega)).1).1)
    (fun t h1 h3 => ⟨fun hk => ((look t (by omega) (by omega)
        ((unit_event hδ hr hn h2 (fr t (by omega))).2.2 p hk)).2 (low t h1 (by omega)).1).2,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |offs b (placesAt r α c B p).1 - 2 / 5| |offs b (aimsAt r α c B p).1 - 2 / 5| - N * (δ / α) ≤ 0 := by
    obtain ⟨-, e, he⟩ := fr B sB
    have a := offs_near b0' (hp B sB).2
    have a' := offs_near b0' (same_lead (x' := aimsAt r α c B) hn (fun j => (he j).1) (fun j => (he j).2) (hp B sB)).2
    rw [sub_nonpos]; exact max_le (by linarith) (by linarith)
  rw [max_eq_left b1] at f
  linarith [abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))]

/-- **From the row to a settled break**, for even `n`, in `4 N` epochs: one leader stays outside its base, and one leader
misses `2/5` on the row. -/
theorem out_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {D ρ b₁ b₂ : ℝ}
    {l₁ l₂ : Fin w.1.n} (hD : D = ρ - 2 * ((palette w.1.col).card : ℝ) - 2)
    (h : Row D ρ (placesAt r α c s) (aimsAt r α c s) b₁ l₁) (hM : Miss D (placesAt r α c s) (aimsAt r α c s) b₂ l₂)
    (hN : 2 * ((palette w.1.col).card : ℝ) + 2 ≤ N * (δ / α)) (hT : r.EpochsBetween (N + N + (N + N)) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Settled (placesAt r α c t) (aimsAt r α c t) ∧
      Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁ := by
  have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
  have hD' : D < ρ := by linarith
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have key : ∀ t, s ≤ t → t ≤ T → (Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁ ∧
      ¬ ∃ h, WaitX (placesAt r α c t) h) ∧ Miss D (placesAt r α c t) (aimsAt r α c t) b₂ l₂ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => ⟨⟨h, fun hW => hno s le_rfl hT (h.settled hD' hM hW) h⟩, hM⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨a, a'⟩, a''⟩ := ih (by omega)
      obtain ⟨d, d'⟩ := row_step hδ hr ho hn h2 (fr t ht) hD a a'
      exact ⟨⟨d, fun hW => hno (t + 1) (by omega) hT (d.settled hD' (d' _ _ a'') hW) d⟩, d' _ _ a''⟩
  obtain ⟨B, hB, hBT⟩ := epochs_add (N + N) hT
  have sB := epochs_le hB
  have BT := epochs_le hBT
  have lead : ∀ {b l}, Leads (placesAt r α c s) b l → ∀ t ≥ s, Leads (placesAt r α c t) b l := fun hl t ht =>
    same_lead hn (hc s le_rfl) (hc t ht) hl
  have wait : ∀ u, B ≤ u → u ≤ T → (placesAt r α c u l₂).2 = D ∧ offs b₂ (placesAt r α c u l₂).1 = 2 / 5 :=
    fun u Bu uT => free_ends hδ hr ho hn h2 hFr.1 fr hD (T := u) (fun t a a' => (key t a (by omega)).1) (lead hM.1)
      (fun t a a' => (key t a (by omega)).2.2.imp id fun d => .inl fun d' => by
        rw [d', sub_self, zero_mul] at d; exact lt_irrefl _ d) hN (epochs_later hB Bu)
  have sT : s ≤ T := sB.trans BT
  refine (key T sT le_rfl).1.2 ⟨D, fun b l hl => ?_, fun f hf => ?_⟩
  · by_cases hj : l = l₂
    · subst hj
      obtain rfl := wide_unique hn hl.1 hM.1.1 hl.2 (lead hM.1 T sT).2
      exact (wait T BT le_rfl).symm
    · have hl := same_lead hn (hc T sT) (hc s le_rfl) hl
      exact (free_ends hδ hr ho hn h2 hFr.1 (fun t ht => fr t (by omega)) hD
        (fun t a a' => (key t (by omega) a').1) (fun t ht => lead hl t (by omega))
        (fun t a a' => .inr (.inr ⟨b₂, l₂, lead hM.1 t (by omega), Ne.symm hj, (wait t a a').2, (wait t a a').1⟩))
        hN hBT).symm
  · rw [((key T sT le_rfl).1.1.foll f hf).1]; linarith

/-- **Both old targets at `2/5`**: the break is settled on the row in `N` epochs, for even `n`. -/
theorem wait_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : ¬ Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {D ρ b₁ : ℝ}
    {l₁ : Fin w.1.n} (hD : D = ρ - 2 * ((palette w.1.col).card : ℝ) - 2)
    (h : Row D ρ (placesAt r α c s) (aimsAt r α c s) b₁ l₁)
    (hy : ∀ b l, Leads (placesAt r α c s) b l → ((placesAt r α c s l).2 = ρ ∧ (aimsAt r α c s l).2 = ρ) ∧
      offs b (aimsAt r α c s l).1 = 2 / 5)
    (hN : 1 ≤ N * (δ / α)) (hT : r.EpochsBetween N s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Settled (placesAt r α c t) (aimsAt r α c t) ∧
      Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁ := by
  have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
  have hD' : D < ρ := by linarith
  have hq : 0 < δ / α := div_pos hδ hFr.1
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  by_contra hno
  push Not at hno
  have settle : ∀ t, Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁ →
      (∀ b l, Leads (placesAt r α c t) b l → ((placesAt r α c t l).2 = ρ ∧ (aimsAt r α c t l).2 = ρ) ∧
        offs b (aimsAt r α c t l).1 = 2 / 5) → (∃ h, WaitX (placesAt r α c t) h) →
      Settled (placesAt r α c t) (aimsAt r α c t) := by
    rintro t a a' ⟨k, w1, -⟩ b l hl
    refine ⟨⟨(w1 b l hl).1, (a' b l hl).2⟩, fun f hf => ?_⟩
    rw [(a' b l hl).1.1, (a.foll f hf).1, (a.foll f hf).2]
    constructor <;> linarith
  have key : ∀ t, s ≤ t → t ≤ T → (Row D ρ (placesAt r α c t) (aimsAt r α c t) b₁ l₁ ∧
      ¬ ∃ h, WaitX (placesAt r α c t) h) ∧ ∀ b l, Leads (placesAt r α c t) b l →
        ((placesAt r α c t l).2 = ρ ∧ (aimsAt r α c t l).2 = ρ) ∧ offs b (aimsAt r α c t l).1 = 2 / 5 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => ⟨⟨h, fun hW => hno s le_rfl hT (settle s h hy hW) h⟩, hy⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨a, a'⟩, a''⟩ := ih (by omega)
      have d := (row_step hδ hr ho hn h2 (fr t ht) hD a a').1
      have d' : ∀ b l, Leads (placesAt r α c (t + 1)) b l →
          ((placesAt r α c (t + 1) l).2 = ρ ∧ (aimsAt r α c (t + 1) l).2 = ρ) ∧
            offs b (aimsAt r α c (t + 1) l).1 = 2 / 5 := by
        intro b l hl
        have hl := same_lead hn (hc (t + 1) (by omega)) (hc t ht) hl
        obtain ⟨⟨c1, c2⟩, c3⟩ := a'' b l hl
        rcases robot_event hδ hr hn h2 (fr t ht) l with ⟨β, b0, b1, k1, k3⟩ | ⟨k1, k3, -, Q, σ, z, hQ, hs, hTo⟩
        · rw [k3, k1, part_snd, c1, c2]; exact ⟨⟨by ring, rfl⟩, c3⟩
        · rw [k1]
          rw [k3] at c3
          rcases look_lead hq.le ho hn hD (hc t ht) a a' hQ hs hTo hl with
            ⟨-, L, -, -, ⟨b', j, hj, rfl⟩, -, e1, e2, e3, -⟩ | ⟨g, -⟩
          · rw [(a'' b' j hj).1.1] at e2
            rw [c1] at e3
            exact ⟨⟨c1, le_antisymm e3 e2⟩, by rw [e1]; exact c3⟩
          · exact absurd c3 g
      exact ⟨⟨d, fun hW => hno (t + 1) (by omega) hT (settle _ d d' hW) d⟩, d'⟩
  have sT := epochs_le hT
  refine (key T sT le_rfl).1.2 ⟨ρ, fun b l hl => ⟨?_, ((key T sT le_rfl).2 b l hl).1.1⟩, fun f hf => ?_⟩
  swap
  · rw [((key T sT le_rfl).1.1.foll f hf).1]; linarith
  have b0' := base_ne ho hn hl.1
  have ld : ∀ t ≥ s, Leads (placesAt r α c t) b l := fun t ht => same_lead hn (hc T sT) (hc t ht) hl
  have aim0 : ∀ t, s ≤ t → t ≤ T → |offs b (aimsAt r α c t l).1 - 2 / 5| = 0 := fun t a a' => by
    rw [((key t a a').2 b l (ld t a)).2, sub_self, abs_zero]
  have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => |offs b (placesAt r α c t l).1 - 2 / 5|)
    (Y := fun t => |offs b (aimsAt r α c t l).1 - 2 / 5|) N hT
    (fun t h1 h3 => by
      refine ⟨le_of_eq ((aim0 (t + 1) (by omega) (by omega)).trans (aim0 t h1 (by omega)).symm), ?_⟩
      rcases robot_event hδ hr hn h2 (fr t h1) l with ⟨β, b0, b1, k1, -⟩ | hk
      · refine le_max_of_le_left ?_
        show |offs b (placesAt r α c (t + 1) l).1 - 2 / 5| ≤ |offs b (placesAt r α c t l).1 - 2 / 5|
        rw [k1, part_fst, offs_mix (fun h => absurd h b0') b0 b1, ((key t h1 (by omega)).2 b l (ld t h1)).2]
        rw [show offs b (placesAt r α c t l).1 + β * (2 / 5 - offs b (placesAt r α c t l).1) - 2 / 5 =
          (1 - β) * (offs b (placesAt r α c t l).1 - 2 / 5) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
        linarith [mul_nonneg b0 (abs_nonneg (offs b (placesAt r α c t l).1 - 2 / 5))]
      · exact le_max_of_le_left (by simp only [hk.1]; exact le_rfl))
    (fun t h1 h3 => ⟨fun _ => le_max_of_le_left (aim0 (t + 1) (by omega) (by omega)).le,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |offs b (placesAt r α c s l).1 - 2 / 5| |offs b (aimsAt r α c s l).1 - 2 / 5| - N * (δ / α) ≤ 0 := by
    have a := offs_near b0' (ld s le_rfl).2
    rw [aim0 s le_rfl sT, sub_nonpos]; exact max_le (by linarith) (by linarith)
  rw [max_eq_left b1] at f
  linarith [abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))]

end runs

/-! ## `RowOver` for even `n` -/

section final

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Some leader has its place and its target outside its base. -/
def Outer (x y : Fin n → ℝ × ℝ) : Prop := ∃ b l, Leads x b l ∧ 0 < offs b (x l).1 ∧ 0 < offs b (y l).1

/-- The way of the leader `l` along the row meets the place `2/5`: place and target are not on one side of it. -/
def Meets (x y : Fin n → ℝ × ℝ) (b : ℝ) (l : Fin n) : Prop := (offs b (x l).1 - 2 / 5) * (offs b (y l).1 - 2 / 5) ≤ 0

/-- Both leaders rest on their bases. -/
def AtHome (x y : Fin n → ℝ × ℝ) : Prop := ∀ b l, Leads x b l → offs b (x l).1 = 0 ∧ offs b (y l).1 = 0

/-- The first state of the run on a level row with a leader outside its base. -/
theorem row_of (D : ℝ) {ρ b : ℝ} {l : Fin w.1.n} {s : ℕ}
    (hrow : ∀ j, (placesAt r α c s j).2 = ρ ∧ (aimsAt r α c s j).2 = ρ)
    (hl : Leads (placesAt r α c s) b l ∧ 0 < offs b (placesAt r α c s l).1 ∧ 0 < offs b (aimsAt r α c s l).1) :
    Row D ρ (placesAt r α c s) (aimsAt r α c s) b l :=
  ⟨fun f _ => hrow f, fun _ l _ => .inl (hrow l), hl⟩

/-- All heights stay near the row. -/
theorem Row.close {κ : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {D ρ b : ℝ} {l : Fin n} (hn : 5 ≤ n) (hc : Cells x e)
    (hD : D = ρ - 2 * (κ : ℝ) - 2) (h : Row D ρ x y b l) : Close κ x y ρ := fun i => by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have key : D ≤ (x i).2 ∧ (x i).2 ≤ ρ ∧ D ≤ (y i).2 ∧ (y i).2 ≤ ρ := by
    rcases inner_or hn hc i with hf | ⟨b, hl⟩
    · obtain ⟨a, a'⟩ := h.foll i hf
      rw [a, a']; exact ⟨by linarith, le_rfl, by linarith, le_rfl⟩
    · obtain ⟨a, a1, a2, a3⟩ := (h.lead b i hl).le (by linarith)
      exact ⟨a1, a, a2, a3.trans a⟩
  obtain ⟨a, a1, a2, a3⟩ := key
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The number of least moves on the way of a leader. -/
theorem budget_even (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    2 * ((palette w.1.col).card : ℝ) + 2 ≤ ((30 * epochs δ w.1 : ℕ) : ℝ) * (δ / α) := by
  have h := (budget hδ hα hn hsp).2
  have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) (30 * epochs δ w.1))
  linarith

/-- **`RowOver` for even `n`, if a leader has place and target outside its base and the old way of a leader misses `2/5`**,
with `C = 120`.  The two leaders may be the same or not; the other one may have any old target. -/
theorem rowOver_even_out (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) {s T : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hR : RowPhase (r.posAt s) (aimAt r s)) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hO : Outer (placesAt r α c s) (aimsAt r α c s))
    (hM : ∃ b l, Leads (placesAt r α c s) b l ∧ ¬ Meets (placesAt r α c s) (aimsAt r α c s) b l)
    (hT : r.EpochsBetween (120 * epochs δ w.1) s T) : OverNear r α c s T := by
  obtain ⟨ρ, hρ, hrow⟩ := row_units (α := α) (c := c) hR
  obtain ⟨b₁, l₁, hl₁⟩ := hO
  obtain ⟨b₂, l₂, hl₂, hne⟩ := hM
  obtain ⟨u, su, uT, h, h'⟩ := out_ends (N := 30 * epochs δ w.1) hδ hr ho hn h2 hFr rfl (row_of _ hrow hl₁)
    (⟨hl₂, .inr (not_le.1 hne)⟩ : Miss _ _ _ b₂ l₂) (budget_even hδ hFr.1 hn hsp) (epochs_fewer hT (by omega))
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  exact near_plane hFr.1 hρ ⟨u, su, uT, .inr (.inl h), h'.close hn (hc u su) rfl⟩

/-- **`RowOver` for even `n`, if both old targets are at `2/5`** and some leader has its place and its target outside its base
(`hO`), with `C = 120`. -/
theorem rowOver_even_wait (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hr : EAdmitted (axesAt δ) w.1 r) {s T : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hR : RowPhase (r.posAt s) (aimAt r s)) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hO : Outer (placesAt r α c s) (aimsAt r α c s))
    (hy : ∀ b l, Leads (placesAt r α c s) b l → offs b (aimsAt r α c s l).1 = 2 / 5)
    (hT : r.EpochsBetween (120 * epochs δ w.1) s T) : OverNear r α c s T := by
  obtain ⟨ρ, hρ, hrow⟩ := row_units (α := α) (c := c) hR
  obtain ⟨b₁, l₁, hl₁⟩ := hO
  have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
  obtain ⟨u, su, uT, h, h'⟩ := wait_ends (N := 30 * epochs δ w.1) hδ hr ho hn h2 hFr rfl (row_of _ hrow hl₁)
    (fun b l hl => ⟨hrow l, hy b l hl⟩) (by linarith [budget_even hδ hFr.1 hn hsp]) (epochs_fewer hT (by omega))
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  exact near_plane hFr.1 hρ ⟨u, su, uT, .inr (.inl h), h'.close hn (hc u su) rfl⟩

/-- **`RowOver` if all leaders rest on their bases**: the state is clean at once. -/
theorem rowOver_even_home (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T : ℕ}
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hR : RowPhase (r.posAt s) (aimAt r s))
    (hh : AtHome (placesAt r α c s) (aimsAt r α c s)) (hT : s ≤ T) : OverNear r α c s T := by
  obtain ⟨ρ, hρ, hrow⟩ := row_units (α := α) (c := c) hR
  refine near_plane hFr.1 hρ ⟨s, le_rfl, hT, .inl ?_, fun i => ?_⟩
  · refine SevenOver.coming_clean (H := ρ) hn h2 hFr ⟨fun f _ => hrow f, fun b l hl => ?_⟩ fun b l hl =>
      offs_zero (hh b l hl).1
    obtain ⟨a, a'⟩ := hh b l hl
    obtain ⟨d, d'⟩ := hrow l
    rw [a, a', d, d']
    exact ⟨⟨le_rfl, le_rfl, by norm_num⟩, ⟨by ring, by ring⟩, fun h => absurd h (base_ne ho hn hl.1)⟩
  · have k0 : (0 : ℝ) ≤ ((palette w.1.col).card : ℝ) := Nat.cast_nonneg _
    rw [(hrow i).1, (hrow i).2, sub_self, abs_zero]
    constructor <;> linarith

/-- **`RowOver` for even `n` if both leaders rest at the start**, and one of them is outside its base or both are on their
bases, with `C = 120`.  What is left for resting leaders: none is outside its base and one is inside; this is a part of
`InsideEnds`. -/
theorem rowOver_even_idle : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
    Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
    (∀ b l, Leads (placesAt r α c s) b l → aimsAt r α c s l = placesAt r α c s l) →
    ((∃ b l, Leads (placesAt r α c s) b l ∧ 0 < offs b (placesAt r α c s l).1) ∨
      ∀ b l, Leads (placesAt r α c s) b l → (placesAt r α c s l).1 = b) →
    2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → OverNear r α c s T := by
  refine ⟨120, fun δ hδ w hn ho h2 r hr α c s hFr hR hi hp hsp T hT => ?_⟩
  rcases hp with ⟨b, l, hl, hp⟩ | hp
  · have hO : Outer (placesAt r α c s) (aimsAt r α c s) := ⟨b, l, hl, hp, by rw [hi b l hl]; exact hp⟩
    by_cases hM : ∃ b l, Leads (placesAt r α c s) b l ∧ ¬ Meets (placesAt r α c s) (aimsAt r α c s) b l
    · exact rowOver_even_out hδ hn ho h2 hr hFr hR hsp hO hM hT
    · push Not at hM
      refine rowOver_even_wait hδ hn ho h2 hr hFr hR hsp hO (fun b l hl => ?_) hT
      have h := hM b l hl
      unfold Meets at h
      rw [hi b l hl] at h ⊢
      linarith [mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg _))]
  · refine rowOver_even_home hn ho h2 hFr hR (fun b l hl => ?_) (epochs_le hT)
    rw [hi b l hl, hp b l hl]
    exact ⟨offs_self b, offs_self b⟩

/-- **Left for even `n`, first part**, REFUTED (`SevenRowInside.not_insideEnds`): no leader has both its place and its target
outside its base, and not
all rest at home.  Then the start is over in time, near the row. -/
def InsideEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
  Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
  ¬ Outer (placesAt r α c s) (aimsAt r α c s) → ¬ AtHome (placesAt r α c s) (aimsAt r α c s) →
  2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → OverNear r α c s T

/-- **Left for even `n`, second part**, REFUTED (`SevenRowCross.not_crossEnds`): a leader has place and target outside its base, the old way of every
leader meets `2/5`, and some old target is not at `2/5`.  Then the start is over in time, near the row. -/
def CrossEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
  Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
  Outer (placesAt r α c s) (aimsAt r α c s) →
  (∀ b l, Leads (placesAt r α c s) b l → Meets (placesAt r α c s) (aimsAt r α c s) b l) →
  (∃ b l, Leads (placesAt r α c s) b l ∧ offs b (aimsAt r α c s l).1 ≠ 2 / 5) →
  2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → OverNear r α c s T

/-- **`RowOver` for all even `n` from `InsideEnds` and `CrossEnds`.** -/
theorem rowOver_even_of (hI : InsideEnds) (hX : CrossEnds) : RowOverFor fun n => ¬ Odd n := by
  obtain ⟨C, hI⟩ := hI
  obtain ⟨C', hX⟩ := hX
  refine ⟨120 + C + C', fun δ hδ w hn ho h2 r hr α c s hFr hR hsp T hT => ?_⟩
  have fewer : ∀ k, k ≤ 120 + C + C' → r.EpochsBetween (k * epochs δ w.1) s T := fun k hk =>
    epochs_fewer hT (Nat.mul_le_mul_right _ hk)
  by_cases hO : Outer (placesAt r α c s) (aimsAt r α c s)
  · by_cases hM : ∃ b l, Leads (placesAt r α c s) b l ∧ ¬ Meets (placesAt r α c s) (aimsAt r α c s) b l
    · exact rowOver_even_out hδ hn ho h2 hr hFr hR hsp hO hM (fewer 120 (by omega))
    by_cases hy : ∀ b l, Leads (placesAt r α c s) b l → offs b (aimsAt r α c s l).1 = 2 / 5
    · exact rowOver_even_wait hδ hn ho h2 hr hFr hR hsp hO hy (fewer 120 (by omega))
    · push Not at hM hy
      exact hX δ hδ w hn ho h2 r hr α c s hFr hR hO hM hy hsp T (fewer C' (by omega))
  · by_cases hh : AtHome (placesAt r α c s) (aimsAt r α c s)
    · exact rowOver_even_home hn ho h2 hFr hR hh (epochs_le hT)
    · exact hI δ hδ w hn ho h2 r hr α c s hFr hR hO hh hsp T (fewer C (by omega))

end final

end SevenRowEven

end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
