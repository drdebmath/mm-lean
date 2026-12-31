module

public import MobilityMatters.Survey.Separation.Async.SevenNoClimb

@[expose] public section

/-!
# Seventh revision for `separation/async`: `ManyLooks` and `NoClimb` hold for odd `n`

Hub task 7179.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**For odd `n` the statement `SevenNoClimb.ManyLooks` is proved, with no hypothesis on the run; so is `TrueBreaks`.  For
even `n` both are proved in `Async/SevenEvenClimb.lean`, task 7189.**

| source | Lean | status |
|---|---|---|
| ours, on p. 187 (task 7175): `SevenNoClimb.ManyLooks` with `Odd n` added | `SevenManyLooks.manyLooks_odd` | PROVED, no hypothesis on the run |
| ours (task 7169): `NoClimb` for odd `n`; the premises on clean states and on the height of the target are not needed | `SevenManyLooks.noClimb_odd` | PROVED, no hypothesis on the run |
| ours (task 7161): the first complete break is not transient, for odd `n` | `SevenManyLooks.trueBreaks_odd`, by `fine_odd` | PROVED, no hypothesis on the run |
| open part: `ManyLooks` for even `n` | `SevenManyLooks.ManyLooksEven` | PROVED: `manyLooksEven` (`Async/SevenEvenClimb.lean`, task 7189) |
| `ManyLooks` and `NoClimb` are equivalent to that part | `SevenManyLooks.manyLooks_iff`, `noClimb_iff_even` | PROVED |
| `TrueBreaks` for all `n` | `SevenManyLooks.trueBreaks_of_even` | PROVED (CONDITIONAL: `ManyLooksEven`) |
| p. 188, one *Look* of a follower, odd `n` | `SevenManyLooks.odd_look` | PROVED |
| ours: a low follower stays low while the leader is on its column | `SevenManyLooks.lowly_step`, `Pair.look_g`, `Pair.look_j` | PROVED |
| ours: what an old target upwards says about the other followers | `SevenManyLooks.Rising`, `rising_step` | DEFINED, PROVED |
| `PhiDrops`, `FewReturns` (both false), `StartLength`, `StartEnds`, `FirstTargets`, `RowOver`, `OverClean` | | not used here |

Heights are in grid units, `h` is the height of the leader, `κ` the number of colours, `ρ` the rank of a colour.

## Why, for odd `n`

*One Look* (`odd_look`).  There is one leader, and a follower that is off its row is below it.  If a *Look* moves the
follower `i` and is no signal, it reads a `Ξ` and takes a rank `c` for its own; its target is at most the row
`T = Ξ - (c + 1/2)`, and `T` is at most `1/4` above `i`.  Every follower outside the mirror pair of `i` is **exactly** on
the row of its true rank.

*The leader is on its column* (`lowly_step`), so there are no signals.  Take a low follower `g` and **one** follower `j`
outside its mirror pair, with `A` = height of `j` `+ ρ j - κ`.  Then `T = A + κ - c`.  As long as `j` only follows an old
target down, `A` does not rise, so a higher row for `g` means a smaller assumed rank `c`.  Once `j` has read its row from
`g`, both stay together and nobody rises above the higher one.  So `g` can leave the zone below `h - 1/4` only with
`c ≤ κ - 2`, or with `c = κ - 1` if it does not have the last colour; and then `T ≤ h`.  Every colour has two robots and
only one robot leads, so another follower has a rank above `c`.  It is at least one row lower than `T`, so it is below
`h - 3/4` with its target, and the argument goes on with that follower.

*Old targets* (`rising_step`).  If `g` has an old target above it when the leader looks, it read that target from the other
followers.  From then on they are not more than `1/2` above it in the number `A`.  If `g` has the last colour, one of them
is not more than `1/4` above it, or all lie together with it; a signal to one of them shows that another one is not above
`g`, and this needs two followers outside the mirror pair.

So the chain of the brief, followers with old targets down that stop on a slightly higher class of rows, does happen, but
each such step costs one rank, and the colours run out.

## What is left: even `n` (a flat list; by hand, not proved)

1. A follower below its row takes the colour of the leader of its own half (the rule stays if a caller does not have the
   leader's colour), so its assumed rank is **fixed**: old targets down cannot lift its rows at all.
2. Instead, at each of its *Looks* all other followers **but one** are exactly on their rows, the one off by at most `1/4`,
   and between two rising *Looks* the ones that are right both times must rise by the same amount.
3. They can rise by targets `1/4` above a row (a call to the leader of the other half; by hand, at most one follower at
   a time) and by old targets up.  Missing: a bound on how many followers have an old target up at the same time.
4. The second leader can leave its column and give signals while the first one waits to go out.

## Search: evidence, not a proof

None was needed for odd `n`.  For even `n`: a beam search (own C++ program, the literal rule, **doubles with tolerance
`10⁻⁷`, not exact arithmetic**, about 10 CPU-minutes, sampled) from **planted** states that a run need not reach: the
leader on its column with its target out to `1/2`, the followers near one class of rows with old targets up to `1/4` up, or
down.  `n = 6` with two and three colours: 6610 starts, `1.0·10⁹` states, no violation; the lowest follower stayed at least
`0.65` below the leader.  Control, not strong: for `n = 5` and `7`, where the statement is proved, the least distances were
`0.55` and `0.80`.  Random plants seldom line up, so this says little.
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

namespace SevenManyLooks

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenTrueBreaks (Low Since NoClimb)
open SevenNoClimb (Stay stay_run ManyLooks)

/-! ## Heights only: the followers as numbers

`F` are the followers, `R i j` says that `j` is a follower's column outside the mirror pair of `i`, `ρ` are the true ranks
of the colours, `κ` is their number.  `x` are the heights of the places, `y` those of the targets. -/

section heights

/-- Place and target of `g` (`a`, `s`) and of `j` (`A`, `B`) lie together. -/
def Tied (a s A B : ℝ) : Prop :=
  (a - 1 / 4 ≤ s ∧ s ≤ a + 1 / 4) ∧ (A - 1 / 4 ≤ B ∧ B ≤ A + 1 / 4) ∧ (a - 1 / 2 ≤ A ∧ A ≤ a + 1 / 2) ∧
    (a - 1 / 2 ≤ B ∧ B ≤ a + 1 / 2) ∧ (s - 1 / 2 ≤ A ∧ A ≤ s + 1 / 2) ∧ s - 1 / 2 ≤ B ∧ B ≤ s + 1 / 2

/-- `p` is between `a` and `s`. -/
def Mid (a s p : ℝ) : Prop := (∀ C, a ≤ C → s ≤ C → p ≤ C) ∧ ∀ C, C ≤ a → C ≤ s → C ≤ p

theorem mid_mix {a s β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) : Mid a s (a + β * (s - a)) := by
  constructor <;> intro C h1 h2 <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]

theorem Mid.shift {a s p : ℝ} (h : Mid a s p) (k : ℝ) : Mid (a + k) (s + k) (p + k) :=
  ⟨fun C h1 h2 => by linarith [h.1 (C - k) (by linarith) (by linarith)],
    fun C h1 h2 => by linarith [h.2 (C - k) (by linarith) (by linarith)]⟩

theorem Tied.symm {a s A B : ℝ} (h : Tied a s A B) : Tied A B a s := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩, h11, h12⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem Tied.move {a s A B p : ℝ} (h : Tied a s A B) (m : Mid a s p) : Tied p s A B := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩, h11, h12⟩ := h
  have u1 := m.1 (s + 1 / 4) (by linarith) (by linarith)
  have u2 := m.2 (s - 1 / 4) (by linarith) (by linarith)
  have u3 := m.1 (A + 1 / 2) (by linarith) (by linarith)
  have u4 := m.2 (A - 1 / 2) (by linarith) (by linarith)
  have u5 := m.1 (B + 1 / 2) (by linarith) (by linarith)
  have u6 := m.2 (B - 1 / 2) (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- After a *Look* with the row `T`, read from the place `A` or a whole number of rows from it. -/
theorem tied_of {a s A B : ℝ} (h1 : A - 1 / 4 ≤ a) (h2 : a ≤ A) (h3 : A - 1 / 4 ≤ s) (h4 : s ≤ A)
    (h5 : A - 1 / 4 ≤ B) (h6 : B ≤ A + 1 / 4) : Tied a s A B := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The five states of a low follower `g` (`a`, `s`) and one follower `j` (`A`, `B`) under a leader at the height `h`.
`p`: the colour of `g` is not the last one. -/
def Pair (p : Prop) (h a s A B : ℝ) : Prop :=
  (a ≤ h - 3 / 4 ∧ s ≤ h - 3 / 4) ∨
  (((a - 1 / 4 ≤ s ∧ s ≤ a + 1 / 4) ∧ B ≤ A) ∧
    ((a ≤ h - 1 / 2 ∧ s ≤ h - 1 / 2 ∧ A ≤ h - 1 / 2) ∨ (a ≤ h - 1 / 4 ∧ s ≤ h - 1 / 4 ∧ A ≤ h - 5 / 4) ∨
      (p ∧ a ≤ h - 1 / 4 ∧ s ≤ h - 1 / 4 ∧ A ≤ h - 1 / 4))) ∨
  ∃ k : ℤ, Tied a s (A + k) (B + k) ∧ (a ≤ h - 1 / 4 ∧ s ≤ h - 1 / 4) ∧ A + k ≤ h - 1 / 4 ∧ B + k ≤ h - 1 / 4

variable {p : Prop} {h a s A B q : ℝ}

theorem Pair.low (H : Pair p h a s A B) : a ≤ h - 1 / 4 ∧ s ≤ h - 1 / 4 := by
  rcases H with ⟨h1, h2⟩ | ⟨-, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h1, h2, -⟩⟩ | ⟨k, -, h1, -⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact h1

theorem Pair.move_g (H : Pair p h a s A B) (m : Mid a s q) : Pair p h q s A B := by
  rcases H with ⟨h1, h2⟩ | ⟨⟨⟨h3, h4⟩, h5⟩, H⟩ | ⟨k, T, ⟨h1, h2⟩, h3⟩
  · exact .inl ⟨m.1 _ h1 h2, h2⟩
  · refine .inr (.inl ⟨⟨⟨?_, ?_⟩, h5⟩, ?_⟩)
    · linarith [m.1 (s + 1 / 4) (by linarith) (by linarith)]
    · linarith [m.2 (s - 1 / 4) (by linarith) (by linarith)]
    · rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · exact .inl ⟨m.1 _ h1 h2, h2, h3⟩
      · exact .inr (.inl ⟨m.1 _ h1 h2, h2, h3⟩)
      · exact .inr (.inr ⟨h0, m.1 _ h1 h2, h2, h3⟩)
  · exact .inr (.inr ⟨k, T.move m, ⟨m.1 _ h1 h2, h2⟩, h3⟩)

theorem Pair.move_j (H : Pair p h a s A B) (m : Mid A B q) : Pair p h a s q B := by
  rcases H with H | ⟨⟨h1, h2⟩, H⟩ | ⟨k, T, h1, h2, h3⟩
  · exact .inl H
  · have e := m.1 A le_rfl h2
    refine .inr (.inl ⟨⟨h1, m.2 B h2 le_rfl⟩, ?_⟩)
    rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact .inl ⟨h1, h2, by linarith⟩
    · exact .inr (.inl ⟨h1, h2, by linarith⟩)
    · exact .inr (.inr ⟨h0, h1, h2, by linarith⟩)
  · exact .inr (.inr ⟨k, (T.symm.move (m.shift k)).symm, h1, (m.shift k).1 _ h2 h3, h3⟩)

/-- A whole number between `-1` and `1` is `0`. -/
theorem int_zero {k : ℤ} (h1 : (-1 : ℝ) < k) (h2 : (k : ℝ) < 1) : k = 0 := by
  have a1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have a2 : k < 1 := by exact_mod_cast h2
  omega

/-- **A *Look* of `g`**, with the assumed rank `c`: the row `T = A + κ - c` is read from `j`.  The pair stays in its states,
or `g` leaves them, not above `h`, and then `c` is small. -/
theorem Pair.look_g {c κ : ℕ} {T z : ℝ} (H : Pair p h a a A B) (hB : B ≤ A + 1 / 4) (hc : c ≤ κ)
    (hT : T = A + κ - c) (h1 : a ≤ T) (h2 : T ≤ a + 1 / 4) (h3 : z ≤ T) (h4 : T ≤ z + 1 / 4) :
    Pair p h a z A B ∨ (T ≤ h ∧ (c + 2 ≤ κ ∨ (p ∧ c + 1 ≤ κ))) := by
  have sh : a - 1 / 4 ≤ z ∧ z ≤ a + 1 / 4 := ⟨by linarith, by linarith⟩
  have hk : c = κ ∨ c + 1 = κ ∨ c + 2 ≤ κ := by omega
  have c0 : c = κ → T = A := fun e => by rw [hT, e]; ring
  have c1 : c + 1 ≤ κ → A ≤ T - 1 := fun e => by
    have : (c : ℝ) + 1 ≤ κ := by exact_mod_cast e
    linarith
  rcases H with ⟨a1, -⟩ | ⟨⟨-, hBA⟩, H⟩ | ⟨k, t, ⟨a1, -⟩, a2, a3⟩
  · left
    rcases le_or_gt B A with hBA | hBA
    · refine .inr (.inl ⟨⟨sh, hBA⟩, ?_⟩)
      rcases Nat.lt_or_ge c κ with e | e
      · have := c1 e
        exact .inr (.inl ⟨by linarith, by linarith, by linarith⟩)
      · have := c0 (by omega)
        exact .inl ⟨by linarith, by linarith, by linarith⟩
    · have e : A + ((((κ : ℤ) - c : ℤ)) : ℝ) = T := by push_cast; linarith
      have e' : B + ((((κ : ℤ) - c : ℤ)) : ℝ) = T + (B - A) := by push_cast; linarith
      refine .inr (.inr ⟨(κ : ℤ) - c, ?_, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      rw [e, e']
      exact tied_of (by linarith) h1 (by linarith) h3 (by linarith) (by linarith)
  · rcases H with ⟨a1, -, a3⟩ | ⟨a1, -, a3⟩ | ⟨h0, a1, -, a3⟩
    · left
      rcases Nat.lt_or_ge c κ with e | e
      · have := c1 e
        exact .inr (.inl ⟨⟨sh, hBA⟩, .inr (.inl ⟨by linarith, by linarith, by linarith⟩)⟩)
      · have := c0 (by omega)
        exact .inr (.inl ⟨⟨sh, hBA⟩, .inl ⟨by linarith, by linarith, by linarith⟩⟩)
    · rcases hk with e | e | e
      · have := c0 e
        exact .inl (.inr (.inl ⟨⟨sh, hBA⟩, .inr (.inl ⟨a1, by linarith, a3⟩)⟩))
      · have : (c : ℝ) + 1 = κ := by exact_mod_cast e
        exact .inl (.inr (.inl ⟨⟨sh, hBA⟩, .inr (.inl ⟨a1, by linarith, a3⟩)⟩))
      · exact .inr ⟨by linarith, .inl e⟩
    · rcases Nat.lt_or_ge c κ with e | e
      · exact .inr ⟨by linarith, .inr ⟨h0, e⟩⟩
      · have := c0 (by omega)
        exact .inl (.inr (.inl ⟨⟨sh, hBA⟩, .inr (.inr ⟨h0, a1, by linarith, a3⟩)⟩))
  · left
    obtain ⟨-, ⟨t1, t2⟩, ⟨t3, t4⟩, -⟩ := t
    have e : (κ : ℤ) - c - k = 0 := int_zero (by push_cast; linarith) (by push_cast; linarith)
    have e' : (κ : ℝ) - c - k = 0 := by exact_mod_cast e
    have eT : A + k = T := by linarith
    refine .inr (.inr ⟨k, ?_, ⟨a1, by linarith⟩, a2, a3⟩)
    rw [eT] at t1 t2 ⊢
    exact tied_of (by linarith) h1 (by linarith) h3 t1 t2

/-- **A *Look* of `j`**: its row, in the numbers of `A`, is a whole number `m` of rows from the place `a` of `g`. -/
theorem Pair.look_j {m : ℤ} {z : ℝ} (H : Pair p h a s A A) (h1 : A ≤ a + m) (h2 : a + m ≤ A + 1 / 4)
    (h3 : z ≤ a + m) (h4 : a + m ≤ z + 1 / 4) : Pair p h a s A z := by
  have go : (a - 1 / 4 ≤ s ∧ s ≤ a + 1 / 4) → a ≤ h - 1 / 4 → s ≤ h - 1 / 4 → Pair p h a s A z := fun ⟨s1, s2⟩ a1 a2 =>
    .inr (.inr ⟨-m, (tied_of (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1 s2).symm, ⟨a1, a2⟩, by push_cast; linarith, by push_cast; linarith⟩)
  rcases H with H | ⟨⟨sh, -⟩, H⟩ | ⟨k, t, ⟨a1, a2⟩, -⟩
  · exact .inl H
  · rcases H with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ | ⟨-, a1, a2, -⟩
    · exact go sh (by linarith) (by linarith)
    · exact go sh a1 a2
    · exact go sh a1 a2
  · exact go t.1 a1 a2

/-! ### Before the *Look* of the leader -/

/-- `j` is not more than `u` above `g`, and it has an old target below it or lies together with `g`. -/
def Under (u a s A B : ℝ) : Prop :=
  A ≤ a + u ∧ B ≤ a + u ∧ (B ≤ A ∨ ∃ k : ℤ, 0 ≤ k ∧ Tied a s (A + k) (B + k))

variable {u : ℝ}

theorem Under.move_g (H : Under u a s A B) (m : Mid a s q) (hs : a ≤ s) : Under u q s A B := by
  have := m.2 a le_rfl hs
  exact ⟨by linarith [H.1], by linarith [H.2.1], H.2.2.imp id fun ⟨k, k0, t⟩ => ⟨k, k0, t.move m⟩⟩

theorem Under.move_j (H : Under u a s A B) (m : Mid A B q) : Under u a s q B := by
  refine ⟨m.1 _ H.1 H.2.1, H.2.1, ?_⟩
  rcases H.2.2 with h | ⟨k, k0, t⟩
  · exact .inl (m.2 B h le_rfl)
  · exact .inr ⟨k, k0, (t.symm.move (m.shift k)).symm⟩

theorem Under.signal {z : ℝ} (H : Under u a s A A) (hz : z ≤ A) : Under u a s A z :=
  ⟨H.1, by linarith [H.1], .inl hz⟩

/-- `j` reads its row from the place of `g`. -/
theorem tied_look {m : ℤ} {z : ℝ} (hA : A ≤ a + 1 / 2) (s1 : a - 1 / 4 ≤ s) (s2 : s ≤ a + 1 / 4) (h1 : A ≤ a + m)
    (h2 : a + m ≤ A + 1 / 4) (h3 : z ≤ a + m) (h4 : a + m ≤ z + 1 / 4) :
    A ≤ a ∧ z ≤ a ∧ ∃ k : ℤ, 0 ≤ k ∧ Tied a s (A + k) (z + k) := by
  have m1 : m < 1 := by
    have : (m : ℝ) < 1 := by linarith
    exact_mod_cast this
  have m0 : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
  exact ⟨by linarith, by linarith, -m, by omega, (tied_of (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s1 s2).symm⟩

theorem Tied.under {k : ℤ} (k0 : 0 ≤ k) (t : Tied a s (A + k) (B + k)) : Under (1 / 2) a s A B := by
  have k1 : (0 : ℝ) ≤ k := by exact_mod_cast k0
  obtain ⟨-, -, ⟨-, t1⟩, ⟨-, t2⟩, -⟩ := id t
  exact ⟨by linarith, by linarith, .inr ⟨k, k0, t⟩⟩

/-- A signal to another robot finds `g` and `j` at `Ξ` or on their rows; so `j`, together with `g`, is not above it. -/
theorem Tied.good {k : ℤ} {κ ρ : ℕ} {Ξ v : ℝ} (k0 : 0 ≤ k) (hρ : 1 ≤ ρ) (hκ : ρ ≤ κ) (t : Tied a s (v + ρ - κ + k) (B + k))
    (hg : a = Ξ ∨ a = Ξ - (κ + 1 / 2)) (hj : v = Ξ ∨ v = Ξ - (ρ + 1 / 2)) : Under (1 / 4) a s (v + ρ - κ) B := by
  have k1 : (0 : ℝ) ≤ k := by exact_mod_cast k0
  have r1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have r2 : (ρ : ℝ) ≤ κ := by exact_mod_cast hκ
  obtain ⟨-, ⟨-, t3⟩, ⟨-, t1⟩, -⟩ := id t
  have : v + ρ - κ ≤ a := by
    rcases hg with e | e <;> rcases hj with e' | e' <;> linarith
  exact ⟨by linarith, by linarith, .inr ⟨k, k0, t⟩⟩

end heights

/-! ## The events, in heights -/

section events

variable {ι : Type*} (F : ι → Prop) (R : ι → ι → Prop) (ρ : ι → ℕ) (κ : ℕ)

/-- **A reading** of the follower `i`, with the assumed rank `c` and the row `T` of that rank under `Ξ`: `i` was at most
`1/4` below `T`, and so is its target `z`; no other follower is above its row, and those outside the mirror pair of `i` are
exactly on their rows. -/
def Reads (x : ι → ℝ) (i : ι) (z : ℝ) : Prop := ∃ Ξ T : ℝ, ∃ c : ℕ, c ≤ κ ∧ T = Ξ - (c + 1 / 2) ∧
  (x i ≤ T ∧ T ≤ x i + 1 / 4) ∧ (z ≤ T ∧ T ≤ z + 1 / 4) ∧ (∀ j, F j → j ≠ i → x j ≤ Ξ - (ρ j + 1 / 2)) ∧
    ∀ j, F j → R i j → x j = Ξ - (ρ j + 1 / 2)

/-- **A signal** to the follower `i`: its target `z` is not above it, and all other followers are at `Ξ` or on their
rows. -/
def Heeds (x : ι → ℝ) (i : ι) (z : ℝ) : Prop :=
  z ≤ x i ∧ ∃ Ξ : ℝ, ∀ j, F j → j ≠ i → x j = Ξ ∨ x j = Ξ - (ρ j + 1 / 2)

/-- **One event**, for the heights of the followers.  `q`: all leaders are on their base columns, so nobody gets a
signal. -/
def Ev (q : Prop) (x y x' y' : ι → ℝ) : Prop :=
  (∀ j, F j → x' j = x j ∧ y' j = y j) ∨
  (∃ i, Mid (x i) (y i) (x' i) ∧ (∀ j, F j → j ≠ i → x' j = x j) ∧ ∀ j, F j → y' j = y j) ∨
  ∃ i, F i ∧ y i = x i ∧ (∀ j, F j → x' j = x j) ∧ (∀ j, F j → j ≠ i → y' j = y j) ∧
    (Reads F R ρ κ x i (y' i) ∨ (¬ q ∧ Heeds F ρ x i (y' i)))

/-- What the proof needs of the team: mirror pairs, and enough robots of the last two colours. -/
structure Crew : Prop where
  symm : ∀ i j, R i j → R j i
  irr : ∀ i j, R i j → i ≠ j
  some : ∀ g, F g → ∃ j, F j ∧ R g j
  more : ∀ g j, F g → F j → R g j → ∃ j', j' ≠ j ∧ F j' ∧ R g j'
  pos : ∀ j, 1 ≤ ρ j
  le : ∀ j, ρ j ≤ κ
  last : ∀ g, (∃ j, j ≠ g ∧ F j ∧ ρ j = κ) ∨ (ρ g = κ ∧ ∃ j, j ≠ g ∧ F j ∧ ρ j + 1 = κ)

variable {F R ρ κ} {q : Prop} {x y x' y' : ι → ℝ} {h : ℝ}

theorem Reads.short {i : ι} {z : ℝ} (H : Reads F R ρ κ x i z) : z ≤ x i + 1 / 4 := by
  obtain ⟨-, T, -, -, -, ⟨-, h1⟩, ⟨h2, -⟩, -⟩ := H
  linarith

/-- No target is more than `1/4` above the place. -/
theorem short_step (H : Ev F R ρ κ q x y x' y') (hs : ∀ j, F j → y j ≤ x j + 1 / 4) :
    ∀ j, F j → y' j ≤ x' j + 1 / 4 := by
  intro j hj
  rcases H with H | ⟨i, m, hx, hy⟩ | ⟨i, -, hi, hx, hy, H⟩
  · rw [(H j hj).1, (H j hj).2]; exact hs j hj
  · rw [hy j hj]
    by_cases hji : j = i
    · subst hji
      linarith [m.2 (y j - 1 / 4) (by linarith [hs j hj]) (by linarith)]
    · rw [hx j hj hji]; exact hs j hj
  · rw [hx j hj]
    by_cases hji : j = i
    · subst hji
      rcases H with H | ⟨-, H, -⟩
      · exact H.short
      · linarith
    · rw [hy j hj hji]; exact hs j hj

/-- The height of `j` as a number of `g`: how high the lowest row is when `j` is on its own. -/
def num (ρ : ι → ℕ) (κ : ℕ) (x : ι → ℝ) (j : ι) : ℝ := x j + ρ j - κ

theorem num_eq {u v : ι → ℝ} {j : ι} (e : u j = v j) : num ρ κ u j = num ρ κ v j := by unfold num; rw [e]

theorem num_mid {j : ι} (m : Mid (x j) (y j) (x' j)) : Mid (num ρ κ x j) (num ρ κ y j) (num ρ κ x' j) := by
  have := m.shift ((ρ j : ℝ) - κ)
  unfold num
  simpa only [add_sub_assoc] using this

/-- Some follower is low, and it is in one of the five states with a follower outside its mirror pair. -/
def Lowly (F : ι → Prop) (R : ι → ι → Prop) (ρ : ι → ℕ) (κ : ℕ) (h : ℝ) (x y : ι → ℝ) : Prop :=
  ∃ g, F g ∧ ∃ j, F j ∧ R g j ∧ Pair (ρ g < κ) h (x g) (y g) (num ρ κ x j) (num ρ κ y j)

/-- The row that `j` reads from `g`, in the numbers of `g`. -/
theorem Reads.at_g (C : Crew F R ρ κ) {g j : ι} {z : ℝ} (hg : F g) (hR : R g j) (H : Reads F R ρ κ x j z) :
    ∃ m : ℤ, (num ρ κ x j ≤ x g + m ∧ x g + m ≤ num ρ κ x j + 1 / 4) ∧
      z + ρ j - κ ≤ x g + m ∧ x g + m ≤ z + ρ j - κ + 1 / 4 := by
  obtain ⟨Ξ, T, c, -, hT, ⟨h1, h2⟩, ⟨h3, h4⟩, -, h5⟩ := H
  have := h5 g hg (C.symm _ _ hR)
  refine ⟨(ρ g : ℤ) + ρ j - c - κ, ?_⟩
  unfold num
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **While the leaders are on their columns, some follower stays low.** -/
theorem lowly_step (C : Crew F R ρ κ) (H : Ev F R ρ κ True x y x' y') (hs : ∀ j, F j → y j ≤ x j + 1 / 4)
    (L : Lowly F R ρ κ h x y) : Lowly F R ρ κ h x' y' := by
  obtain ⟨g, hg, j, hj, hR, P⟩ := L
  have hgj := C.irr _ _ hR
  rcases H with H | ⟨i, m, hx, hy⟩ | ⟨i, hi, hid, hx, hy, H | ⟨H, -⟩⟩
  · refine ⟨g, hg, j, hj, hR, ?_⟩
    rw [(H g hg).1, (H g hg).2, num_eq (H j hj).1, num_eq (H j hj).2]
    exact P
  · refine ⟨g, hg, j, hj, hR, ?_⟩
    rw [hy g hg, num_eq (hy j hj)]
    by_cases hig : i = g
    · subst hig
      rw [num_eq (hx j hj hgj.symm)]
      exact P.move_g m
    · rw [hx g hg (Ne.symm hig)]
      by_cases hij : i = j
      · subst hij
        exact P.move_j (num_mid m)
      · rw [num_eq (hx j hj (Ne.symm hij))]; exact P
  · by_cases hig : i = g
    · subst hig
      have B1 : num ρ κ y j ≤ num ρ κ x j + 1 / 4 := by unfold num; linarith [hs j hj]
      obtain ⟨Ξ, T, c, hc, hT, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := H
      rw [hid] at P
      rcases P.look_g B1 hc (T := T) (by rw [hT]; unfold num; linarith [h6 j hj hR]) h1 h2 h3 h4 with P' | ⟨hTh, hck⟩
      · refine ⟨i, hi, j, hj, hR, ?_⟩
        rw [hx i hi, num_eq (hx j hj), num_eq (hy j hj hgj.symm)]
        exact P'
      · -- a follower with a higher rank is a row lower
        obtain ⟨g', hg', hF', hr⟩ : ∃ g', g' ≠ i ∧ F g' ∧ c + 1 ≤ ρ g' := by
          rcases C.last i with ⟨g', a1, a2, a3⟩ | ⟨a0, g', a1, a2, a3⟩
          · exact ⟨g', a1, a2, by omega⟩
          · exact ⟨g', a1, a2, by omega⟩
        obtain ⟨j', hj', hR'⟩ := C.some g' hF'
        have r1 : (c : ℝ) + 1 ≤ ρ g' := by exact_mod_cast hr
        have e1 := h5 g' hF' hg'
        have e2 := hs g' hF'
        refine ⟨g', hF', j', hj', hR', .inl ⟨?_, ?_⟩⟩
        · rw [hx g' hF']; linarith
        · rw [hy g' hF' hg']; linarith
    · refine ⟨g, hg, j, hj, hR, ?_⟩
      rw [hx g hg, hy g hg (Ne.symm hig), num_eq (hx j hj)]
      by_cases hij : i = j
      · subst hij
        obtain ⟨m, ⟨a1, a2⟩, a3, a4⟩ := H.at_g C hg hR
        rw [num_eq hid] at P
        exact P.look_j a1 a2 a3 a4
      · rw [num_eq (hy j hj (Ne.symm hij))]; exact P
  · exact absurd trivial H

/-- **What is known of a follower `g` with an old target above it**: the others are not much above it, since it read that
target from them; and if `g` has the last colour, one of them is not more than `1/4` above, or all lie together with `g`. -/
def Rising (F : ι → Prop) (R : ι → ι → Prop) (ρ : ι → ℕ) (κ : ℕ) (x y : ι → ℝ) : Prop := ∀ g, F g → x g < y g →
  (∀ j, F j → R g j → Under (1 / 2) (x g) (y g) (num ρ κ x j) (num ρ κ y j)) ∧
  (ρ g = κ → (∃ j, F j ∧ R g j ∧ Under (1 / 4) (x g) (y g) (num ρ κ x j) (num ρ κ y j)) ∨
    ∀ j, F j → R g j → ∃ k : ℤ, 0 ≤ k ∧ Tied (x g) (y g) (num ρ κ x j + k) (num ρ κ y j + k))

theorem rising_step (C : Crew F R ρ κ) (H : Ev F R ρ κ q x y x' y') (hs : ∀ j, F j → y j ≤ x j + 1 / 4)
    (L : Rising F R ρ κ x y) : Rising F R ρ κ x' y' := by
  intro g hg hlt
  rcases H with H | ⟨i, m, hx, hy⟩ | ⟨i, hi, hid, hx, hy, H⟩
  · rw [(H g hg).1, (H g hg).2] at hlt ⊢
    obtain ⟨L1, L2⟩ := L g hg hlt
    refine ⟨fun j hj hR => ?_, fun e => (L2 e).imp (fun ⟨j, hj, hR, U⟩ => ⟨j, hj, hR, ?_⟩) fun U j hj hR => ?_⟩
    · rw [num_eq (H j hj).1, num_eq (H j hj).2]; exact L1 j hj hR
    · rw [num_eq (H j hj).1, num_eq (H j hj).2]; exact U j hj hR
    · rw [num_eq (H j hj).1, num_eq (H j hj).2]; exact U
  · rw [hy g hg] at hlt ⊢
    by_cases hig : i = g
    · subst hig
      have hlt' : x i < y i := by
        by_contra hc
        exact absurd hlt (not_lt.2 (m.2 _ (not_lt.1 hc) le_rfl))
      obtain ⟨L1, L2⟩ := L i hg hlt'
      have ex : ∀ j, F j → R i j → num ρ κ x' j = num ρ κ x j := fun j hj hR => num_eq (hx j hj (C.irr _ _ hR).symm)
      refine ⟨fun j hj hR => ?_, fun e => (L2 e).imp (fun ⟨j, hj, hR, U⟩ => ⟨j, hj, hR, ?_⟩) fun U j hj hR => ?_⟩
      · rw [ex j hj hR, num_eq (hy j hj)]; exact (L1 j hj hR).move_g m hlt'.le
      · rw [ex j hj hR, num_eq (hy j hj)]
        obtain ⟨k, k0, t⟩ := U j hj hR
        exact ⟨k, k0, t.move m⟩
      · rw [ex j hj hR, num_eq (hy j hj)]; exact U.move_g m hlt'.le
    · rw [hx g hg (Ne.symm hig)] at hlt ⊢
      obtain ⟨L1, L2⟩ := L g hg hlt
      have mv : ∀ j, F j → Mid (num ρ κ x j) (num ρ κ y j) (num ρ κ x' j) := fun j hj => by
        by_cases hij : j = i
        · subst hij; exact num_mid m
        · rw [num_eq (hx j hj hij)]; exact ⟨fun _ h _ => h, fun _ h _ => h⟩
      refine ⟨fun j hj hR => ?_, fun e => (L2 e).imp (fun ⟨j, hj, hR, U⟩ => ⟨j, hj, hR, ?_⟩) fun U j hj hR => ?_⟩
      · rw [num_eq (hy j hj)]; exact (L1 j hj hR).move_j (mv j hj)
      · rw [num_eq (hy j hj)]
        obtain ⟨k, k0, t⟩ := U j hj hR
        exact ⟨k, k0, (t.symm.move ((mv j hj).shift k)).symm⟩
      · rw [num_eq (hy j hj)]; exact U.move_j (mv j hj)
  · rw [hx g hg] at hlt ⊢
    by_cases hig : i = g
    · -- `g` itself looks
      subst hig
      rcases H with ⟨Ξ, T, c, hc, hT, ⟨h1, h2⟩, ⟨h3, h4⟩, -, h6⟩ | ⟨-, H, -⟩
      swap
      · exact absurd hlt (not_lt.2 H)
      have c1 : (c : ℝ) ≤ κ := by exact_mod_cast hc
      have eT : ∀ j, F j → R i j → T = num ρ κ x j + κ - c := fun j hj hR => by
        rw [hT]; unfold num; linarith [h6 j hj hR]
      have eB : ∀ j, F j → num ρ κ y j ≤ num ρ κ x j + 1 / 4 := fun j hj => by unfold num; linarith [hs j hj]
      have tie : ∀ j, F j → R i j → num ρ κ x j < num ρ κ y j →
          ∃ k : ℤ, 0 ≤ k ∧ Tied (x i) (y' i) (num ρ κ x j + k) (num ρ κ y j + k) := fun j hj hR hu => by
        have e := eT j hj hR
        have e2 := eB j hj
        refine ⟨(κ : ℤ) - c, by omega, ?_⟩
        have e' : num ρ κ x j + (((κ : ℤ) - c : ℤ) : ℝ) = T := by push_cast; linarith
        have e'' : num ρ κ y j + (((κ : ℤ) - c : ℤ) : ℝ) = T + (num ρ κ y j - num ρ κ x j) := by push_cast; linarith
        rw [e', e'']
        exact tied_of (by linarith) h1 (by linarith) h3 (by linarith) (by linarith)
      have und : ∀ j, F j → R i j → num ρ κ y j ≤ num ρ κ x j →
          Under (1 / 4) (x i) (y' i) (num ρ κ x j) (num ρ κ y j) := fun j hj hR hd => by
        have e := eT j hj hR
        exact ⟨by linarith, by linarith, .inl hd⟩
      have ex : ∀ j, F j → R i j → num ρ κ x' j = num ρ κ x j ∧ num ρ κ y' j = num ρ κ y j := fun j hj hR =>
        ⟨num_eq (hx j hj), num_eq (hy j hj (C.irr _ _ hR).symm)⟩
      refine ⟨fun j hj hR => ?_, fun _ => ?_⟩
      · rw [(ex j hj hR).1, (ex j hj hR).2]
        rcases le_or_gt (num ρ κ y j) (num ρ κ x j) with hd | hu
        · obtain ⟨u1, u2, u3⟩ := und j hj hR hd
          exact ⟨by linarith, by linarith, u3⟩
        · obtain ⟨k, k0, t⟩ := tie j hj hR hu
          exact t.under k0
      · by_cases hd : ∃ j, F j ∧ R i j ∧ num ρ κ y j ≤ num ρ κ x j
        · obtain ⟨j, hj, hR, hd⟩ := hd
          exact .inl ⟨j, hj, hR, by rw [(ex j hj hR).1, (ex j hj hR).2]; exact und j hj hR hd⟩
        · push Not at hd
          exact .inr fun j hj hR => by rw [(ex j hj hR).1, (ex j hj hR).2]; exact tie j hj hR (hd j hj hR)
    · -- another robot looks
      rw [hy g hg (Ne.symm hig)] at hlt ⊢
      obtain ⟨L1, L2⟩ := L g hg hlt
      have s2 := hs g hg
      have ex : ∀ j, F j → j ≠ i → num ρ κ x' j = num ρ κ x j ∧ num ρ κ y' j = num ρ κ y j := fun j hj hne =>
        ⟨num_eq (hx j hj), num_eq (hy j hj hne)⟩
      have own : R g i → Reads F R ρ κ x i (y' i) → num ρ κ x i ≤ x g ∧ num ρ κ y' i ≤ x g ∧
          ∃ k : ℤ, 0 ≤ k ∧ Tied (x g) (y g) (num ρ κ x i + k) (num ρ κ y' i + k) := fun hR H => by
        obtain ⟨m, ⟨a1, a2⟩, a3, a4⟩ := H.at_g C hg hR
        exact tied_look (L1 i hi hR).1 (by linarith) s2 a1 a2 a3 a4
      have step : ∀ u : ℝ, 0 ≤ u → ∀ j, F j → R g j → Under u (x g) (y g) (num ρ κ x j) (num ρ κ y j) →
          Under u (x g) (y g) (num ρ κ x' j) (num ρ κ y' j) := fun u u0 j hj hR U => by
        by_cases hij : j = i
        · subst hij
          rw [num_eq (hx j hj)]
          rcases H with H | ⟨-, H, -⟩
          · obtain ⟨a1, a2, a3⟩ := own hR H
            exact ⟨by linarith, by linarith, .inr a3⟩
          · rw [num_eq hid] at U
            exact U.signal (by unfold num; linarith)
        · rw [(ex j hj hij).1, (ex j hj hij).2]; exact U
      refine ⟨fun j hj hR => step _ (by norm_num) j hj hR (L1 j hj hR), fun e => ?_⟩
      rcases L2 e with ⟨j, hj, hR, U⟩ | U
      · exact .inl ⟨j, hj, hR, step _ (by norm_num) j hj hR U⟩
      · rcases H with H | ⟨-, -, Ξ, H⟩
        · refine .inr fun j hj hR => ?_
          by_cases hij : j = i
          · subst hij
            rw [num_eq (hx j hj)]
            exact (own hR H).2.2
          · rw [(ex j hj hij).1, (ex j hj hij).2]; exact U j hj hR
        · left
          obtain ⟨j, hji, hj, hR⟩ : ∃ j, j ≠ i ∧ F j ∧ R g j := by
            by_cases hR : R g i
            · exact C.more g i hg hi hR
            · obtain ⟨j, hj, hR'⟩ := C.some g hg
              exact ⟨j, fun h => hR (h ▸ hR'), hj, hR'⟩
          obtain ⟨k, k0, t⟩ := U j hj hR
          refine ⟨j, hj, hR, ?_⟩
          rw [(ex j hj hji).1, (ex j hj hji).2]
          have hg' := H g hg (Ne.symm hig)
          rw [e] at hg'
          exact t.good k0 (C.pos j) (C.le j) hg' (H j hj hji)

/-- **The start of the time on the column**: a follower more than `3/4` below the leader is low, whatever its old
target is. -/
theorem lowly_of (C : Crew F R ρ κ) (hs : ∀ j, F j → y j ≤ x j + 1 / 4) (L : Rising F R ρ κ x y) {g : ι} (hg : F g)
    (hl : x g < h - 3 / 4) : Lowly F R ρ κ h x y := by
  have s1 := hs g hg
  refine ⟨g, hg, ?_⟩
  obtain ⟨j₀, hj₀, hR₀⟩ := C.some g hg
  rcases le_or_gt (y g) (h - 3 / 4) with h1 | h1
  · exact ⟨j₀, hj₀, hR₀, .inl ⟨hl.le, h1⟩⟩
  have hlt : x g < y g := by linarith
  obtain ⟨L1, L2⟩ := L g hg hlt
  have tie : ∀ j, (∃ k : ℤ, 0 ≤ k ∧ Tied (x g) (y g) (num ρ κ x j + k) (num ρ κ y j + k)) →
      Pair (ρ g < κ) h (x g) (y g) (num ρ κ x j) (num ρ κ y j) := fun j ⟨k, k0, t⟩ => by
    obtain ⟨-, -, ⟨-, t1⟩, ⟨-, t2⟩, -⟩ := id t
    exact .inr (.inr ⟨k, t, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rcases lt_or_eq_of_le (C.le g) with hr | hr
  · refine ⟨j₀, hj₀, hR₀, ?_⟩
    obtain ⟨u1, -, u3 | u3⟩ := L1 j₀ hj₀ hR₀
    · exact .inr (.inl ⟨⟨⟨by linarith, s1⟩, u3⟩, .inr (.inr ⟨hr, by linarith, by linarith, by linarith⟩)⟩)
    · exact tie _ u3
  · rcases L2 hr with ⟨j, hj, hR, u1, -, u3 | u3⟩ | U
    · exact ⟨j, hj, hR, .inr (.inl ⟨⟨⟨by linarith, s1⟩, u3⟩, .inl ⟨by linarith, by linarith, by linarith⟩⟩)⟩
    · exact ⟨j, hj, hR, tie _ u3⟩
    · exact ⟨j₀, hj₀, hR₀, tie _ (U j₀ hj₀ hR₀)⟩

end events

/-! ## One *Look*, for odd `n` -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {z : ℝ × ℝ}

theorem inner_at (hc : Cells x e) {j : Fin n} (h : Inner n (x j).1) : (x j).1 = (e j : ℕ) - half n := by
  rcases hc j with ⟨hb, hw⟩ | ⟨-, h'⟩
  · exact absurd hw (h _ hb)
  · exact h'

/-- A signal point is off the base column. -/
theorem sig_off {κ k : ℕ} {b Ξ v : ℝ} (hb : Base n b) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) (h1 : 1 ≤ k)
    (h2 : k ≤ κ) : (sig n κ b Ξ v k).1 ≠ b := by
  obtain ⟨i, s, hi, hin, hs, rfl⟩ := col_offset hb hv ho hf
  obtain ⟨p, q⟩ := theta_mem hi hin h1 h2
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], q⟩
  rw [sig_eval n κ b Ξ k hi hs]
  simp only
  rcases hs with rfl | rfl <;> intro h <;> linarith

/-- **One *Look* of a follower for odd `n`**, before the break is complete: it stays; or it gets a signal from a leader
off its base column; or it reads its row from the others. -/
theorem odd_look (ho : Odd n) (hc : Cells x e) (hi : Inner n (x i).1) (hL : SevenTrueBreaks.Sees col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) :
    z = x i ∨
    ((∃ b l, Leads x b l ∧ (x l).1 ≠ b) ∧ z.2 ≤ (x i).2 ∧
      ∃ Ξ : ℝ, ∀ j, Inner n (x j).1 → j ≠ i → (x j).2 = Ξ ∨ (x j).2 = Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2)) ∨
    ∃ Ξ T : ℝ, ∃ c : ℕ, c ≤ (palette col).card ∧ T = Ξ - (c + 1 / 2) ∧ ((x i).2 ≤ T ∧ T ≤ (x i).2 + 1 / 4) ∧
      (z.2 ≤ T ∧ T ≤ z.2 + 1 / 4) ∧
      (∀ j, Inner n (x j).1 → j ≠ i → (x j).2 ≤ Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2)) ∧
      ∀ j, Inner n (x j).1 → j ≠ i → (x j).1 ≠ -(x i).1 → (x j).2 = Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2) := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have b00 : Base n 0 := (base_odd ho).2 rfl
  have own : ∀ {b u : ℝ}, Base n b → Own b u := fun {b u} hb => by
    rw [(base_odd ho).1 hb]; unfold Own; rw [mul_zero]
  have ne1 : ∀ j, Inner n (x j).1 → j ≠ i → (x j).1 ≠ (x i).1 := fun j hj hji h => by
    rw [inner_at hc hj, inner_at hc hi] at h
    exact hji (e.injective (Fin.ext (by exact_mod_cast (sub_left_inj.1 h))))
  have onc : OnCol n (x i).1 := ⟨e i, (e i).isLt, inner_at hc hi⟩
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, ⟨hsig, k1, k2, hown, hfo, hgood⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal
    right; left
    refine ⟨?_, ?_, Ξ + (x i).2, fun j hj hji => ?_⟩
    · obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
      refine ⟨b, j, ⟨hb, wide_of_near hnear⟩, ?_⟩
      have := sig_off (Ξ := Ξ) hb onc hown hfo k1 k2
      rw [← hsig] at this
      exact this
    · rw [ez, ht]
      linarith [mul_nonpos_of_nonneg_of_nonpos b0 hr]
    · have := hgood _ (hQ.mem hji) hj.foll (own hb) fun h => by
        have h' : ((x j).1, (x j).2 - (x i).2) = ((x i).1, (0 : ℝ)) := h
        exact ne1 j hj hji (Prod.mk.inj h').1
      rcases this with h | h
      · left
        change (x j).2 - (x i).2 = Ξ at h
        linarith
      · right
        change (x j).2 - (x i).2 = Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2) at h
        linarith
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  -- the final phase
  obtain ⟨⟨⟨-, p2, -⟩, lone⟩, -⟩ := hR
  have hself := Finset.mem_insert_self ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q
  have calls : ∀ q ∈ insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q, Foll n q.1.1 → off (palette col) Ξ q ≠ 0 →
      off (palette col) Ξ q < 0 ∧ Closest n (insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q) q 0 := fun q hq hf h => by
    obtain ⟨b, hb, hcl, ⟨h1, -⟩ | ⟨-, h2⟩⟩ := (p2 q hq hf).2 h
    · rw [(base_odd ho).1 hb] at hcl; exact ⟨h1, hcl⟩
    · exact absurd (own hb) h2
  have low : ∀ q ∈ insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q, Foll n q.1.1 → off (palette col) Ξ q ≤ 0 := fun q hq hf => by
    by_cases h : off (palette col) Ξ q = 0
    · exact h.le
    · exact (calls q hq hf h).1.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = row Ξ (rk (palette col) c') := ⟨_, rfl⟩
  have o1 := low _ hself hi.foll
  have o2 := (abs_le.1 (p2 _ hself hi.foll).1).1
  change (0 : ℝ) - row Ξ (rk (palette col) c') ≤ 0 at o1
  change -(1 / 4) ≤ (0 : ℝ) - row Ξ (rk (palette col) c') at o2
  rw [← hρ] at o1 o2
  -- a robot off its row is in the mirror column
  have mirror : (∀ q ∈ Q, Foll n q.1.1 → off (palette col) Ξ q ≠ 0 → q.2 = c' ∧
      Closest n (insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q) (((x i).1, 0), c') 0) →
      ∀ j, Inner n (x j).1 → j ≠ i → (x j).1 ≠ -(x i).1 →
        (x j).2 = Ξ + (x i).2 - ((rk (palette col) (col j) : ℝ) + 1 / 2) := fun key j hj hji hm => by
    have hq := hQ.mem hji
    by_contra hne
    have h1 : off (palette col) Ξ (lower (x i).2 x j, col j) ≠ 0 := fun h => hne (by
      change (x j).2 - (x i).2 - (Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2)) = 0 at h
      linarith)
    obtain ⟨k1, k2⟩ := key _ hq hj.foll h1
    have k3 := (calls _ (Finset.mem_insert_of_mem hq) hj.foll h1).2 _ hself hi.foll k1.symm
    have k4 := k2 _ (Finset.mem_insert_of_mem hq) hj.foll k1
    change |(x j).1 - 0| ≤ |(x i).1 - 0| at k3
    change |(x i).1 - 0| ≤ |(x j).1 - 0| at k4
    rw [sub_zero, sub_zero] at k3 k4
    rcases abs_eq_abs.1 (le_antisymm k3 k4) with h | h
    · exact ne1 j hj hji h
    · exact hm h
  have below : ∀ j, Inner n (x j).1 → j ≠ i → (x j).2 ≤ Ξ + (x i).2 - ((rk (palette col) (col j) : ℝ) + 1 / 2) :=
    fun j hj hji => by
      have h := low _ (Finset.mem_insert_of_mem (hQ.mem hji)) hj.foll
      change (x j).2 - (x i).2 - (Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2)) ≤ 0 at h
      linarith
  suffices H : t = ((x i).1, 0) ∨ ((β * t.2 ≤ ρ ∧ ρ ≤ β * t.2 + 1 / 4) ∧ ∀ q ∈ Q, Foll n q.1.1 →
      off (palette col) Ξ q ≠ 0 → q.2 = c' ∧
        Closest n (insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q) (((x i).1, 0), c') 0) by
    rcases H with H | ⟨hz, key⟩
    · exact .inl (stay H)
    · exact .inr (.inr ⟨Ξ + (x i).2, ρ + (x i).2, rk (palette col) c', rk_le _ _, by rw [hρ]; unfold row; ring,
        ⟨by linarith, by linarith⟩, ⟨by rw [ez]; linarith [hz.1], by rw [ez]; linarith [hz.2]⟩, below, mirror key⟩)
  rcases hRep with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨⟨⟨b, hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ho h
  · -- a last signal of its own
    have e2 : t.2 = ρ - 1 / 4 := by rw [ht, hρ]
    refine .inr ⟨⟨by rw [e2]; nlinarith, by rw [e2]; nlinarith⟩, fun q hq hf h => ⟨?_, ?_⟩⟩
    · by_contra hne
      have := hSt.2 q (Finset.mem_insert_of_mem hq) hf hne
      unfold Right at this
      exact h (by unfold off; rw [this, sub_self])
    · have := hN.2.1
      rwa [(base_odd ho).1 hN.1] at this
  · exact absurd ⟨b, hN, own hN.1⟩ hno
  · exact .inl ht
  · -- to the row
    by_cases h0 : ρ = 0
    · exact .inl (by rw [ht, ← hρ, h0])
    · have e2 : t.2 = ρ := by rw [ht, hρ]
      have hv : off (palette col) Ξ ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') ≠ 0 := fun h => h0 (by
        change (0 : ℝ) - row Ξ (rk (palette col) c') = 0 at h
        rw [← hρ] at h; linarith)
      refine .inr ⟨⟨by rw [e2]; nlinarith, by rw [e2]; nlinarith⟩, fun q hq hf h =>
        ⟨lone q (Finset.mem_insert_of_mem hq) _ hself hf hi.foll h hv, (calls _ hself hi.foll hv).2⟩⟩

end look

/-! ## The team of a world with odd `n` -/

section team

variable {n m : ℕ} {col : Fin n → Fin m}

/-- The robot in column `i` is a follower: it is not in the middle column. -/
def Out (e : Fin n ≃ Fin n) (j : Fin n) : Prop := 2 * (e j : ℕ) + 1 ≠ n

/-- `j` is in another column than `i`, and not in its mirror column. -/
def Apart (e : Fin n ≃ Fin n) (i j : Fin n) : Prop := (e i : ℕ) ≠ e j ∧ (e i : ℕ) + e j + 1 ≠ n

theorem base_mid (ho : Odd n) (k : ℕ) : Base n ((k : ℝ) - half n) ↔ 2 * k + 1 = n := by
  rw [base_odd ho]
  unfold half
  constructor
  · intro h
    have : (2 * (k : ℝ) + 1) = n := by linarith
    exact_mod_cast this
  · intro h
    have : (2 * (k : ℝ) + 1) = n := by exact_mod_cast h
    linarith

theorem out_iff (hn : 5 ≤ n) (ho : Odd n) {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} (hc : Cells x e) (j : Fin n) :
    Out e j ↔ Inner n (x j).1 := by
  have hb := base_mid ho (e j)
  constructor
  · intro h
    exact inner_of_fcol hn (fun h' => h (hb.1 h')) (hc j)
  · intro h h'
    rcases hc j with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact h _ h1 h2
    · exact h1 (hb.2 h')

theorem apart_ne {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} (hc : Cells x e) {i j : Fin n}
    (hi : Inner n (x i).1) (hj : Inner n (x j).1) (h : Apart e i j) : (x j).1 ≠ -(x i).1 := by
  rw [inner_at hc hi, inner_at hc hj]
  unfold half
  intro h'
  have : ((e i : ℕ) : ℝ) + (e j : ℕ) + 1 = n := by linarith
  exact h.2 (by exact_mod_cast this)

/-- Every rank belongs to a colour. -/
theorem rk_onto (K : Finset (Fin m)) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ K.card) : ∃ c ∈ K, rk K c = k := by
  have himg : K.image (rk K) = Finset.Icc 1 K.card := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_Icc.2 ⟨rk_pos hc, rk_le K c⟩
    · rw [Nat.card_Icc, Finset.card_image_of_injOn fun a ha b hb h => rk_inj ha hb h]
      omega
  have : k ∈ K.image (rk K) := by rw [himg]; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  exact Finset.mem_image.1 this

/-- **The team for odd `n ≥ 5`**, two or more colours, two or more robots of each: only one robot leads, so of the four
robots of the last two colours at most two are the leader and a given follower. -/
theorem crew (hn : 5 ≤ n) (ho : Odd n) (hm : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h2 : ∃ i j, col i ≠ col j)
    (e : Fin n ≃ Fin n) : Crew (Out e) (Apart e) (fun j => rk (palette col) (col j)) (palette col).card := by
  have two : ∀ k, 1 ≤ k → k ≤ (palette col).card →
      ∃ a b, a ≠ b ∧ rk (palette col) (col a) = k ∧ rk (palette col) (col b) = k := fun k k1 k2 => by
    obtain ⟨c, hc, hk⟩ := rk_onto (palette col) k1 k2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, hb, hb'⟩ := hm a
    exact ⟨a, b, hb.symm, hk, by rw [hb', hk]⟩
  have hκ : 2 ≤ (palette col).card := by
    obtain ⟨i, j, hij⟩ := h2
    exact Finset.one_lt_card.2 ⟨_, mem_palette col i, _, mem_palette col j, hij⟩
  have one : ∀ a b, ¬ Out e a → ¬ Out e b → a = b := fun a b ha hb => e.injective (Fin.ext (by
    unfold Out at ha hb; omega))
  have at_ : ∀ k (hk : k < n), ((e (e.symm ⟨k, hk⟩) : Fin n) : ℕ) = k := fun k hk => by rw [e.apply_symm_apply]
  have ho' := Nat.odd_iff.1 ho
  refine ⟨fun i j h => ⟨h.1.symm, by have := h.2; omega⟩, fun i j h h' => h.1 (h' ▸ rfl), fun g hg => ?_,
    fun g j hg hj h => ?_, fun j => rk_pos (mem_palette col j), fun j => rk_le _ _, fun g => ?_⟩
  · by_cases h : (e g : ℕ) = 0 ∨ (e g : ℕ) + 1 = n
    · refine ⟨e.symm ⟨1, by omega⟩, ?_, ?_, ?_⟩ <;> simp only [Out, at_] <;> omega
    · refine ⟨e.symm ⟨0, by omega⟩, ?_, ?_, ?_⟩ <;> simp only [Out, at_] <;> omega
  · have l1 := (e j).isLt
    have l2 := (e g).isLt
    obtain ⟨h1, h2⟩ := h
    unfold Out at hj
    refine ⟨e.symm ⟨n - 1 - e j, by omega⟩, fun h => ?_, ?_, ?_, ?_⟩
    · have := at_ (n - 1 - e j) (by omega)
      rw [h] at this
      omega
    · simp only [Out, at_]; omega
    · simp only [at_]; omega
    · simp only [at_]; omega
  · by_contra hno
    rw [not_or] at hno
    obtain ⟨no1, no2⟩ := hno
    have k1 : ∀ a, rk (palette col) (col a) = (palette col).card → a = g ∨ ¬ Out e a := fun a ha => by
      by_contra h
      rw [not_or, not_not] at h
      exact no1 ⟨a, h.1, h.2, ha⟩
    have hg : rk (palette col) (col g) = (palette col).card := by
      obtain ⟨a, b, hab, ha, hb⟩ := two _ (by omega) le_rfl
      rcases k1 a ha with rfl | h1
      · exact ha
      rcases k1 b hb with rfl | h2
      · exact hb
      exact absurd (one a b h1 h2) hab
    have k2 : ∀ a, rk (palette col) (col a) = (palette col).card - 1 → ¬ Out e a := fun a ha h => by
      refine no2 ⟨hg, a, fun h' => ?_, h, by omega⟩
      rw [h', hg] at ha
      omega
    obtain ⟨a, b, hab, ha, hb⟩ := two ((palette col).card - 1) (by omega) (by omega)
    exact hab (one a b (k2 a ha) (k2 b hb))

end team

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- One event of the run, for the heights of the followers. -/
theorem run_ev (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) (hs : Stay r α c e t)
    (hW : ¬ SevenSpan.Complete r α c t) {q : Prop} (hq : q → ∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) :
    Ev (Out e) (Apart e) (fun j => rk (palette w.1.col) (w.1.col j)) (palette w.1.col).card q
      (fun j => (plc r α c t j).2) (fun j => (tgt r α c t j).2) (fun j => (plc r α c (t + 1) j).2)
      (fun j => (tgt r α c (t + 1) j).2) := by
  have hc : Cells (plc r α c t) e := fun j => (hs.2 j).1
  have hO := out_iff hn ho hc
  rcases SevenTrueBreaks.run_sees hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
  · exact .inl fun j _ => ⟨by simp only [hx], by simp only [hy]⟩
  · refine .inr (.inl ⟨i, ?_, fun j _ hji => by simp only [hj j hji], fun j _ => by simp only [hy]⟩)
    simp only [hx]
    exact mid_mix b0 b1
  · by_cases hiO : Out e i
    · have hiI := (hO i).1 hiO
      rcases odd_look ho hc hiI hL hW with hz | ⟨⟨b, l, hl, hne⟩, h3, Ξ, h4⟩ | ⟨Ξ, T, k, h3, h4, h5, h6, h7, h8⟩
      · refine .inl fun j _ => ⟨by simp only [hx], ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [hz, hi]
        · simp only [hy j hji]
      · refine .inr (.inr ⟨i, hiO, by simp only [hi], fun j _ => by simp only [hx], fun j _ hji => by simp only [hy j hji],
          .inr ⟨fun hq' => hne (hq hq' b l hl), h3, Ξ, fun j hj hji => h4 j ((hO j).1 hj) hji⟩⟩)
      · refine .inr (.inr ⟨i, hiO, by simp only [hi], fun j _ => by simp only [hx], fun j _ hji => by simp only [hy j hji],
          .inl ⟨Ξ, T, k, h3, h4, h5, h6, fun j hj hji => h7 j ((hO j).1 hj) hji, fun j hj hR => ?_⟩⟩)
        have hjI := (hO j).1 hj
        exact h8 j hjI (fun h => hR.1 (h ▸ rfl)) (apart_ne hc hiI hjI hR)
    · refine .inl fun j hj => ⟨by simp only [hx], ?_⟩
      simp only [hy j fun h => hiO (h ▸ hj)]

/-- **A leader of the middle base on its way out that is on the middle column has not moved since its *Look***, and it looked
there. -/
theorem still_since (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {s t : ℕ} (hst : s < t) (hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t))
    (hs : Stay r α c e s) (hW : ¬ SevenSpan.Complete r α c s) {l : Fin w.1.n} (hl : Leads (plc r α c s) 0 l)
    (hid : tgt r α c s l = plc r α c s l) (h1 : |(plc r α c s l).1| < 2 / 5) (h3 : 2 / 5 ≤ |(tgt r α c t l).1|)
    (hτ : ∀ u, s < u → u ≤ t → tgt r α c u l = tgt r α c t l) (h0 : (plc r α c t l).1 = 0) :
    ∀ u, s ≤ u → u ≤ t → (plc r α c u l).1 = 0 := by
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = (tgt r α c t l).1 := ⟨_, rfl⟩
  rw [← hτd] at h3
  have τ2 : 0 < τ * τ := by
    rcases le_total 0 τ with h | h
    · rw [abs_of_nonneg h] at h3; nlinarith
    · rw [abs_of_nonpos h] at h3; nlinarith
  -- one event moves the leader towards its target
  have mv : ∀ u, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
      (plc r α c (u + 1) l).1 = (plc r α c u l).1 + β * ((tgt r α c u l).1 - (plc r α c u l).1) := fun u => by
    rcases SevenTrueBreaks.run_sees hr hn h2 (hFr u) with ⟨hx, -⟩ | ⟨i, β, b0, b1, hx, hj, -⟩ | ⟨i, -, hx, -, -⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [hx]; ring⟩
    · by_cases hli : l = i
      · subst hli; exact ⟨β, b0, b1, by rw [hx]; rfl⟩
      · exact ⟨0, le_rfl, zero_le_one, by rw [hj l hli]; ring⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [hx]; ring⟩
  have back : ∀ d u, s < u → u + d = t → (plc r α c u l).1 * τ ≤ 0 := by
    intro d
    induction d with
    | zero => intro u _ hu; rw [show u = t from hu, h0, zero_mul]
    | succ d ih =>
      intro u hu hd
      have h := ih (u + 1) (by omega) (by omega)
      obtain ⟨β, b0, b1, hm⟩ := mv u
      rw [hτ u hu (by omega), ← hτd] at hm
      by_contra hc
      have hc' := not_le.1 hc
      rw [hm] at h
      rcases eq_or_lt_of_le b1 with rfl | b1'
      · have : ((plc r α c u l).1 + 1 * (τ - (plc r α c u l).1)) * τ = τ * τ := by ring
        linarith
      · nlinarith [mul_pos (sub_pos.2 b1') hc', mul_nonneg b0 τ2.le]
  have hs1 : (plc r α c (s + 1) l).1 = (plc r α c s l).1 := by
    obtain ⟨β, -, -, hm⟩ := mv s
    rw [hm, hid]; ring
  have side : 0 ≤ (plc r α c s l).1 * τ := by
    have e1 : (tgt r α c (s + 1) l).1 = τ := by rw [hτ (s + 1) (by omega) (by omega), hτd]
    have ne : tgt r α c (s + 1) l ≠ tgt r α c s l := fun h => by
      rw [h, hid] at e1
      rw [e1] at h1
      linarith
    rcases SevenTrueBreaks.run_sees hr hn h2 (hFr s) with ⟨-, hy⟩ | ⟨i, β, b0, b1, -, -, hy⟩ | ⟨i, -, -, hy, hL⟩
    · exact absurd (by rw [hy]) ne
    · exact absurd (by rw [hy]) ne
    · by_cases hli : l = i
      swap
      · exact absurd (hy l hli) ne
      subst hli
      rcases SevenTrueBreaks.lead_look hn (fun j => (hs.2 j).1) hl hL hW with
        ⟨H, -, -, k, k0, k1, hz, -⟩ | ⟨-, hz⟩ | ⟨-, -, -, T, β, b0, b1, hz, hT, -⟩
      · exfalso
        rw [e1] at hz
        have : |τ| ≤ |(plc r α c s l).1| := by
          rw [hz, zero_add, sub_zero, abs_mul, abs_of_nonneg k0]
          exact mul_le_of_le_one_left (abs_nonneg _) k1
        linarith
      · exfalso
        rw [e1, sub_zero] at hz
        linarith
      · have e2 : τ = (plc r α c s l).1 + β * (T.1 - (plc r α c s l).1) := by rw [← e1, hz]; rfl
        rw [e2]
        nlinarith [mul_nonneg b0 (hT rfl), mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (plc r α c s l).1)]
  have hτ0 : τ ≠ 0 := fun h => by rw [h] at τ2; simp at τ2
  have zs : (plc r α c s l).1 = 0 := by
    have := back (t - (s + 1)) (s + 1) (by omega) (by omega)
    rw [hs1] at this
    exact (mul_eq_zero.1 (le_antisymm this side)).resolve_right hτ0
  intro u hsu
  induction u, hsu using Nat.le_induction with
  | base => exact fun _ => zs
  | succ u hu ih =>
    intro hut
    have hpu := ih (by omega)
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [hs1, zs]
    · obtain ⟨β, b0, -, hm⟩ := mv u
      rw [hpu, hτ u hu' (by omega), ← hτd] at hm
      have hb := back (t - (u + 1)) (u + 1) (by omega) (by omega)
      have hf : 0 ≤ (plc r α c (u + 1) l).1 * τ := by rw [hm]; nlinarith [mul_nonneg b0 τ2.le]
      exact (mul_eq_zero.1 (le_antisymm hb hf)).resolve_right hτ0

end runs

/-- **`NoClimb` holds for odd `n`**: while the leader is on its way out and stands on the middle column, some follower
keeps its place and its target more than `1/10` below it (even `1/4`). -/
theorem noClimb_odd {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ}
    (hC : ∀ s ≤ t, ¬ SevenSpan.Complete r α c s)
    (hb : ∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) {b : ℝ} {l : Fin w.1.n}
    (hl : Leads (plc r α c t) b l) (h3 : 2 / 5 ≤ offs b (tgt r α c t l).1) (hS : Since r α c b l t) :
    Low (plc r α c t l).2 (plc r α c t) (tgt r α c t) := by
  have hg0 : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg0]; exact framed_of_vert hn hF fun _ => rfl
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
  obtain ⟨hα, e, he⟩ := id hF0
  have hst : ∀ t, Stay r α c e t := fun t => stay_run hr hn hFr ⟨hα, he⟩ t (Nat.zero_le t)
  have hc : ∀ t, Cells (plc r α c t) e := fun t j => ((hst t).2 j).1
  have C := crew hn ho w.2.2.2 h2 e
  -- before the *Look* of the leader
  have pre : ∀ u, u ≤ t → (∀ j, Out e j → (tgt r α c u j).2 ≤ (plc r α c u j).2 + 1 / 4) ∧
      Rising (Out e) (Apart e) (fun j => rk (palette w.1.col) (w.1.col j)) (palette w.1.col).card
        (fun j => (plc r α c u j).2) (fun j => (tgt r α c u j).2) := by
    intro u
    induction u with
    | zero =>
      intro _
      have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg0, start_at hr]
      rw [ta]
      exact ⟨fun j _ => by linarith, fun g _ h => absurd h (lt_irrefl _)⟩
    | succ u ih =>
      intro hu
      obtain ⟨i1, i2⟩ := ih (by omega)
      have E := run_ev (q := False) hr hn ho h2 (hFr u) (hst u) (hC u (by omega)) False.elim
      exact ⟨short_step E i1, rising_step C E i1 i2⟩
  obtain rfl := (base_odd ho).1 hl.1
  have offs0 : ∀ v, offs 0 v = |v| := fun v => by unfold offs; rw [ite_eq_left rfl]
  obtain ⟨s, hs, a1, a2, ⟨g, a3, a4⟩, a5⟩ := hS
  rw [offs0] at a2 h3
  have hls : Leads (plc r α c s) 0 l := SevenNoClimb.lead_same hn (hst t) (hst s) hl
  have still := still_since hr hn h2 hs hFr (hst s) (hC s hs.le) hls a1 a2 h3 (fun u h h' => (a5 u h h').1) (hb 0 l hl)
  have quiet : ∀ u, s ≤ u → u ≤ t → ∀ b l', Leads (plc r α c u) b l' → (plc r α c u l').1 = b := by
    intro u h h' b l' hl'
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := SevenSpan.lead_one hn (hc u) hl' (SevenNoClimb.lead_same hn (hst t) (hst u) hl)
    exact still u h h'
  have hO := fun u => out_iff hn ho (hc u)
  have run : ∀ u, s ≤ u → u ≤ t → Lowly (Out e) (Apart e) (fun j => rk (palette w.1.col) (w.1.col j))
      (palette w.1.col).card (plc r α c s l).2 (fun j => (plc r α c u j).2) (fun j => (tgt r α c u j).2) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _
      exact lowly_of C (pre s hs.le).1 (pre s hs.le).2 ((hO s g).2 a3) a4
    | succ u hu ih =>
      intro hut
      exact lowly_step C (run_ev (q := True) hr hn ho h2 (hFr u) (hst u) (hC u (by omega))
        fun _ => quiet u hu (by omega)) (pre u (by omega)).1 (ih (by omega))
  obtain ⟨g', hg', j, -, -, P⟩ := run t hs.le le_rfl
  obtain ⟨p1, p2⟩ := P.low
  rw [(a5 t hs le_rfl).2.1]
  exact ⟨g', (hO t g').1 hg', by linarith, by linarith⟩

/-- **`ManyLooks` holds for odd `n`**: the statement of `SevenNoClimb.ManyLooks` with `Odd n` added. -/
theorem manyLooks_odd : ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ t, (∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
    (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) →
    ∀ b l, Leads (plc r α c t) b l → 2 / 5 ≤ offs b (tgt r α c t l).1 →
      (tgt r α c t l).2 = (plc r α c t l).2 → Since r α c b l t →
      (∀ s < t, (∀ u, s < u → u ≤ t → (plc r α c u l).2 = (plc r α c s l).2) →
        ∀ g, Inner w.1.n (plc r α c s g).1 → (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4 →
          (tgt r α c s g).2 < (plc r α c s l).2 - 3 / 4 → 3 ≤ SevenNoClimb.looks r α c g s t) →
        Low (plc r α c t l).2 (plc r α c t) (tgt r α c t) :=
  fun _ hδ _ hn ho h2 _ hr _ _ hF _ hC hb _ _ hl h3 _ hS _ => noClimb_odd hδ hn ho h2 hr hF (fun s hs => (hC s hs).2) hb hl h3 hS

/-! ## What is left, and `TrueBreaks` for odd `n` -/

/-- **The last part**, PROVED (`SevenEvenClimb.manyLooksEven`): `SevenNoClimb.ManyLooks` for even `n`. -/
def ManyLooksEven : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ t, (∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) →
    (∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b) →
    ∀ b l, Leads (plc r α c t) b l → 2 / 5 ≤ offs b (tgt r α c t l).1 →
      (tgt r α c t l).2 = (plc r α c t l).2 → Since r α c b l t →
      (∀ s < t, (∀ u, s < u → u ≤ t → (plc r α c u l).2 = (plc r α c s l).2) →
        ∀ g, Inner w.1.n (plc r α c s g).1 → (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4 →
          (tgt r α c s g).2 < (plc r α c s l).2 - 3 / 4 → 3 ≤ SevenNoClimb.looks r α c g s t) →
        Low (plc r α c t l).2 (plc r α c t) (tgt r α c t)

/-- **`ManyLooks` is equivalent to its case of even `n`.** -/
theorem manyLooks_iff : ManyLooks ↔ ManyLooksEven := by
  constructor
  · intro H δ hδ w hn _ h2
    exact H δ hδ w hn h2
  · intro H δ hδ w hn h2
    by_cases ho : Odd w.1.n
    · exact manyLooks_odd δ hδ w hn ho h2
    · exact H δ hδ w hn ho h2

/-- **`NoClimb` is equivalent to the case of `ManyLooks` with even `n`.** -/
theorem noClimb_iff_even : NoClimb ↔ ManyLooksEven := SevenNoClimb.noClimb_iff.trans manyLooks_iff

/-- **`TrueBreaks` from the case of even `n`.** -/
theorem trueBreaks_of_even (H : ManyLooksEven) : SevenSpan.TrueBreaks :=
  SevenNoClimb.trueBreaks_of_many (manyLooks_iff.2 H)

/-- **The invariant before the first complete break, for odd `n`, without a hypothesis**: the proof of
`SevenTrueBreaks.fine_run` with `noClimb_odd` in place of `NoClimb`. -/
theorem fine_odd {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : ∀ t,
      (∀ s < t, ¬ SevenSpan.Complete r α c s) →
      (∀ b l, Leads (plc r α c t) b l →
        SevenTrueBreaks.Fine (palette w.1.col).card (Since r α c b l t) (plc r α c t) (tgt r α c t) b l) ∧
        SevenTrueBreaks.Range (palette w.1.col).card (plc r α c t) (tgt r α c t) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
  intro t
  induction t with
  | zero =>
    intro _
    have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg, start_at hr]
    refine ⟨fun b l hl => ?_, fun g _ => by rw [ta]; constructor <;> linarith⟩
    rw [ta]
    rcases lt_trichotomy (offs b (plc r α c 0 l).1) (2 / 5) with h | h | h
    · exact .near h h
    · exact .wait h rfl le_rfl (.inl ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩) (.inl rfl)
    · exact .far h (SevenTrueBreaks.side_self _ _) h
  | succ t ih =>
    intro hW
    obtain ⟨hI, hR⟩ := ih fun s hs => hW s (by omega)
    obtain ⟨-, e, he⟩ := id (hFr t)
    have hc : Cells (plc r α c t) e := fun j => (he j).1
    rcases SevenTrueBreaks.run_sees hr hn h2 (hFr t) with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
    · have keep : ∀ b l, Since r α c b l t → offs b (plc r α c t l).1 < 2 / 5 → Since r α c b l (t + 1) := fun b l hS ho =>
        hS.succ (by rw [hy]) (by rw [hx]) (by rw [hx]; exact ho)
      have M : SevenTrueBreaks.Move (plc r α c t) (tgt r α c t) (plc r α c t) e (e.symm ⟨0, by omega⟩) 0 :=
        ⟨hn, hc, hc, le_rfl, zero_le_one, by unfold partWay; simp only [zero_mul, add_zero], fun _ _ => rfl⟩
      rw [hx, hy]
      exact ⟨fun b l hl => M.fine (hI b l hl) (fun hS _ ho => keep b l hS ho), hR⟩
    · have M : SevenTrueBreaks.Move (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) e i β :=
        ⟨hn, hc, SevenSpan.cells_succ hr hn (hFr t) he, b0, b1, hx, hj⟩
      refine ⟨fun b l hl => ?_, by rw [hy]; exact M.range hR⟩
      have hl' := M.lead hl
      have := M.fine (S' := Since r α c b l (t + 1)) (hI b l hl') fun hS h ho => hS.succ (by rw [hy]) h ho
      rwa [← hy] at this
    · have T : SevenTrueBreaks.Turn w.1.col (plc r α c t) (tgt r α c t) (tgt r α c (t + 1)) e i :=
        ⟨hn, hc, hi, hy, hL, hW t (by omega)⟩
      have keep : ∀ b l, offs b (plc r α c t l).1 < 2 / 5 → Since r α c b l t → tgt r α c (t + 1) l = tgt r α c t l →
          Since r α c b l (t + 1) := fun b l ho hS h => hS.succ h (by rw [hx]) (by rw [hx]; exact ho)
      have far : ∀ {b l}, Since r α c b l t → offs b (plc r α c t l).1 < 2 / 5 :=
        fun ⟨s, hs, _, _, _, h⟩ => (h t hs le_rfl).2.2
      rw [hx]
      refine ⟨fun b l hl => ?_, T.range hR⟩
      rcases SevenSpan.lead_or (plc r α c t) i with hi' | ⟨b₁, hi'⟩
      · refine T.fine_foll hi' hl (hI b l hl) (fun hS h => keep b l (far hS) hS h) fun hb hS h1 _ => ?_
        have hW' : ∀ s ≤ t + 1, ¬ SevenSpan.Complete r α c s := fun s hs => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hs) with h | rfl
          · exact hW s h
          · have := hW t (by omega)
            unfold SevenSpan.Complete at this ⊢
            rwa [hx]
        have := noClimb_odd hδ hn ho h2 hr hF (t := t + 1) hW' (b := b) (l := l)
        rw [hx] at this
        exact this hb hl h1 hS
      · by_cases hli : l = i
        · subst hli
          refine T.fine_own hl (fun b l hl => ⟨_, hI b l hl⟩) hR fun ho hlow =>
            ⟨t, Nat.lt_succ_self t, hi, ho, hlow, fun u hu hut => ?_⟩
          obtain rfl : u = t + 1 := by omega
          exact ⟨rfl, by rw [hx], by rw [hx]; exact ho⟩
        · exact T.fine_other hi' hl hli (hI b l hl) fun hS h => keep b l (far hS) hS h

/-- **`TrueBreaks` holds for odd `n`, without a hypothesis**: the first complete break is not transient.  The premise of
`SevenSpan.TrueBreaks` that no state before is clean is not needed. -/
theorem trueBreaks_odd {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} (hW : ∀ s < t, ¬ SevenSpan.Complete r α c s)
    (hT : SevenSpan.Complete r α c t) : ∃ V, SevenSpan.Rest V (plc r α c t) (tgt r α c t) := by
  have hg : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg]; exact framed_of_vert hn hF fun _ => rfl
  obtain ⟨-, e, he⟩ := id (p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t))
  obtain ⟨h, hh⟩ := hT
  exact ⟨_, SevenTrueBreaks.fine_rest hn (fun j => (he j).1)
    (fun b l hl => ⟨_, (fine_odd hδ hn ho h2 hr hF t hW).1 b l hl⟩) hh⟩

end SevenManyLooks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
