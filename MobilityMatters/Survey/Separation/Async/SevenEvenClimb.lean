module

public import MobilityMatters.Survey.Separation.Async.SevenRowLast

@[expose] public section

/-!
# Seventh revision for `separation/async`: `ManyLooksEven` and `LateClimb` hold, so `OverClean` holds for all `n`

Hub task 7189.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Both open statements about even `n` are proved exactly as they stand, with no hypothesis on the run beyond their own
premises.**  With the odd case (tasks 7179, 7181) the statements that rested on them hold for all `n`.

| source | Lean | status |
|---|---|---|
| ours, on p. 187 (task 7179): `SevenManyLooks.ManyLooksEven` | `SevenEvenClimb.manyLooksEven` | PROVED, no hypothesis |
| ours (task 7181): `SevenRowLast.LateClimb`, from any time at which `Ready` holds | `SevenEvenClimb.lateClimb` | PROVED, no hypothesis |
| ours: the common form, from any time at which no follower has a higher target | `SevenEvenClimb.climb` | PROVED |
| p. 188, one *Look* of a follower, even `n` | `SevenEvenClimb.even_look` | PROVED |
| ours: the three cases of the leaders' ranks | `SevenEvenClimb.team`, `first_step`, `Low2.step`, `Low3.step` | PROVED |
| ours (tasks 7169, 7175): `NoClimb`, `ManyLooks`, all `n` | `SevenEvenClimb.noClimb`, `manyLooks` | PROVED, no hypothesis |
| ours (task 7161): `TrueBreaks`, all `n` | `SevenEvenClimb.trueBreaks` | PROVED, no hypothesis |
| ours (task 7171): `RowLast`, `LastHeight`, `OverFirm`, all `n` | `SevenEvenClimb.rowLast`, `lastHeight`, `overFirm` | PROVED, no hypothesis |
| ours, S7 of task 7113: `OverClean`, all `n` | `SevenEvenClimb.overClean` | PROVED, no hypothesis |
| `Span`, `RowOver` | | not used here; both REFUTED: `SevenLowLooks.not_span`, `SevenRowInside.not_rowOver` |
| `PhiDrops`, `FewReturns` (both false), `StartLength`, `StartEnds` | | not used here |

Theorem 2 for this program is **not** proved by this file: `Span` and `RowOver` are false as stated, a version
with larger constants and the length of the start stay open.

## Why

Heights are in grid units.  The *number* of a follower is its height plus the rank of its colour: the level at which it is on
its row.  `h` is the height of the leader that waits to go out.

*One Look* (`even_look`).  If a *Look* gives the follower `i` a higher target, it reads a level `θ` and takes a rank `c` for its
own.  Either `c` is the rank of the leader of its own half, and the target is at most the row `θ - c`; or `c` is the rank of the
other leader, the target is at most `1/4` above that row, and every leader is at `θ + 1/2` or on a row `θ - k` (`Fits`).
All other followers have the number `θ`, except robots of rank `c`, and those only if **both** leaders have the rank `c`.
Every other *Look*, signals included, only lowers a target, and that never hurts below.

*First case* (`first_step`): both leaders have the rank `L`, and a robot has a higher one.  Then two followers have it, and when a
low follower rises, one of them is a row lower than the target.  Go on with that one.

*Second case* (`Low2`): both leaders have the highest rank `L`.  A follower of a smaller rank that rises gets a number at most
`θ - 3/4`.  So the followers of smaller ranks never raise their highest number, two of them with higher targets are never at one
level (`Apart`), and one of them stays at most at `B = h - 1/4 + L` (`Capped`).  A row above `h - 1/4` cannot be read.

*Third case* (`Low3`): the leaders have different ranks, so at a rising *Look* **all** others have the number `θ`.  Let `L` be the
rank of the leader of the half of the low follower, and `B = h - 1/4 + L`.  At most two followers are above `B` with place or
target, and at most one of them is on its way up through `B` (`TwoAt`).  A second one would have to read a level in `(B - 1/4, B]`,
and no level there fits to `h` (`Fits.gap`).  There are at least four followers, so every *Look* sees one that is not above `B`.

*Old targets* (`Old2`, `Old3`).  What is needed when the leader looks is kept from the start of the run, and it is trivial when no
follower has a higher target.  So it holds at `Ready` too, and one proof (`climb`) gives both statements.

This answers the point left open in task 7179: at one level at most one follower besides the low one has an old target up through
`B`, and the signals of the second leader do no harm.

## Search

None was run for this task: the proof covers every run, with the coincidences (a stop exactly at the end of a window, equal
heights).  The earlier searches of tasks 7179 and 7181 found no violation, which agrees.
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

namespace SevenEvenClimb

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenTrueBreaks (Low Since NoClimb)
open SevenNoClimb (Stay stay_run stay_succ)
open SevenManyLooks (mid_mix ManyLooksEven inner_at)
open SevenRowLast (Before SinceFrom LateClimb Ready)

/-! ## Heights only: the followers as numbers

`F` are the followers, `ρ` the ranks of their colours, `lo i` and `la i` the ranks of the leaders of the own and of the other
half of `i`.  `x` are the heights of the places, `y` those of the targets.  The *number* of `j` is `x j + ρ j`: the level at
which `j` is on its row. -/

section heights

variable {ι : Type*} (F : ι → Prop) (ρ lo la : ι → ℕ) (K : ℝ → Prop)

/-- **A *Look* that raises the follower `i`**, with the level `θ`, the assumed rank `c` and the target `z`.  All others are at
the level `θ`, except robots of rank `c`, and those only if both leaders have rank `c`.  Either `c` is the rank of the own leader
and `z` is at most the row; or `c` is the rank of the other leader, `z` is at most `1/4` above the row, and the leaders fit to
`θ` (`K`). -/
def Rise (x : ι → ℝ) (i : ι) (z : ℝ) : Prop := ∃ θ : ℝ, ∃ c : ℕ, θ - c - 1 / 4 ≤ x i ∧
  (∀ j, F j → j ≠ i → x j + ρ j = θ ∨ (ρ j = c ∧ lo i = c ∧ la i = c)) ∧
  ((c = lo i ∧ z ≤ θ - c) ∨
    (c = la i ∧ z ≤ θ - c + 1 / 4 ∧ K θ ∧ (θ - c ≤ x i ∨ (lo i = c ∧ ∀ j, F j → j ≠ i → ρ j ≠ c))))

/-- **One event**: robots advance to their targets; or the follower `i` looks, and its new target is not above it or comes
from `Rise`. -/
def Ev (x y x' y' : ι → ℝ) : Prop :=
  (∀ j, F j → SevenManyLooks.Mid (x j) (y j) (x' j) ∧ y' j = y j) ∨
  ∃ i, F i ∧ y i = x i ∧ (∀ j, F j → x' j = x j) ∧ (∀ j, F j → j ≠ i → y' j = y j) ∧
    (y' i ≤ x i ∨ Rise F ρ lo la K x i (y' i))

variable {F ρ lo la K} {x y x' y' : ι → ℝ} {g i : ι} {z h B : ℝ}

/-- A place on the way up was not higher before, and the target was above it. -/
theorem mid_up {a s p : ℝ} (m : SevenManyLooks.Mid a s p) (h : p < s) : a < s ∧ a ≤ p := by
  have h1 : a < s := by
    by_contra hc
    exact absurd h (not_lt.2 (m.2 s (not_lt.1 hc) le_rfl))
  exact ⟨h1, m.2 a le_rfl h1.le⟩

theorem Rise.short (H : Rise F ρ lo la K x i z) : z ≤ x i + 1 / 2 := by
  obtain ⟨θ, c, h1, -, ⟨-, h2⟩ | ⟨-, h2, -⟩⟩ := H <;> linarith

/-- No target is more than `1/2` above the place. -/
theorem half_step (H : Ev F ρ lo la K x y x' y') (hs : ∀ j, F j → y j ≤ x j + 1 / 2) :
    ∀ j, F j → y' j ≤ x' j + 1 / 2 := by
  intro j hj
  rcases H with H | ⟨i, -, hi, hx, hy, H⟩
  · obtain ⟨m, e⟩ := H j hj
    rw [e]
    linarith [m.2 (y j - 1 / 2) (by linarith [hs j hj]) (by linarith)]
  · by_cases hji : j = i
    · subst hji
      rw [hx j hj]
      rcases H with H | H
      · linarith
      · exact H.short
    · rw [hx j hj, hy j hj hji]; exact hs j hj

/-- The heights that the leaders of a complete last signal can have: `h` is at `Ξ`, or on a row. -/
def Fits (h θ : ℝ) : Prop := h = θ + 1 / 2 ∨ ∃ k : ℕ, h = θ - k

/-- A target `1/4` above a row that is lower than the leader is at least `3/4` below the leader. -/
theorem Fits.low {θ : ℝ} {c : ℕ} (H : Fits h θ) (c1 : 1 ≤ c) (hT : θ - c < h) : θ - c + 1 / 4 ≤ h - 3 / 4 := by
  have c1' : (1 : ℝ) ≤ c := by exact_mod_cast c1
  rcases H with H | ⟨k, H⟩
  · linarith
  · have : k < c := by
      have : (k : ℝ) < c := by linarith
      exact_mod_cast this
    have : (k : ℝ) + 1 ≤ c := by exact_mod_cast this
    linarith

/-- No level that fits to `h` is in the window below `h - 1/4 + c`. -/
theorem Fits.gap {θ : ℝ} {c : ℕ} (H : Fits h θ) (h2 : θ ≤ h - 1 / 4 + c) : θ ≤ h - 1 / 4 + c - 1 / 4 := by
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rcases H with H | ⟨k, H⟩
  · linarith
  · rcases Nat.lt_or_ge k c with e | e
    · have : (k : ℝ) + 1 ≤ c := by exact_mod_cast e
      linarith
    · have : (c : ℝ) ≤ k := by exact_mod_cast e
      linarith

/-! ### Both leaders of one rank, and a follower has a higher one -/

/-- Some follower is at least `1/4` below `h`, with its target. -/
def Deep4 (F : ι → Prop) (h : ℝ) (x y : ι → ℝ) : Prop := ∃ g, F g ∧ x g ≤ h - 1 / 4 ∧ y g ≤ h - 1 / 4

/-- **First case**: a rising *Look* of the low follower shows another one that is a row lower. -/
theorem first_step {L : ℕ} (hL : ∀ i, F i → lo i = L ∧ la i = L) (hm : ∀ g, ∃ m, F m ∧ m ≠ g ∧ L < ρ m)
    (H : Ev F ρ lo la K x y x' y') (hs : ∀ j, F j → y j ≤ x j + 1 / 2) (D : Deep4 F h x y) : Deep4 F h x' y' := by
  obtain ⟨g, hg, h1, h2⟩ := D
  rcases H with H | ⟨i, hi, hid, hx, hy, H⟩
  · obtain ⟨m, e⟩ := H g hg
    exact ⟨g, hg, m.1 _ h1 h2, by rw [e]; exact h2⟩
  by_cases hig : g = i
  swap
  · exact ⟨g, hg, by rw [hx g hg]; exact h1, by rw [hy g hg hig]; exact h2⟩
  subst hig
  rcases H with H | ⟨θ, c, a1, a2, a3⟩
  · exact ⟨g, hg, by rw [hx g hg]; exact h1, by linarith⟩
  obtain ⟨m, hm, hmg, hr⟩ := hm g
  have hc : c = L := by
    rcases a3 with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e, (hL g hg).1]
    · rw [e, (hL g hg).2]
  have e : x m + ρ m = θ := (a2 m hm hmg).resolve_right fun h => by omega
  have hr' : (c : ℝ) + 1 ≤ ρ m := by rw [hc]; exact_mod_cast hr
  have := hs m hm
  exact ⟨m, hm, by rw [hx m hm]; linarith, by rw [hy m hm hmg]; linarith⟩

/-! ### Both leaders of the highest rank -/

/-- Place and target of `j` are at most at the level `B`. -/
def Pin (ρ : ι → ℕ) (B : ℝ) (x y : ι → ℝ) (j : ι) : Prop := x j + ρ j ≤ B ∧ y j + ρ j ≤ B

theorem Pin.mid {j : ι} (H : Pin ρ B x y j) (m : SevenManyLooks.Mid (x j) (y j) (x' j)) (e : y' j = y j) : Pin ρ B x' y' j :=
  ⟨by linarith [m.1 (B - ρ j) (by linarith [H.1]) (by linarith [H.2])], by rw [e]; exact H.2⟩

/-- The followers of a rank below `L` are at most `1/2` above the level `B`, and one of them besides `g` is not above it. -/
def Capped (F : ι → Prop) (ρ : ι → ℕ) (L : ℕ) (B : ℝ) (g : ι) (x y : ι → ℝ) : Prop :=
  (∀ a, F a → ρ a < L → Pin ρ (B + 1 / 2) x y a) ∧ ∃ a, F a ∧ a ≠ g ∧ ρ a < L ∧ Pin ρ B x y a

/-- Of two followers of ranks below `L` with higher targets, one has its target not above the level of the other. -/
def Apart (F : ι → Prop) (ρ : ι → ℕ) (L : ℕ) (x y : ι → ℝ) : Prop := ∀ a b, F a → F b → a ≠ b → ρ a < L → ρ b < L →
  x a < y a → x b < y b → y a + ρ a ≤ x b + ρ b ∨ y b + ρ b ≤ x a + ρ a

variable {L : ℕ}

/-- **The team in the second case**: both leaders have the rank `L`, and there are enough followers of smaller ranks. -/
structure Top (F : ι → Prop) (ρ lo la : ι → ℕ) (L : ℕ) : Prop where
  pos : 1 ≤ L
  lead : ∀ i, F i → lo i = L ∧ la i = L
  le : ∀ i, F i → ρ i ≤ L
  one : ∀ g, ∃ a, F a ∧ a ≠ g ∧ ρ a < L
  two : ∀ g, (∃ a b, F a ∧ F b ∧ a ≠ b ∧ a ≠ g ∧ b ≠ g ∧ ρ a < L ∧ ρ b < L) ∨ ∀ i, ∃ b, F b ∧ b ≠ i ∧ ρ b = L

/-- A rising *Look* in the second case. -/
theorem Top.rise (C : Top F ρ lo la L) (hi : F i) (H : Rise F ρ lo la K x i z) : ∃ θ : ℝ, θ - L - 1 / 4 ≤ x i ∧
    (∀ a, F a → a ≠ i → ρ a < L → x a + ρ a = θ) ∧ z ≤ θ - L + 1 / 4 ∧
    (z ≤ θ - L ∨ (K θ ∧ (θ - L ≤ x i ∨ ∀ j, F j → j ≠ i → ρ j ≠ L))) := by
  obtain ⟨θ, c, a1, a2, a3⟩ := H
  have hc : c = L := by
    rcases a3 with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e, (C.lead i hi).1]
    · rw [e, (C.lead i hi).2]
  subst hc
  refine ⟨θ, a1, fun a ha hai hr => (a2 a ha hai).resolve_right fun h => by omega, ?_, ?_⟩
  · rcases a3 with ⟨-, h⟩ | ⟨-, h, -⟩ <;> linarith
  · rcases a3 with ⟨-, h⟩ | ⟨-, -, h, h' | ⟨-, h'⟩⟩
    · exact .inl h
    · exact .inr ⟨h, .inl h'⟩
    · exact .inr ⟨h, .inr h'⟩

theorem cast_lt {a b : ℕ} (h : a < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast h

/-- If two followers can have the last colour, no target is more than `1/4` above the place. -/
theorem Top.short_step (C : Top F ρ lo la L) (hb : ∀ i, ∃ b, F b ∧ b ≠ i ∧ ρ b = L) (H : Ev F ρ lo la K x y x' y')
    (hs : ∀ j, F j → y j ≤ x j + 1 / 4) : ∀ j, F j → y' j ≤ x' j + 1 / 4 := by
  intro j hj
  rcases H with H | ⟨i, -, hi, hx, hy, H⟩
  · obtain ⟨m, e⟩ := H j hj
    rw [e]
    linarith [m.2 (y j - 1 / 4) (by linarith [hs j hj]) (by linarith)]
  · by_cases hji : j = i
    · subst hji
      rw [hx j hj]
      rcases H with H | H
      · linarith
      · obtain ⟨θ, a1, -, a3, a4 | ⟨-, a4 | a4⟩⟩ := C.rise hj H
        · linarith
        · linarith
        · obtain ⟨b, hb1, hb2, hb3⟩ := hb j
          exact absurd hb3 (a4 b hb1 hb2)
    · rw [hx j hj, hy j hj hji]; exact hs j hj

theorem Capped.step (C : Top F ρ lo la L) (H : Ev F ρ lo la K x y x' y') (D : Capped F ρ L B g x y) :
    Capped F ρ L B g x' y' := by
  have key : ∀ E, B ≤ E → ∀ a, F a → ρ a < L → Pin ρ E x y a → Pin ρ E x' y' a := by
    intro E hE a ha hr P
    rcases H with H | ⟨i, hi, hid, hx, hy, H⟩
    · exact P.mid (H a ha).1 (H a ha).2
    by_cases hai : a = i
    swap
    · unfold Pin; rw [hx a ha, hy a ha hai]; exact P
    subst hai
    refine ⟨by rw [hx a ha]; exact P.1, ?_⟩
    rcases H with H | H
    · linarith [P.1]
    · obtain ⟨θ, -, a2, a3, -⟩ := C.rise hi H
      obtain ⟨b, hb, hba, hbr⟩ := C.one a
      have := cast_lt hr
      linarith [a2 b hb hba hbr, (D.1 b hb hbr).1]
  obtain ⟨D1, a, ha, hag, hr, P⟩ := D
  exact ⟨fun a ha hr => key _ (by linarith) a ha hr (D1 a ha hr), a, ha, hag, hr, key _ le_rfl a ha hr P⟩

/-- **After a rising *Look* of `g`** at the level `θ` the state is capped at every level from `θ + 1/4` on. -/
theorem Capped.make (C : Top F ρ lo la L) (hg : F g) (hs : ∀ j, F j → y j ≤ x j + 1 / 2)
    (hq : (∀ i, ∃ b, F b ∧ b ≠ i ∧ ρ b = L) → ∀ j, F j → y j ≤ x j + 1 / 4) (hA : Apart F ρ L x y) {θ : ℝ}
    (hθ : ∀ a, F a → a ≠ g → ρ a < L → x a + ρ a = θ) (hz : y' g ≤ θ - L + 1 / 4) (hu : x g < y' g)
    (hx : ∀ j, F j → x' j = x j) (hy : ∀ j, F j → j ≠ g → y' j = y j) (hB : θ + 1 / 4 ≤ B) : Capped F ρ L B g x' y' := by
  have pin : ∀ a, F a → a ≠ g → ρ a < L → y a + ρ a ≤ B → Pin ρ B x' y' a := fun a ha hag hr h =>
    ⟨by rw [hx a ha]; linarith [hθ a ha hag hr], by rw [hy a ha hag]; exact h⟩
  refine ⟨fun a ha hr => ?_, ?_⟩
  · by_cases hag : a = g
    · subst hag
      have := cast_lt hr
      exact ⟨by rw [hx a ha]; linarith, by linarith⟩
    · exact ⟨by rw [hx a ha]; linarith [hθ a ha hag hr], by rw [hy a ha hag]; linarith [hθ a ha hag hr, hs a ha]⟩
  · rcases C.two g with ⟨a, b, ha, hb, hab, hag, hbg, ra, rb⟩ | hb
    · have ea := hθ a ha hag ra
      have eb := hθ b hb hbg rb
      by_cases h1 : x a < y a
      · by_cases h2 : x b < y b
        · rcases hA a b ha hb hab ra rb h1 h2 with h | h
          · exact ⟨a, ha, hag, ra, pin a ha hag ra (by linarith)⟩
          · exact ⟨b, hb, hbg, rb, pin b hb hbg rb (by linarith)⟩
        · exact ⟨b, hb, hbg, rb, pin b hb hbg rb (by linarith)⟩
      · exact ⟨a, ha, hag, ra, pin a ha hag ra (by linarith)⟩
    · obtain ⟨a, ha, hag, ra⟩ := C.one g
      exact ⟨a, ha, hag, ra, pin a ha hag ra (by linarith [hθ a ha hag ra, hq hb a ha])⟩

/-- **What holds from the start of a run in the second case**, also at every time at which no follower has a higher target. -/
structure Old2 (F : ι → Prop) (ρ : ι → ℕ) (L : ℕ) (x y : ι → ℝ) : Prop where
  half : ∀ j, F j → y j ≤ x j + 1 / 2
  quarter : (∀ i, ∃ b, F b ∧ b ≠ i ∧ ρ b = L) → ∀ j, F j → y j ≤ x j + 1 / 4
  apart : Apart F ρ L x y
  cap : ∀ g, F g → x g < y g → ∀ B, x g + 1 / 2 + L ≤ B → Capped F ρ L B g x y

theorem Old2.start (h : ∀ j, F j → y j ≤ x j) : Old2 F ρ L x y :=
  ⟨fun j hj => by linarith [h j hj], fun _ j hj => by linarith [h j hj], fun a _ ha _ _ _ _ h1 => absurd h1 (not_lt.2 (h a ha)),
    fun g hg h1 => absurd h1 (not_lt.2 (h g hg))⟩

theorem Old2.step (C : Top F ρ lo la L) (H : Ev F ρ lo la K x y x' y') (O : Old2 F ρ L x y) : Old2 F ρ L x' y' := by
  refine ⟨half_step H O.half, fun hb => C.short_step hb H (O.quarter hb), ?_, ?_⟩
  · intro a b ha hb hab ra rb h1 h2
    rcases H with H | ⟨i, hi, hid, hx, hy, H⟩
    · obtain ⟨ma, ea⟩ := H a ha
      obtain ⟨mb, eb⟩ := H b hb
      rw [ea] at h1 ⊢
      rw [eb] at h2 ⊢
      obtain ⟨u1, u2⟩ := mid_up ma h1
      obtain ⟨v1, v2⟩ := mid_up mb h2
      rcases O.apart a b ha hb hab ra rb u1 v1 with h | h
      · left; linarith
      · right; linarith
    · rw [hx a ha] at h1 ⊢
      rw [hx b hb] at h2 ⊢
      by_cases hai : a = i
      · subst hai
        rcases H with H | H
        · exact absurd h1 (not_lt.2 H)
        obtain ⟨θ, -, a2, a3, -⟩ := C.rise hi H
        have := cast_lt ra
        left; linarith [a2 b hb hab.symm rb]
      by_cases hbi : b = i
      · subst hbi
        rcases H with H | H
        · exact absurd h2 (not_lt.2 H)
        obtain ⟨θ, -, a2, a3, -⟩ := C.rise hi H
        have := cast_lt rb
        right; linarith [a2 a ha hab ra]
      rw [hy a ha hai] at h1 ⊢
      rw [hy b hb hbi] at h2 ⊢
      exact O.apart a b ha hb hab ra rb h1 h2
  · intro g hg h1 B hB
    rcases id H with E | ⟨i, hi, hid, hx, hy, E⟩
    · obtain ⟨m, e⟩ := E g hg
      rw [e] at h1
      obtain ⟨u1, u2⟩ := mid_up m h1
      exact (O.cap g hg u1 B (by linarith)).step C H
    · rw [hx g hg] at h1 hB
      by_cases hgi : g = i
      · subst hgi
        rcases E with E | E
        · exact absurd h1 (not_lt.2 E)
        obtain ⟨θ, a1, a2, a3, -⟩ := C.rise hi E
        exact Capped.make C hg O.half O.quarter O.apart a2 a3 h1 hx hy (by linarith)
      · rw [hy g hg hgi] at h1
        exact (O.cap g hg h1 B hB).step C H

/-- The states of the low follower in the second case, under a leader at the height `h`. -/
def Low2 (F : ι → Prop) (ρ : ι → ℕ) (L : ℕ) (h : ℝ) (x y : ι → ℝ) : Prop := ∃ g, F g ∧
  ((x g ≤ h - 3 / 4 ∧ y g ≤ h - 3 / 4) ∨ ((x g ≤ h - 1 / 4 ∧ y g ≤ h - 1 / 4) ∧ Capped F ρ L (h - 1 / 4 + L) g x y))

theorem Low2.deep (D : Low2 F ρ L h x y) : Deep4 F h x y := by
  obtain ⟨g, hg, ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩⟩ := D
  · exact ⟨g, hg, by linarith, by linarith⟩
  · exact ⟨g, hg, h1, h2⟩

theorem Low2.start (O : Old2 F ρ L x y) (hg : F g) (hl : x g < h - 3 / 4) : Low2 F ρ L h x y := by
  refine ⟨g, hg, ?_⟩
  by_cases h1 : x g < y g
  · exact .inr ⟨⟨by linarith, by linarith [O.half g hg]⟩, O.cap g hg h1 _ (by linarith)⟩
  · exact .inl ⟨hl.le, by linarith⟩

/-- **Second case**: the low follower stays low. -/
theorem Low2.step (C : Top F ρ lo la L) (hK : ∀ θ, K θ → Fits h θ) (H : Ev F ρ lo la K x y x' y') (O : Old2 F ρ L x y)
    (D : Low2 F ρ L h x y) : Low2 F ρ L h x' y' := by
  obtain ⟨g, hg, D⟩ := D
  refine ⟨g, hg, ?_⟩
  rcases id H with E | ⟨i, hi, hid, hx, hy, E⟩
  · obtain ⟨m, e⟩ := E g hg
    rw [e]
    exact D.imp (fun ⟨h1, h2⟩ => ⟨m.1 _ h1 h2, h2⟩) fun ⟨⟨h1, h2⟩, c⟩ => ⟨⟨m.1 _ h1 h2, h2⟩, c.step C H⟩
  rw [hx g hg]
  by_cases hgi : g = i
  swap
  · rw [hy g hg hgi]
    exact D.imp id fun ⟨h1, c⟩ => ⟨h1, c.step C H⟩
  subst hgi
  by_cases hu : x g < y' g
  swap
  · exact D.imp (fun ⟨h1, _⟩ => ⟨h1, by linarith⟩) fun ⟨⟨h1, _⟩, c⟩ => ⟨⟨h1, by linarith⟩, c.step C H⟩
  rcases E with E | E
  · exact absurd hu (not_lt.2 E)
  obtain ⟨θ, a1, a2, a3, a4⟩ := C.rise hi E
  rcases D with ⟨h1, -⟩ | ⟨⟨h1, -⟩, c⟩
  · refine .inr ⟨⟨by linarith, ?_⟩, Capped.make C hg O.half O.quarter O.apart a2 a3 hu hx hy (by linarith)⟩
    linarith
  · refine .inr ⟨⟨h1, ?_⟩, c.step C H⟩
    obtain ⟨-, a, ha, hag, hr, P⟩ := c
    have hT : θ - L ≤ h - 1 / 4 := by linarith [P.1, a2 a ha hag hr]
    rcases a4 with a4 | ⟨a4, -⟩
    · linarith
    · linarith [(hK θ a4).low C.pos (by linarith)]

/-! ### Leaders of different ranks -/

/-- **The team in the third case**: the two leaders have different ranks, and there are at least four followers. -/
structure Mixed (F : ι → Prop) (lo la : ι → ℕ) : Prop where
  ne : ∀ i, F i → lo i ≠ la i
  pos : ∀ i, F i → 1 ≤ lo i ∧ 1 ≤ la i
  more : ∀ a b c, ∃ j, F j ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c

/-- A rising *Look* in the third case: all others are at the level `θ`. -/
theorem Mixed.rise (C : Mixed F lo la) (hi : F i) (H : Rise F ρ lo la K x i z) : ∃ θ : ℝ,
    (∀ j, F j → j ≠ i → x j + ρ j = θ) ∧
    ((θ - lo i - 1 / 4 ≤ x i ∧ z ≤ θ - lo i) ∨ (θ - la i ≤ x i ∧ z ≤ θ - la i + 1 / 4 ∧ K θ)) := by
  obtain ⟨θ, c, a1, a2, a3⟩ := H
  have ne := C.ne i hi
  refine ⟨θ, fun j hj hji => (a2 j hj hji).resolve_right fun h => ne (h.2.1.trans h.2.2.symm), ?_⟩
  rcases a3 with ⟨rfl, h⟩ | ⟨rfl, h, h', h'' | ⟨h'', -⟩⟩
  · exact .inl ⟨a1, h⟩
  · exact .inr ⟨h'', h, h'⟩
  · exact absurd h'' ne

theorem Mixed.short_step (C : Mixed F lo la) (H : Ev F ρ lo la K x y x' y')
    (hs : ∀ j, F j → y j ≤ x j + 1 / 4) : ∀ j, F j → y' j ≤ x' j + 1 / 4 := by
  intro j hj
  rcases H with H | ⟨i, -, hi, hx, hy, H⟩
  · obtain ⟨m, e⟩ := H j hj
    rw [e]
    linarith [m.2 (y j - 1 / 4) (by linarith [hs j hj]) (by linarith)]
  · by_cases hji : j = i
    · subst hji
      rw [hx j hj]
      rcases H with H | H
      · linarith
      · obtain ⟨θ, -, ⟨a1, a2⟩ | ⟨a1, a2, -⟩⟩ := C.rise hj H <;> linarith
    · rw [hx j hj, hy j hj hji]; exact hs j hj

/-- `j` is not on its way up through the level `B`. -/
def NotUp (ρ : ι → ℕ) (B : ℝ) (x y : ι → ℝ) (j : ι) : Prop := x j + ρ j ≤ B → y j + ρ j ≤ B

theorem Pin.notUp {j : ι} (H : Pin ρ B x y j) : NotUp ρ B x y j := fun _ => H.2

theorem NotUp.mid {j : ι} (H : NotUp ρ B x y j) (m : SevenManyLooks.Mid (x j) (y j) (x' j)) (e : y' j = y j) : NotUp ρ B x' y' j := by
  intro h
  rw [e]
  by_contra hc
  have h1 : y' j + ρ j > B := by rw [e]; exact not_le.1 hc
  have h2 : ¬ x j + ρ j ≤ B := fun h2 => hc (H h2)
  rw [not_le] at hc h2
  rcases le_total (x j) (y j) with h3 | h3
  · linarith [m.2 (x j) le_rfl h3]
  · linarith [m.2 (y j) h3 le_rfl]

/-- A target on the row of the own leader, read at a level just below `B`, is not on its way up through `B`: the rank of the
robot is at most that of the leader, or the robot is a whole row higher. -/
theorem notUp_own {θ : ℝ} (h1 : θ - lo i - 1 / 4 ≤ x i) (h2 : y i ≤ θ - lo i) (h3 : θ ≤ B) (h4 : B - 1 / 4 < θ) :
    NotUp ρ B x y i := by
  intro h
  rcases Nat.lt_or_ge (lo i) (ρ i) with e | e
  · have := cast_lt e
    linarith
  · have : (ρ i : ℝ) ≤ lo i := by exact_mod_cast e
    linarith

/-- Besides `g`, at most one follower is on its way up through `B`. -/
def OneUp (F : ι → Prop) (ρ : ι → ℕ) (B : ℝ) (g : ι) (x y : ι → ℝ) : Prop :=
  ∃ k, ∀ j, F j → j ≠ g → j ≠ k → NotUp ρ B x y j

/-- **What holds from the start of a run in the third case**. -/
structure Old3 (F : ι → Prop) (ρ lo : ι → ℕ) (x y : ι → ℝ) : Prop where
  quarter : ∀ j, F j → y j ≤ x j + 1 / 4
  one : ∀ g, F g → x g < y g → ∀ B, x g + 1 / 2 + lo g < B → B < y g + 1 / 2 + lo g → OneUp F ρ B g x y

theorem Old3.start (h : ∀ j, F j → y j ≤ x j) : Old3 F ρ lo x y :=
  ⟨fun j hj => by linarith [h j hj], fun g hg h1 => absurd h1 (not_lt.2 (h g hg))⟩

theorem Old3.step (C : Mixed F lo la) (H : Ev F ρ lo la K x y x' y') (O : Old3 F ρ lo x y) : Old3 F ρ lo x' y' := by
  refine ⟨C.short_step H O.quarter, ?_⟩
  intro g hg h1 B hB hB'
  rcases H with H | ⟨i, hi, hid, hx, hy, H⟩
  · obtain ⟨m, e⟩ := H g hg
    rw [e] at h1 hB'
    obtain ⟨u1, u2⟩ := mid_up m h1
    obtain ⟨k, hk⟩ := O.one g hg u1 B (by linarith) hB'
    exact ⟨k, fun j hj a b => (hk j hj a b).mid (H j hj).1 (H j hj).2⟩
  rw [hx g hg] at h1 hB
  have same : ∀ j, F j → j ≠ i → NotUp ρ B x y j → NotUp ρ B x' y' j := fun j hj hji h => by
    unfold NotUp; rw [hx j hj, hy j hj hji]; exact h
  by_cases hgi : g = i
  · -- `g` itself has looked: nobody else is on its way up through `B`
    subst hgi
    rcases H with H | H
    · exact absurd h1 (not_lt.2 H)
    obtain ⟨θ, a1, a2⟩ := C.rise hi H
    refine ⟨g, fun j hj hjg _ => same j hj hjg fun h => ?_⟩
    have e := a1 j hj hjg
    have q := O.quarter j hj
    rcases a2 with ⟨a2, a3⟩ | ⟨a2, a3, -⟩
    · linarith
    · rcases Nat.lt_or_gt_of_ne (C.ne g hi) with n | n
      · have := cast_lt n; linarith
      · have := cast_lt n; linarith
  · rw [hy g hg hgi] at h1 hB'
    obtain ⟨k, hk⟩ := O.one g hg h1 B hB hB'
    rcases H with H | H
    · refine ⟨k, fun j hj a b => ?_⟩
      by_cases hji : j = i
      · subst hji
        intro h; rw [hx j hj] at h; linarith
      · exact same j hj hji (hk j hj a b)
    · obtain ⟨θ, a1, -⟩ := C.rise hi H
      refine ⟨i, fun j hj hjg hji => same j hj hji fun h => ?_⟩
      have e := a1 j hj hji
      have eg := a1 g hg hgi
      have q := O.quarter j hj
      have qg := O.quarter g hg
      by_contra hc
      rcases Nat.lt_or_ge (lo g) (ρ g) with n | n
      · have := cast_lt n; linarith
      · have : (ρ g : ℝ) ≤ lo g := by exact_mod_cast n
        linarith

/-- At most two followers are above `B` with place or target, and at most one of them is on its way up through `B`. -/
def TwoAt (F : ι → Prop) (ρ : ι → ℕ) (B : ℝ) (x y : ι → ℝ) : Prop :=
  ∃ k k', (∀ j, F j → j ≠ k → j ≠ k' → Pin ρ B x y j) ∧ F k' ∧ NotUp ρ B x y k'

/-- The states of the low follower in the third case, under a leader at the height `h`. -/
def Low3 (F : ι → Prop) (ρ lo : ι → ℕ) (h : ℝ) (x y : ι → ℝ) : Prop := ∃ g, F g ∧
  ((x g ≤ h - 3 / 4 ∧ y g ≤ h - 3 / 4) ∨ ((x g ≤ h - 1 / 2 ∧ y g ≤ h - 1 / 2) ∧ OneUp F ρ (h - 1 / 4 + lo g) g x y) ∨
    ((x g ≤ h - 1 / 4 ∧ y g ≤ h - 1 / 4) ∧ TwoAt F ρ (h - 1 / 4 + lo g) x y))

theorem Low3.deep (D : Low3 F ρ lo h x y) : Deep4 F h x y := by
  obtain ⟨g, hg, ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩⟩ := D
  · exact ⟨g, hg, by linarith, by linarith⟩
  · exact ⟨g, hg, by linarith, by linarith⟩
  · exact ⟨g, hg, h1, h2⟩

theorem Low3.start (O : Old3 F ρ lo x y) (hg : F g) (hl : x g < h - 3 / 4) : Low3 F ρ lo h x y := by
  refine ⟨g, hg, ?_⟩
  by_cases h1 : y g ≤ h - 3 / 4
  · exact .inl ⟨hl.le, h1⟩
  · rw [not_le] at h1
    exact .inr (.inl ⟨⟨by linarith, by linarith [O.quarter g hg]⟩, O.one g hg (by linarith) _ (by linarith) (by linarith)⟩)

/-- **At most one follower on its way up**: no *Look* adds another one, since no level that fits to `h` is just below `B`. -/
theorem OneUp.step (C : Mixed F lo la) (hK : ∀ θ, K θ → Fits h θ) (H : Ev F ρ lo la K x y x' y')
    (O : Old3 F ρ lo x y) {c : ℕ} (D : OneUp F ρ (h - 1 / 4 + c) g x y) : OneUp F ρ (h - 1 / 4 + c) g x' y' := by
  obtain ⟨k, hk⟩ := D
  rcases H with H | ⟨i, hi, hid, hx, hy, H⟩
  · exact ⟨k, fun j hj a b => (hk j hj a b).mid (H j hj).1 (H j hj).2⟩
  have same : ∀ j, F j → j ≠ i → NotUp ρ (h - 1 / 4 + c) x y j → NotUp ρ (h - 1 / 4 + c) x' y' j := fun j hj hji h => by
    unfold NotUp; rw [hx j hj, hy j hj hji]; exact h
  rcases H with H | H
  · refine ⟨k, fun j hj a b => ?_⟩
    by_cases hji : j = i
    · subst hji
      intro h; rw [hx j hj] at h; linarith
    · exact same j hj hji (hk j hj a b)
  by_cases hki : F k ∧ k ≠ i ∧ ¬ NotUp ρ (h - 1 / 4 + c) x y k
  swap
  · refine ⟨i, fun j hj hjg hji => same j hj hji ?_⟩
    by_cases hjk : j = k
    · subst hjk
      by_contra hn
      exact hki ⟨hj, hji, hn⟩
    · exact hk j hj hjg hjk
  obtain ⟨hkF, hki, hn⟩ := hki
  unfold NotUp at hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨θ, a1, a2⟩ := C.rise hi H
  have e := a1 k hkF hki
  have q := O.quarter k hkF
  refine ⟨k, fun j hj hjg hjk => ?_⟩
  by_cases hji : j = i
  swap
  · exact same j hj hji (hk j hj hjg hjk)
  subst hji
  rcases a2 with ⟨a2, a3⟩ | ⟨-, -, a4⟩
  · exact notUp_own (lo := lo) (θ := θ) (by rw [hx j hj]; exact a2) a3 (by linarith) (by linarith)
  · linarith [(hK θ a4).gap (c := c) (by linarith)]

theorem TwoAt.level (C : Mixed F lo la) (D : TwoAt F ρ B x y) {θ : ℝ} (h : ∀ j, F j → j ≠ i → x j + ρ j = θ) : θ ≤ B := by
  obtain ⟨k, k', h1, -⟩ := D
  obtain ⟨j, hj, a, b, c⟩ := C.more i k k'
  linarith [h j hj a, (h1 j hj b c).1]

/-- After a rising *Look* at a level not above `B`, with at most one other follower on its way up through `B`. -/
theorem TwoAt.make (C : Mixed F lo la) (hK : ∀ θ, K θ → Fits h θ) (hs : ∀ j, F j → y j ≤ x j + 1 / 4) {c : ℕ} {θ : ℝ} (hi : F i)
    (hx : ∀ j, F j → x' j = x j) (hy : ∀ j, F j → j ≠ i → y' j = y j) (a1 : ∀ j, F j → j ≠ i → x j + ρ j = θ)
    (a2 : (θ - lo i - 1 / 4 ≤ x i ∧ y' i ≤ θ - lo i) ∨ (θ - la i ≤ x i ∧ y' i ≤ θ - la i + 1 / 4 ∧ K θ))
    (hθ : θ ≤ h - 1 / 4 + c) (h1 : OneUp F ρ (h - 1 / 4 + c) i x y) : TwoAt F ρ (h - 1 / 4 + c) x' y' := by
  have pin : ∀ j, F j → j ≠ i → NotUp ρ (h - 1 / 4 + c) x y j → Pin ρ (h - 1 / 4 + c) x' y' j := fun j hj hji hn => by
    have e := a1 j hj hji
    exact ⟨by rw [hx j hj]; linarith, by rw [hy j hj hji]; exact hn (by linarith)⟩
  obtain ⟨k, hk⟩ := h1
  by_cases hki : F k ∧ k ≠ i ∧ ¬ NotUp ρ (h - 1 / 4 + c) x y k
  · obtain ⟨hkF, hki, hn⟩ := hki
    unfold NotUp at hn
    push Not at hn
    have e := a1 k hkF hki
    have q := hs k hkF
    refine ⟨k, i, fun j hj hjk hji => pin j hj hji (hk j hj hji hjk), hi, ?_⟩
    rcases a2 with ⟨a2, a3⟩ | ⟨-, -, a4⟩
    · exact notUp_own (lo := lo) (θ := θ) (by rw [hx i hi]; exact a2) a3 hθ (by linarith [hn.2])
    · linarith [(hK θ a4).gap (c := c) hθ, hn.2]
  · have all : ∀ j, F j → j ≠ i → Pin ρ (h - 1 / 4 + c) x' y' j := fun j hj hji => by
      refine pin j hj hji ?_
      by_cases hjk : j = k
      · subst hjk
        by_contra hn
        exact hki ⟨hj, hji, hn⟩
      · exact hk j hj hji hjk
    obtain ⟨j, hj, hji, -, -⟩ := C.more i i i
    exact ⟨i, j, fun j hj hji _ => all j hj hji, hj, (all j hj hji).notUp⟩

theorem TwoAt.step (C : Mixed F lo la) (hK : ∀ θ, K θ → Fits h θ) (H : Ev F ρ lo la K x y x' y')
    (O : Old3 F ρ lo x y) {c : ℕ} (D : TwoAt F ρ (h - 1 / 4 + c) x y) : TwoAt F ρ (h - 1 / 4 + c) x' y' := by
  rcases H with H | ⟨i, hi, hid, hx, hy, H⟩
  · obtain ⟨k, k', h1, h2, h3⟩ := D
    exact ⟨k, k', fun j hj a b => (h1 j hj a b).mid (H j hj).1 (H j hj).2, h2, h3.mid (H k' h2).1 (H k' h2).2⟩
  rcases H with H | H
  · obtain ⟨k, k', h1, h2, h3⟩ := D
    refine ⟨k, k', fun j hj a b => ?_, h2, fun h => ?_⟩
    · obtain ⟨p1, p2⟩ := h1 j hj a b
      refine ⟨by rw [hx j hj]; exact p1, ?_⟩
      by_cases hji : j = i
      · subst hji; linarith
      · rw [hy j hj hji]; exact p2
    · rw [hx k' h2] at h
      by_cases hji : k' = i
      · subst hji; linarith
      · rw [hy k' h2 hji]; exact h3 h
  · obtain ⟨θ, a1, a2⟩ := C.rise hi H
    have hθ := D.level C a1
    obtain ⟨k, k', h1, h2, h3⟩ := D
    refine TwoAt.make C hK O.quarter hi hx hy a1 a2 hθ ⟨k, fun j hj _ hjk => ?_⟩
    by_cases hjk' : j = k'
    · subst hjk'; exact h3
    · exact (h1 j hj hjk hjk').notUp

/-- **Third case**: the low follower stays low. -/
theorem Low3.step (C : Mixed F lo la) (hK : ∀ θ, K θ → Fits h θ) (H : Ev F ρ lo la K x y x' y') (O : Old3 F ρ lo x y)
    (D : Low3 F ρ lo h x y) : Low3 F ρ lo h x' y' := by
  obtain ⟨g, hg, D⟩ := D
  refine ⟨g, hg, ?_⟩
  rcases id H with E | ⟨i, hi, hid, hx, hy, E⟩
  · obtain ⟨m, e⟩ := E g hg
    rw [e]
    exact D.imp (fun ⟨h1, h2⟩ => ⟨m.1 _ h1 h2, h2⟩) (Or.imp (fun ⟨⟨h1, h2⟩, c⟩ => ⟨⟨m.1 _ h1 h2, h2⟩, c.step C hK H O⟩)
      fun ⟨⟨h1, h2⟩, c⟩ => ⟨⟨m.1 _ h1 h2, h2⟩, c.step C hK H O⟩)
  rw [hx g hg]
  by_cases hgi : g = i
  swap
  · rw [hy g hg hgi]
    exact D.imp id (Or.imp (fun ⟨h1, c⟩ => ⟨h1, c.step C hK H O⟩) fun ⟨h1, c⟩ => ⟨h1, c.step C hK H O⟩)
  subst hgi
  by_cases hu : x g < y' g
  swap
  · exact D.imp (fun ⟨h1, _⟩ => ⟨h1, by linarith⟩) (Or.imp (fun ⟨⟨h1, _⟩, c⟩ => ⟨⟨h1, by linarith⟩, c.step C hK H O⟩)
      fun ⟨⟨h1, _⟩, c⟩ => ⟨⟨h1, by linarith⟩, c.step C hK H O⟩)
  rcases E with E | E
  · exact absurd hu (not_lt.2 E)
  obtain ⟨θ, a1, a2⟩ := C.rise hi E
  obtain ⟨-, p2⟩ := C.pos g hg
  have q := O.quarter
  rcases D with ⟨h1, -⟩ | ⟨⟨h1, -⟩, c⟩ | ⟨⟨h1, -⟩, c⟩
  · rcases id a2 with ⟨a3, a4⟩ | ⟨a3, a4, a5⟩
    · refine .inr (.inr ⟨⟨by linarith, by linarith⟩, TwoAt.make C hK q hi hx hy a1 a2 (by linarith) ⟨g, fun j hj hjg _ _ => ?_⟩⟩)
      linarith [a1 j hj hjg, q j hj]
    · exact .inl ⟨h1, by linarith [(hK θ a5).low p2 (by linarith)]⟩
  · rcases id a2 with ⟨a3, a4⟩ | ⟨a3, a4, a5⟩
    · exact .inr (.inr ⟨⟨by linarith, by linarith⟩, TwoAt.make C hK q hi hx hy a1 a2 (by linarith) c⟩)
    · exact .inr (.inl ⟨⟨h1, by linarith [(hK θ a5).low p2 (by linarith)]⟩, c.step C hK H O⟩)
  · have hθ := c.level C a1
    refine .inr (.inr ⟨⟨h1, ?_⟩, c.step C hK H O⟩)
    rcases a2 with ⟨a3, a4⟩ | ⟨a3, a4, a5⟩
    · linarith
    · linarith [(hK θ a5).low p2 (by linarith)]

end heights

/-! ## One *Look*, for even `n` -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {z : ℝ × ℝ} {b : ℝ}

/-- `j` is a follower: it is not in an end column (folded). -/
def Fol (e : Fin n ≃ Fin n) (j : Fin n) : Prop := (e j : ℕ) ≠ 0 ∧ (e j : ℕ) + 1 ≠ n

/-- The rank of the leader of the base `-half n`. -/
def west (hn : 5 ≤ n) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) : ℕ := rk (palette col) (col (e.symm ⟨0, by omega⟩))

/-- The rank of the leader of the base `half n`. -/
def east (hn : 5 ≤ n) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) : ℕ := rk (palette col) (col (e.symm ⟨n - 1, by omega⟩))

/-- The rank of the leader of the half of `i`. -/
def ownRk (hn : 5 ≤ n) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (i : Fin n) : ℕ :=
  if 2 * (e i : ℕ) < n then west hn col e else east hn col e

/-- The rank of the leader of the other half. -/
def farRk (hn : 5 ≤ n) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (i : Fin n) : ℕ :=
  if 2 * (e i : ℕ) < n then east hn col e else west hn col e

theorem base_ends (ho : ¬ Odd n) (k : ℕ) : Base n ((k : ℝ) - half n) ↔ k = 0 ∨ k + 1 = n := by
  rw [base_even ho]
  unfold half
  constructor
  · rintro (h | h)
    · right
      have : (k : ℝ) + 1 = n := by linarith
      exact_mod_cast this
    · left
      have : (k : ℝ) = 0 := by linarith
      exact_mod_cast this
  · rintro (h | h)
    · right; rw [h]; push_cast; ring
    · left
      have : (k : ℝ) + 1 = n := by exact_mod_cast h
      linarith

theorem fol_iff (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) (j : Fin n) : Fol e j ↔ Inner n (x j).1 := by
  have hb := base_ends ho (e j)
  constructor
  · intro h
    exact inner_of_fcol hn (fun h' => (hb.1 h').elim h.1 h.2) (hc j)
  · intro h
    rcases hc j with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (h _ h1)
    · exact ⟨fun h' => h1 (hb.2 (.inl h')), fun h' => h1 (hb.2 (.inr h'))⟩

/-- A leader is in one of the two end columns. -/
theorem lead_col (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) {l : Fin n} (hl : Leads x b l) :
    (b = -half n ∧ l = e.symm ⟨0, by omega⟩) ∨ (b = half n ∧ l = e.symm ⟨n - 1, by omega⟩) := by
  obtain ⟨hb, hbe⟩ := (Settle.lead_iff hn hc).1 hl
  rw [hbe] at hb
  rcases (base_ends ho _).1 hb with h | h
  · refine .inl ⟨by rw [hbe, h]; push_cast; ring, ?_⟩
    rw [Equiv.eq_symm_apply]; exact Fin.ext h
  · refine .inr ⟨?_, ?_⟩
    · have : ((e l : ℕ) : ℝ) + 1 = n := by exact_mod_cast h
      rw [hbe]; unfold half; linarith
    · rw [Equiv.eq_symm_apply]; exact Fin.ext (by simp only; omega)

theorem west_lead (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) : Leads x (-half n) (e.symm ⟨0, by omega⟩) := by
  rw [Settle.lead_iff hn hc, e.apply_symm_apply]
  exact ⟨(base_even ho).2 (.inr rfl), by push_cast; ring⟩

theorem east_lead (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) : Leads x (half n) (e.symm ⟨n - 1, by omega⟩) := by
  rw [Settle.lead_iff hn hc, e.apply_symm_apply]
  refine ⟨(base_even ho).2 (.inl rfl), ?_⟩
  have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [this]; unfold half; ring

theorem half_big (hn : 5 ≤ n) : 0 < half n := by
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  unfold half; linarith

/-- The columns of the followers are strictly between the bases. -/
theorem fol_between (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) (hi : Fol e i) :
    (x i).1 = (e i : ℕ) - half n ∧ -half n < (x i).1 ∧ (x i).1 < half n := by
  have h := inner_at hc ((fol_iff hn ho hc i).1 hi)
  have h1 : (1 : ℝ) ≤ (e i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi.1
  have h2 : ((e i : ℕ) : ℝ) + 2 ≤ n := by
    have := hi.2
    have := (e i).isLt
    exact_mod_cast (show (e i : ℕ) + 2 ≤ n by omega)
  refine ⟨h, ?_, ?_⟩ <;> rw [h]
  · linarith
  · unfold half; linarith

/-- The leader with the base `b` is that of the half of `i`, or that of the other half. -/
theorem lead_rank (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) (hi : Fol e i) {l : Fin n} (hl : Leads x b l) :
    (Own b (x i).1 ∧ ownRk hn col e i = rk (palette col) (col l)) ∨
      (¬ Own b (x i).1 ∧ farRk hn col e i = rk (palette col) (col l)) := by
  obtain ⟨hu, -, -⟩ := fol_between hn ho hc hi
  have hh := half_big hn
  have ho' : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 ho)
  unfold ownRk farRk Own
  by_cases h : 2 * (e i : ℕ) < n
  · have hu' : (x i).1 < 0 := by
      have : 2 * ((e i : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (show 2 * (e i : ℕ) + 2 ≤ n by omega)
      rw [hu]; unfold half; linarith
    rw [ite_eq_left h, ite_eq_left h]
    rcases lead_col hn ho hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by nlinarith, rfl⟩
    · exact .inr ⟨by rw [not_le]; exact mul_neg_of_neg_of_pos hu' hh, rfl⟩
  · have hu' : 0 < (x i).1 := by
      have : (n : ℝ) ≤ 2 * ((e i : ℕ) : ℝ) := by exact_mod_cast not_lt.1 h
      rw [hu]; unfold half; linarith
    rw [ite_eq_right h, ite_eq_right h]
    rcases lead_col hn ho hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨by rw [not_le]; nlinarith, rfl⟩
    · exact .inl ⟨by nlinarith, rfl⟩

theorem ranks_of_all (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) {c : Fin m} (h : ∀ b l, Leads x b l → col l = c) :
    ownRk hn col e i = rk (palette col) c ∧ farRk hn col e i = rk (palette col) c := by
  have h1 : west hn col e = rk (palette col) c := by unfold west; rw [h _ _ (west_lead hn ho hc)]
  have h2 : east hn col e = rk (palette col) c := by unfold east; rw [h _ _ (east_lead hn ho hc)]
  unfold ownRk farRk
  split_ifs <;> exact ⟨by assumption, by assumption⟩

/-- Two followers that are equally close to one base are in one column. -/
theorem same_dist (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) {j : Fin n} (hi : Fol e i) (hj : Fol e j) (hb : Base n b)
    (h1 : |(x i).1 - b| ≤ |(x j).1 - b|) (h2 : |(x j).1 - b| ≤ |(x i).1 - b|) : j = i := by
  obtain ⟨u1, u2, u3⟩ := fol_between hn ho hc hi
  obtain ⟨v1, v2, v3⟩ := fol_between hn ho hc hj
  have : (x j).1 = (x i).1 := by
    rcases (base_even ho).1 hb with rfl | rfl
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h1 h2; linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1 h2; linarith
  rw [u1, v1] at this
  exact e.injective (Fin.ext (by exact_mod_cast (sub_left_inj.1 this)))

/-- A follower that is at least as close as `j` to both bases is `j`. -/
theorem same_both (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) {j : Fin n} (hi : Fol e i) (hj : Fol e j) {b' : ℝ}
    (hb : Base n b) (hb' : Base n b') (hne : b ≠ b')
    (h1 : |(x i).1 - b| ≤ |(x j).1 - b|) (h2 : |(x i).1 - b'| ≤ |(x j).1 - b'|) : j = i := by
  obtain ⟨-, u2, u3⟩ := fol_between hn ho hc hi
  obtain ⟨-, v2, v3⟩ := fol_between hn ho hc hj
  refine same_dist hn ho hc hi hj hb h1 ?_
  rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 hb' with rfl | rfl
  · exact absurd rfl hne
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h2
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h2
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · exact absurd rfl hne

/-- **One *Look* of a follower for even `n`**, before the break is complete: its target is not above it, or comes from
`Rise`. -/
theorem even_look (hn : 5 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) (hi : Fol e i) (hL : SevenTrueBreaks.Sees col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) :
    z.2 ≤ (x i).2 ∨ Rise (Fol e) (fun j => rk (palette col) (col j)) (ownRk hn col e) (farRk hn col e)
      (fun θ => ∀ b l, Leads x b l → Fits (x l).2 θ) (fun j => (x j).2) i z.2 := by
  have hiI := (fol_iff hn ho hc i).1 hi
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  have low : t.2 ≤ 0 → (partWay (x i) (t.1, t.2 + (x i).2) β).2 ≤ (x i).2 := fun h => by
    rw [ez]; linarith [mul_nonpos_of_nonneg_of_nonpos b0 h]
  have stay : t = ((x i).1, 0) → (partWay (x i) (t.1, t.2 + (x i).2) β).2 ≤ (x i).2 := fun h => low (by rw [h])
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd hiI hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hiI hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, -, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exact .inl (low (by rw [ht]; exact hr))
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  -- the final phase
  rcases hRep with ⟨-, ht⟩ | ⟨hle, hRep⟩
  · exact .inl (stay ht)
  have legit : Legit n (palette col) (insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q) Ξ := by
    by_contra h; exact hle ⟨ho, h⟩
  obtain ⟨⟨⟨-, p2, -⟩, lone⟩, -⟩ := hR
  have hself := Finset.mem_insert_self ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q
  obtain ⟨S, hSd⟩ : ∃ S, S = insert ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') Q := ⟨_, rfl⟩
  rw [← hSd] at legit p2 lone hself hRep
  have hmem : ∀ j, j ≠ i → (lower (x i).2 x j, col j) ∈ S := fun j hj => by
    rw [hSd]; exact Finset.mem_insert_of_mem (hQ.mem hj)
  have hfoll : ∀ j, Fol e j → Foll n (x j).1 := fun j hj => ((fol_iff hn ho hc j).1 hj).foll
  have lne : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hiI _ hl.1 (h ▸ hl.2)
  have near : ∀ {b l}, Leads x b l → Near (x l).1 b := fun {b l} hl => (hS.1 b hl.1 _ (hin _ (hQ.mem (lne hl))) hl.2).1
  -- who is called has the colour of the caller
  have called : ∀ q ∈ S, Foll n q.1.1 → ∀ b, Calls n (palette col) S Ξ q b → ∀ l, Leads x b l → col l = q.2 :=
    fun q hq hf b h l hl => legit q hq hf b h _ (hmem l (lne hl)) (near hl)
  have cK : ∀ j, col j ∈ palette col := fun j => mem_palette col j
  obtain ⟨T, hTd⟩ : ∃ T, T = row Ξ (rk (palette col) c') := ⟨_, rfl⟩
  have eT : Ξ - 1 / 2 + (x i).2 - (rk (palette col) c' : ℕ) = T + (x i).2 := by rw [hTd]; unfold row; ring
  have o2 := (p2 _ hself (hfoll i hi)).1
  change |(0 : ℝ) - row Ξ (rk (palette col) c')| ≤ 1 / 4 at o2
  rw [← hTd, abs_le] at o2
  -- another robot off its row
  have others : ∀ b₀, Base n b₀ → Closest n S (((x i).1, 0), c') b₀ → (∀ l, Leads x b₀ l → col l = c') →
      (∀ j, Fol e j → j ≠ i → off (palette col) Ξ (lower (x i).2 x j, col j) ≠ 0 → col j = c') →
      ∀ j, Fol e j → j ≠ i → (x j).2 + (rk (palette col) (col j) : ℕ) = Ξ - 1 / 2 + (x i).2 ∨
        (rk (palette col) (col j) = rk (palette col) c' ∧ ownRk hn col e i = rk (palette col) c' ∧
          farRk hn col e i = rk (palette col) c') := by
    intro b₀ hb₀ hcl hlc hoff j hj hji
    by_cases h : off (palette col) Ξ (lower (x i).2 x j, col j) = 0
    · left
      change (x j).2 - (x i).2 - (Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2)) = 0 at h
      linarith
    right
    have hcj := hoff j hj hji h
    refine ⟨by rw [hcj], ?_⟩
    obtain ⟨b₁, hcall⟩ := (p2 _ (hmem j hji) (hfoll j hj)).2 h
    have hne : b₁ ≠ b₀ := by
      rintro rfl
      exact hji (same_dist hn ho hc hi hj hb₀ (hcl _ (hmem j hji) (hfoll j hj) hcj) (hcall.2.1 _ hself (hfoll i hi) hcj.symm))
    refine ranks_of_all hn ho hc fun b l hl => ?_
    have hb : b = b₀ ∨ b = b₁ := by
      rcases (base_even ho).1 hl.1 with h1 | h1 <;> rcases (base_even ho).1 hb₀ with h2 | h2 <;>
        rcases (base_even ho).1 hcall.1 with h3 | h3 <;> first
        | exact .inl (h1.trans h2.symm)
        | exact .inr (h1.trans h3.symm)
        | exact absurd (h3.trans h2.symm) hne
    rcases hb with rfl | rfl
    · exact hlc l hl
    · rw [called _ (hmem j hji) (hfoll j hj) _ hcall l hl]; exact hcj
  -- below its row the robot calls the leader of its own half
  have below : 0 < T → ∃ b₀, Base n b₀ ∧ Closest n S (((x i).1, 0), c') b₀ ∧ Own b₀ (x i).1 ∧ (∀ l, Leads x b₀ l → col l = c') ∧
      ownRk hn col e i = rk (palette col) c' := fun hT0 => by
    have hv : off (palette col) Ξ ((((x i).1, (0 : ℝ)) : ℝ × ℝ), c') = -T := by
      change (0 : ℝ) - row Ξ (rk (palette col) c') = -T
      rw [hTd, zero_sub]
    obtain ⟨b₀, hcall⟩ := (p2 _ hself (hfoll i hi)).2 (by rw [hv]; linarith)
    have hown : Own b₀ (x i).1 := by
      rcases hcall.2.2 with h | h
      · exact h.2
      · rw [hv] at h; linarith [h.1]
    have hcl := called _ hself (hfoll i hi) _ hcall
    refine ⟨b₀, hcall.1, hcall.2.1, hown, hcl, ?_⟩
    obtain ⟨l, hl⟩ : ∃ l, Leads x b₀ l := by
      rcases (base_even ho).1 hcall.1 with h | h
      · exact ⟨_, h ▸ east_lead hn ho hc⟩
      · exact ⟨_, h ▸ west_lead hn ho hc⟩
    rcases lead_rank (col := col) hn ho hc hi hl with h | h
    · rw [h.2, hcl l hl]
    · exact absurd hown h.1
  rcases hRep with ⟨⟨⟨b, hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inl (low (by rw [ht]; change row Ξ _ - 1 / 4 ≤ 0; rw [← hTd]; linarith))
  · -- a last signal to the leader of the other half
    have e2 : t.2 = T + 1 / 4 := by rw [ht, hTd]
    by_cases h0 : T + 1 / 4 ≤ 0
    · exact .inl (low (by rw [e2]; exact h0))
    right
    have hnown : ¬ Own b (x i).1 := fun h => hno ⟨b, hN, h⟩
    obtain ⟨hb, hcl, q, hq, hqb, hqc, -⟩ := hN
    -- the leader that is called
    have hlc : ∀ l, Leads x b l → col l = c' := by
      intro l hl
      rw [hSd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd (hqb ▸ wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)) (hiI b hb)
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        have hj : Leads x b j := ⟨hb, by
          have : (x j).1 = b := hqb
          rw [this]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩
        rw [Settle.lead_one hn hc hl hj]; exact hqc
    obtain ⟨l, hl⟩ : ∃ l, Leads x b l := by
      rcases (base_even ho).1 hb with h | h
      · exact ⟨_, h ▸ east_lead hn ho hc⟩
      · exact ⟨_, h ▸ west_lead hn ho hc⟩
    have hfar : farRk hn col e i = rk (palette col) c' := by
      rcases lead_rank (col := col) hn ho hc hi hl with h | h
      · exact absurd h.1 hnown
      · rw [h.2, hlc l hl]
    refine ⟨Ξ - 1 / 2 + (x i).2, rk (palette col) c', by rw [eT]; linarith, others b hb hcl hlc fun j hj hji h => ?_,
      .inr ⟨hfar.symm, ?_, fun b l hl => ?_, ?_⟩⟩
    · by_contra hne
      have := hSt.2 _ (hmem j hji) (hfoll j hj) hne
      unfold Right at this
      exact h (by unfold off; rw [this, sub_self])
    · rw [ez, e2, eT]; nlinarith
    · obtain ⟨-, h | ⟨k, -, -, h⟩⟩ := hSt.1 b hl.1 _ (hmem l (lne hl)) (near hl)
      · left
        change (x l).2 - (x i).2 = Ξ at h
        linarith
      · right
        change (x l).2 - (x i).2 = Ξ - ((k : ℝ) + 1 / 2) at h
        exact ⟨k, by linarith⟩
    · rw [eT]
      by_cases hT0 : T ≤ 0
      · left; linarith
      right
      obtain ⟨b₀, g1, g2, g3, -, g5⟩ := below (not_le.1 hT0)
      refine ⟨g5, fun j hj hji hr => ?_⟩
      have hcj : col j = c' := rk_inj (cK j) hc' hr
      exact hji (same_both hn ho hc hi hj hb g1 (fun h => hnown (h ▸ g3)) (hcl _ (hmem j hji) (hfoll j hj) hcj)
        (g2 _ (hmem j hji) (hfoll j hj) hcj))
  · exact .inl (stay ht)
  · -- to the row
    have e2 : t.2 = T := by rw [ht, hTd]
    by_cases h0 : T ≤ 0
    · exact .inl (low (by rw [e2]; exact h0))
    right
    have h0' := not_le.1 h0
    obtain ⟨b₀, g1, g2, -, g4, g5⟩ := below h0'
    refine ⟨Ξ - 1 / 2 + (x i).2, rk (palette col) c', by rw [eT]; linarith, others b₀ g1 g2 g4 fun j hj hji h => ?_,
      .inl ⟨g5.symm, ?_⟩⟩
    · refine lone _ (hmem j hji) _ hself (hfoll j hj) (hfoll i hi) h fun h' => ?_
      change (0 : ℝ) - row Ξ (rk (palette col) c') = 0 at h'
      rw [← hTd] at h'; linarith
    · rw [ez, e2, eT]; nlinarith

end look

/-! ## The team of a world with even `n` -/

section team

variable {n m : ℕ} {col : Fin n → Fin m}

/-- A robot that is no follower has the rank of one of the two leaders. -/
theorem rank_lead (hn : 5 ≤ n) {e : Fin n ≃ Fin n} {j : Fin n} (h : ¬ Fol e j) :
    rk (palette col) (col j) = west hn col e ∨ rk (palette col) (col j) = east hn col e := by
  unfold Fol at h
  by_cases h0 : (e j : ℕ) = 0
  · have : j = e.symm ⟨0, by omega⟩ := by rw [Equiv.eq_symm_apply]; exact Fin.ext h0
    left; unfold west; rw [← this]
  · have h1 : (e j : ℕ) + 1 = n := by by_contra h1; exact h ⟨h0, h1⟩
    have : j = e.symm ⟨n - 1, by omega⟩ := by rw [Equiv.eq_symm_apply]; exact Fin.ext (by simp only; omega)
    right; unfold east; rw [← this]

/-- There are at least four followers. -/
theorem four (hn : 5 ≤ n) (ho : ¬ Odd n) (e : Fin n ≃ Fin n) (a b c : Fin n) : ∃ j, Fol e j ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  have ho' : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 ho)
  obtain ⟨k, k1, k2, ka, kb, kc⟩ : ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ k ≠ (e a : ℕ) ∧ k ≠ (e b : ℕ) ∧ k ≠ (e c : ℕ) := by
    by_contra hno
    push Not at hno
    have h1 := hno 1 (by omega) (by omega)
    have h2 := hno 2 (by omega) (by omega)
    have h3 := hno 3 (by omega) (by omega)
    have h4 := hno 4 (by omega) (by omega)
    omega
  have at_ : ((e (e.symm ⟨k, by omega⟩) : Fin n) : ℕ) = k := by rw [e.apply_symm_apply]
  refine ⟨e.symm ⟨k, by omega⟩, ⟨by rw [at_]; omega, by rw [at_]; omega⟩, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact ka at_.symm
  · exact kb at_.symm
  · exact kc at_.symm

/-- **The three cases for even `n ≥ 6`**, two or more colours, two or more robots of each. -/
theorem team (hn : 5 ≤ n) (ho : ¬ Odd n) (hm : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h2 : ∃ i j, col i ≠ col j)
    (e : Fin n ≃ Fin n) :
    (∃ L, (∀ i, Fol e i → ownRk hn col e i = L ∧ farRk hn col e i = L) ∧
      ∀ g, ∃ m, Fol e m ∧ m ≠ g ∧ L < rk (palette col) (col m)) ∨
    (∃ L, Top (Fol e) (fun j => rk (palette col) (col j)) (ownRk hn col e) (farRk hn col e) L) ∨
    Mixed (Fol e) (ownRk hn col e) (farRk hn col e) := by
  have cK : ∀ j, col j ∈ palette col := fun j => mem_palette col j
  have pw : 1 ≤ west hn col e := rk_pos (cK _)
  have pe : 1 ≤ east hn col e := rk_pos (cK _)
  by_cases hwe : west hn col e = east hn col e
  swap
  · refine .inr (.inr ⟨fun i _ => ?_, fun i _ => ?_, four hn ho e⟩)
    · unfold ownRk farRk; split_ifs
      · exact hwe
      · exact fun h => hwe h.symm
    · unfold ownRk farRk; split_ifs
      · exact ⟨pw, pe⟩
      · exact ⟨pe, pw⟩
  have lead : ∀ i, Fol e i → ownRk hn col e i = west hn col e ∧ farRk hn col e i = west hn col e := fun i _ => by
    unfold ownRk farRk; split_ifs
    · exact ⟨rfl, hwe.symm⟩
    · exact ⟨hwe.symm, rfl⟩
  have fol : ∀ j, rk (palette col) (col j) ≠ west hn col e → Fol e j := fun j hj => by
    by_contra h
    exact (rank_lead (col := col) hn h).elim hj fun h => hj (h.trans hwe.symm)
  -- a rank that no leader has belongs to two followers
  have mate : ∀ (P : ℕ → Prop), ¬ P (west hn col e) → (∃ j, P (rk (palette col) (col j))) →
      ∀ g, ∃ m, Fol e m ∧ m ≠ g ∧ P (rk (palette col) (col m)) := fun P hP ⟨j, hj⟩ g => by
    obtain ⟨j', hj1, hj2⟩ := hm j
    have hj' : P (rk (palette col) (col j')) := by rw [hj2]; exact hj
    by_cases hg : j = g
    · exact ⟨j', fol j' fun h => hP (h ▸ hj'), fun h => hj1 (h.trans hg.symm), hj'⟩
    · exact ⟨j, fol j fun h => hP (h ▸ hj), hg, hj⟩
  by_cases hup : ∃ j, west hn col e < rk (palette col) (col j)
  · exact .inl ⟨west hn col e, lead, mate (fun k => west hn col e < k) (lt_irrefl _) hup⟩
  push Not at hup
  have one : ∀ g, ∃ a, Fol e a ∧ a ≠ g ∧ rk (palette col) (col a) < west hn col e := by
    refine mate (fun k => k < west hn col e) (lt_irrefl _) ?_
    by_contra hno
    push Not at hno
    obtain ⟨i, j, hij⟩ := h2
    exact hij (rk_inj (cK i) (cK j) ((le_antisymm (hup i) (hno i)).trans (le_antisymm (hup j) (hno j)).symm))
  refine .inr (.inl ⟨west hn col e, pw, lead, fun i _ => hup i, one, fun g => ?_⟩)
  obtain ⟨a, ha, hag, hr⟩ := one g
  by_cases hb : ∃ b, Fol e b ∧ b ≠ a ∧ b ≠ g ∧ rk (palette col) (col b) < west hn col e
  · obtain ⟨b, hb, hba, hbg, hbr⟩ := hb
    exact .inl ⟨a, b, ha, hb, hba.symm, hag, hbg, hr, hbr⟩
  · right
    intro i
    obtain ⟨b, hb', b1, b2, b3⟩ := four hn ho e i a g
    refine ⟨b, hb', b1, le_antisymm (hup b) ?_⟩
    by_contra h
    exact hb ⟨b, hb', b2, b3, not_le.1 h⟩

end team

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- One event of the run, for the heights of the followers. -/
theorem run_ev (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) (hs : Stay r α c e t)
    (hW : ¬ SevenSpan.Complete r α c t) :
    Ev (Fol e) (fun j => rk (palette w.1.col) (w.1.col j)) (ownRk hn w.1.col e) (farRk hn w.1.col e)
      (fun θ => ∀ b l, Leads (plc r α c t) b l → Fits (plc r α c t l).2 θ)
      (fun j => (plc r α c t j).2) (fun j => (tgt r α c t j).2) (fun j => (plc r α c (t + 1) j).2)
      (fun j => (tgt r α c (t + 1) j).2) := by
  have hc : Cells (plc r α c t) e := fun j => (hs.2 j).1
  have rest : ∀ a s : ℝ, SevenManyLooks.Mid a s a := fun a s => ⟨fun _ h _ => h, fun _ h _ => h⟩
  rcases SevenTrueBreaks.run_sees hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
  · exact .inl fun j _ => ⟨by simp only [hx]; exact rest _ _, by simp only [hy]⟩
  · refine .inl fun j _ => ⟨?_, by simp only [hy]⟩
    by_cases hji : j = i
    · subst hji
      simp only [hx]
      exact mid_mix b0 b1
    · simp only [hj j hji]; exact rest _ _
  · by_cases hiF : Fol e i
    · exact .inr ⟨i, hiF, by simp only [hi], fun j _ => by simp only [hx], fun j _ hji => by simp only [hy j hji],
        even_look hn ho hc hiF hL hW⟩
    · refine .inl fun j hj => ⟨by simp only [hx]; exact rest _ _, ?_⟩
      simp only [hy j fun h => hiF (h ▸ hj)]

/-- An invariant `D` that begins at the time `s`, on top of one, `O`, that begins at the time `T`. -/
theorem carry {O D : ℕ → Prop} {T s t : ℕ} (hTs : T ≤ s) (hst : s ≤ t) (o0 : O T)
    (os : ∀ u, T ≤ u → u < t → O u → O (u + 1)) (d0 : O s → D s)
    (ds : ∀ u, s ≤ u → u < t → O u → D u → D (u + 1)) : D t := by
  have old : ∀ u, T ≤ u → u ≤ t → O u := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => o0
    | succ u hu ih => exact fun h => os u hu (by omega) (ih (by omega))
  have new : ∀ u, s ≤ u → u ≤ t → D u := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => d0 (old s hTs hst)
    | succ u hu ih => exact fun h => ds u hu (by omega) (old u (by omega) (by omega)) (ih (by omega))
  exact new t hst le_rfl

/-- **The climb, for even `n`, from any time `T` at which no follower has a higher target**: if a follower is more than `3/4`
below a leader at a time `s ≥ T`, then, as long as the leader keeps its height and no break is complete, some follower keeps
its place and its target more than `1/10` below the leader (even `1/4`). -/
theorem climb (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {T s t : ℕ} (hTs : T ≤ s) (hst : s ≤ t) (hFr : ∀ u ≥ T, Framed α c (r.posAt u) (aimAt r u))
    (h0 : ∀ g, Inner w.1.n (plc r α c T g).1 → (tgt r α c T g).2 ≤ (plc r α c T g).2)
    (hW : ∀ u, T ≤ u → u < t → ¬ SevenSpan.Complete r α c u) {b : ℝ} {l g : Fin w.1.n} (hl : Leads (plc r α c s) b l)
    (hh : ∀ u, s ≤ u → u ≤ t → (plc r α c u l).2 = (plc r α c s l).2) (hg : Inner w.1.n (plc r α c s g).1)
    (hlow : (plc r α c s g).2 < (plc r α c s l).2 - 3 / 4) : Low (plc r α c s l).2 (plc r α c t) (tgt r α c t) := by
  obtain ⟨hα, e, he⟩ := id (hFr T le_rfl)
  have hS : ∀ u ≥ T, Stay r α c e u := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact ⟨hα, he⟩
    | succ u hu ih => exact stay_succ hr hn ih (hFr (u + 1) (by omega))
  have hO : ∀ u ≥ T, ∀ j, Fol e j ↔ Inner w.1.n (plc r α c u j).1 := fun u hu => fol_iff hn ho fun j => ((hS u hu).2 j).1
  have E : ∀ u, T ≤ u → u < t → _ := fun u hu hut => run_ev hr hn ho h2 (hFr u hu) (hS u hu) (hW u hu hut)
  have hK : ∀ u, s ≤ u → u < t → ∀ θ, (∀ b l, Leads (plc r α c u) b l → Fits (plc r α c u l).2 θ) →
      Fits (plc r α c s l).2 θ := fun u hu hut θ h => by
    rw [← hh u hu hut.le]
    exact h b l (SevenNoClimb.lead_same hn (hS s hTs) (hS u (by omega)) hl)
  have h0' : ∀ j, Fol e j → (tgt r α c T j).2 ≤ (plc r α c T j).2 := fun j hj => h0 j ((hO T le_rfl j).1 hj)
  have hg' := (hO s hTs g).2 hg
  suffices D : Deep4 (Fol e) (plc r α c s l).2 (fun j => (plc r α c t j).2) (fun j => (tgt r α c t j).2) by
    obtain ⟨f, hf, d1, d2⟩ := D
    exact ⟨f, (hO t (by omega) f).1 hf, by linarith, by linarith⟩
  rcases team hn ho w.2.2.2 h2 e with ⟨L, hL, hm⟩ | ⟨L, C⟩ | C
  · refine carry (O := fun u => ∀ j, Fol e j → (tgt r α c u j).2 ≤ (plc r α c u j).2 + 1 / 2)
      (D := fun u => Deep4 (Fol e) (plc r α c s l).2 (fun j => (plc r α c u j).2) fun j => (tgt r α c u j).2) hTs hst
      (fun j hj => by linarith [h0' j hj]) (fun u h1 h3 O => half_step (E u h1 h3) O)
      (fun O => ⟨g, hg', by linarith, by linarith [O g hg']⟩)
      fun u h1 h3 O D => first_step hL hm (E u (by omega) h3) O D
  · exact (carry (O := fun u => Old2 (Fol e) (fun j => rk (palette w.1.col) (w.1.col j)) L (fun j => (plc r α c u j).2)
        fun j => (tgt r α c u j).2)
      (D := fun u => Low2 (Fol e) (fun j => rk (palette w.1.col) (w.1.col j)) L (plc r α c s l).2
        (fun j => (plc r α c u j).2) fun j => (tgt r α c u j).2) hTs hst
      (Old2.start h0') (fun u h1 h3 O => O.step C (E u h1 h3)) (fun O => Low2.start O hg' hlow)
      fun u h1 h3 O D => D.step C (hK u h1 h3) (E u (by omega) h3) O).deep
  · exact (carry (O := fun u => Old3 (Fol e) (fun j => rk (palette w.1.col) (w.1.col j)) (ownRk hn w.1.col e)
        (fun j => (plc r α c u j).2) fun j => (tgt r α c u j).2)
      (D := fun u => Low3 (Fol e) (fun j => rk (palette w.1.col) (w.1.col j)) (ownRk hn w.1.col e) (plc r α c s l).2
        (fun j => (plc r α c u j).2) fun j => (tgt r α c u j).2) hTs hst
      (Old3.start h0') (fun u h1 h3 O => O.step C (E u h1 h3)) (fun O => Low3.start O hg' hlow)
      fun u h1 h3 O D => D.step C (hK u h1 h3) (E u (by omega) h3) O).deep

end runs

/-! ## The two statements, and what follows for all `n` -/

/-- **`SevenManyLooks.ManyLooksEven` holds**: for even `n` a follower stays low while a leader waits to go out. -/
theorem manyLooksEven : ManyLooksEven := by
  intro δ hδ w hn ho h2 r hr α c hF t hC _ b l hl _ _ hS _
  have hg0 : aimAt r 0 = w.1.start := by rw [← start_at hr]; rfl
  have hF0 : Framed α c (r.posAt 0) (aimAt r 0) := by
    rw [start_at hr, hg0]; exact framed_of_vert hn hF fun _ => rfl
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 hF0 t (Nat.zero_le t)
  obtain ⟨hα, e, he⟩ := id hF0
  have hst : ∀ t, Stay r α c e t := fun t => stay_run hr hn hFr ⟨hα, he⟩ t (Nat.zero_le t)
  obtain ⟨s, hs, -, -, ⟨g, a3, a4⟩, a5⟩ := hS
  have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg0, start_at hr]
  rw [(a5 t hs le_rfl).2.1]
  refine climb hr hn ho h2 (Nat.zero_le s) hs.le (fun u _ => hFr u) (fun g _ => by rw [ta]) (fun u _ hu => (hC u hu.le).2)
    (SevenNoClimb.lead_same hn (hst t) (hst s) hl) (fun u hu hut => ?_) a3 a4
  rcases eq_or_lt_of_le hu with rfl | hu
  · rfl
  · exact (a5 u hu hut).2.1

/-- **`SevenRowLast.LateClimb` holds**: the same from a time `T` inside a run at which `Ready` holds. -/
theorem lateClimb : LateClimb := by
  intro δ hδ w hn ho h2 _ r hr α c T h hF hT t ht hB _ b l hl _ _ hS
  have hFr : ∀ t ≥ T, Framed α c (r.posAt t) (aimAt r t) := fun t ht => p2_frame δ hδ w r hr hn h2 α c T hF t ht
  obtain ⟨hα, e, he⟩ := id hF
  have hst : ∀ u ≥ T, Stay r α c e u := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact ⟨hα, he⟩
    | succ u hu ih => exact stay_succ hr hn ih (hFr (u + 1) (by omega))
  obtain ⟨s, hs, hTs, -, -, ⟨g, a3, a4⟩, a5⟩ := hS
  rw [(a5 t hs le_rfl).2.1]
  refine climb hr hn ho h2 hTs hs.le hFr (fun g hg => (hT.flat g hg).2.1) (fun u hu hut => (hB u hu hut.le).2)
    (SevenNoClimb.lead_same hn (hst t ht) (hst s hTs) hl) (fun u hu hut => ?_) a3 a4
  rcases eq_or_lt_of_le hu with rfl | hu
  · rfl
  · exact (a5 u hu hut).2.1

/-- **`NoClimb`, all `n`.** -/
theorem noClimb : NoClimb := SevenManyLooks.noClimb_iff_even.2 manyLooksEven

/-- **`ManyLooks`, all `n`.** -/
theorem manyLooks : SevenNoClimb.ManyLooks := SevenManyLooks.manyLooks_iff.2 manyLooksEven

/-- **`TrueBreaks`, all `n`**: the first complete break is not transient. -/
theorem trueBreaks : SevenSpan.TrueBreaks := SevenManyLooks.trueBreaks_of_even manyLooksEven

/-- **`RowLast`, all `n`**: the followers' last height after a first level row. -/
theorem rowLast : SevenOverFirm.RowLast := SevenRowLast.rowLast_of lateClimb

/-- **`LastHeight`, all `n`.** -/
theorem lastHeight : SevenOverFirm.LastHeight := SevenOverFirm.overFirm_iff.1 (SevenRowLast.overFirm_of_even manyLooksEven lateClimb)

/-- **`OverFirm`, all `n`.** -/
theorem overFirm : SevenOver.OverFirm := SevenRowLast.overFirm_of_even manyLooksEven lateClimb

/-- **S7, `OverClean`, all `n`**: from the end of the start to a clean state. -/
theorem overClean : OverClean := SevenRowLast.overClean_of_even manyLooksEven lateClimb

end SevenEvenClimb

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
