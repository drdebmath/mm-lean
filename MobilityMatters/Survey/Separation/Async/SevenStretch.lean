module

public import MobilityMatters.Survey.Separation.Async.SevenStartEnds

@[expose] public section

/-!
# Seventh revision for `separation/async`: the three cases of `StartEnds`, first piece

Hub task 7174.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189 (rule S, the sound places, p. 188).  **The program is our own seventh revision**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.
No survey row is booked.

**`QuietEnds`, `SeenEnds`, `MixedEnds` (`Async/SevenStartEnds.lean`) are neither proved nor refuted here.**  The search of
this task (note of 25 Dec) found no stretch that grows with `n` in any of the three cases.  Proved here is the first step
of the plan for `MixedEnds`: a leader that is far from its base makes the views of **every** leader unsound, so the only
good view left is a homecoming, and this is the same for both leaders.

| source | Lean | status |
|---|---|---|
| ours, case 3 of `StartEnds` | `SevenStartEnds.MixedEnds` | STATED ONLY, **OPEN**, searched (no growth with `n`) |
| ours, case 2 | `SevenStartEnds.SeenEnds` | STATED ONLY, **OPEN**, searched |
| ours, case 1 | `SevenStartEnds.QuietEnds` | STATED ONLY, **OPEN**, searched; its core is `SevenSpan.TrueBreaks`, proved from `SevenTrueBreaks.NoClimb` (open) |
| p. 188, rule S: places with a leader `1/3` or more from its base, or outside it, are sound for no colour of anyone | `SevenStretch.far_not_sound` | PROVED |
| ours: an end leader at least `1/3` outside is far | `SevenStretch.far_of_offs` | PROVED |
| ours: then a leader `Sees` exactly when the places are a homecoming | `SevenStretch.sees_iff_far` | PROVED |
| ours: then two leaders see the same kind of view | `SevenStretch.sees_same` | PROVED |
| ours: in a `Mixed` stretch, at a time with a far leader, the good leader looks only at homecomings and the other one never | `SevenStretch.mixed_far_good`, `SevenStretch.mixed_far_bad` | PROVED |

No open statement is used as a hypothesis in this file.

## What is left (a flat list)

1. `MixedEnds` (even `n`).  The leader `l'` without good views must come far from its base (at `2/5`, or outside) within
   `O(size)` epochs: `SevenReturns.look_goes` gives only "not further in", and the straight-down moves keep the offset,
   so the count of down moves until the floor of `Span` is the missing step.  Then, by the lemmas here, the good leader
   `l` looks only at homecomings and `l'` never at one; it is left to show that a homecoming whose call is not spoiled is
   `Homing`, i.e. `Over`, within a few epochs.
2. `SeenEnds`: one common `Ξ` of the sound views, then clean or homing after a few epochs.
3. `QuietEnds`: with `SevenSpan.TrueBreaks` as an explicit hypothesis.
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

namespace SevenStretch

/-! ## Far leaders and sound places -/

section grid

variable {n m : ℕ}

/-- **A far leader spoils every view** (rule S, p. 188): if the leader `l'` of the base `b` is not within `1/3` of `b`, or
is outside it, the places are sound for no colour that any robot `l` may think it has. -/
theorem far_not_sound {K : Finset (Fin m)} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {b : ℝ} {l l' : Fin n}
    (hl : Leads x b l') (hfar : ¬ Near (x l').1 b ∨ Outside b (x l').1) (a : Fin m) :
    ¬ Sound n K (Finset.univ.image fun i => (x i, if i = l then a else col i)) := by
  intro hS
  have hm : (x l', if l' = l then a else col l') ∈ Finset.univ.image fun i => (x i, if i = l then a else col i) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ l')
  obtain ⟨h1, h2⟩ := hS.1 b hl.1 _ hm hl.2
  rcases hfar with h | h
  · exact h h1
  · exact h2 h

/-- An end leader at least `1/3` outside its base is far. -/
theorem far_of_offs {b u : ℝ} (hb : b ≠ 0) (h : 1 / 3 ≤ offs b u) : ¬ Near u b := by
  intro hN
  have hN' : |u - b| < 1 / 3 := hN
  obtain ⟨k1, k2⟩ := abs_lt.1 hN'
  rw [SevenReturns.offs_end hb] at h
  rcases sign_cases hb with e | e <;> rw [e] at h <;> linarith

/-- An end leader strictly outside its base is outside. -/
theorem outside_of_offs {b u : ℝ} (hb : b ≠ 0) (h : 0 < offs b u) : Outside b u := by
  unfold Outside
  rw [ite_eq_right hb, ← SevenReturns.offs_end hb]
  exact h

end grid

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **With a far leader, a good view is a homecoming**, for every leader that looks. -/
theorem sees_iff_far {α c b : ℝ} {t : ℕ} {l l' : Fin w.1.n} (hl : Leads (SevenReturns.at_ r α c t) b l')
    (hfar : ¬ Near (SevenReturns.at_ r α c t l').1 b ∨ Outside b (SevenReturns.at_ r α c t l').1) :
    Sees r α c t l ↔ ∃ H, HomeAt w.1.n (Finset.univ.image (SevenReturns.at_ r α c t)) H := by
  constructor
  · rintro (h | ⟨a, -, h⟩)
    · exact h
    · exact absurd h (far_not_sound hl hfar a)
  · exact fun h => .inl h

/-- **With a far leader, two leaders see the same kind of view.** -/
theorem sees_same {α c b : ℝ} {t : ℕ} {l₁ l₂ l' : Fin w.1.n} (hl : Leads (SevenReturns.at_ r α c t) b l')
    (hfar : ¬ Near (SevenReturns.at_ r α c t l').1 b ∨ Outside b (SevenReturns.at_ r α c t l').1) :
    Sees r α c t l₁ ↔ Sees r α c t l₂ :=
  (sees_iff_far hl hfar).trans (sees_iff_far hl hfar).symm

/-- **In a `Mixed` stretch, the leader with good views looks only at homecomings while some leader is far.** -/
theorem mixed_far_good {α c b : ℝ} {s T t : ℕ} {l l' : Fin w.1.n} (hG : SevenStartEnds.Seen r α c s T l)
    (h1 : s ≤ t) (h2 : t < T) (hL : LeadLooks r α c t l) (hl : Leads (SevenReturns.at_ r α c t) b l')
    (hfar : ¬ Near (SevenReturns.at_ r α c t l').1 b ∨ Outside b (SevenReturns.at_ r α c t l').1) :
    ∃ H, HomeAt w.1.n (Finset.univ.image (SevenReturns.at_ r α c t)) H :=
  (sees_iff_far hl hfar).1 (hG t h1 h2 hL)

/-- **In a `Mixed` stretch, the leader without good views never looks at a homecoming while some leader is far**; indeed
it never looks at a homecoming at all. -/
theorem mixed_far_bad {α c : ℝ} {s T t : ℕ} {l : Fin w.1.n} (hU : SevenStartEnds.Unseen r α c s T l)
    (h1 : s ≤ t) (h2 : t < T) (hL : LeadLooks r α c t l) :
    ¬ ∃ H, HomeAt w.1.n (Finset.univ.image (SevenReturns.at_ r α c t)) H :=
  fun h => hU t h1 h2 hL (.inl h)

/-- **No time with a far leader has *Looks* of both leaders of a `Mixed` stretch.** -/
theorem mixed_far_apart {α c b : ℝ} {s T t : ℕ} {l l' l'' : Fin w.1.n} (hG : SevenStartEnds.Seen r α c s T l)
    (hU : SevenStartEnds.Unseen r α c s T l') (h1 : s ≤ t) (h2 : t < T) (hL : LeadLooks r α c t l)
    (hL' : LeadLooks r α c t l') (hl : Leads (SevenReturns.at_ r α c t) b l'')
    (hfar : ¬ Near (SevenReturns.at_ r α c t l'').1 b ∨ Outside b (SevenReturns.at_ r α c t l'').1) : False :=
  mixed_far_bad hU h1 h2 hL' (mixed_far_good hG h1 h2 hL hl hfar)

end runs

end SevenStretch
