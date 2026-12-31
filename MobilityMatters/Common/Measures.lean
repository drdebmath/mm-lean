module

public import MobilityMatters.Common.Goals

@[expose] public section

/-!
# The measures

Every family of the survey is scored by a **measure**: the round at which the goal
is first met, the epoch in which it is met, the number of moves, the number of
bits of memory.  The measures of this file are the ones that every family
re-derives: the *time of first success* and the *worst-case time*.

The file `Common/Goals.lean` fixes the temporal vocabulary; this file fixes the
*measures* over it, and it fixes them **once**:

* `firstTime` is the round at which the predicate holds for the first time.  It is
  `Goals.FirstTime`, with the `Nat.find` lemmas already proved.
* `epochTime` is the epoch at which the predicate holds for the first time, when
  the rounds are grouped into epochs by a strictly increasing map.
* `worstTime` is the worst case, over the runs the model admits, of the time the
  goal takes.  It is `⊤` when there is no uniform bound: this is the measure
  `docs/proposal-s3-time-natinf.md` proposes for the `time` field of the models.

Nothing here changes `Model.time`: the proposal for that is a change of
semantics, and it is not part of this step.

Every family of the survey that is measured by the round at which its goal is
met names its measure after the goal (`CircleTime`, `GatherTime`, `ElectionTime`,
`BuildTime`, ...).  Those measures are `abbrev`s of `firstTime` -- the round at
which the goal is first met -- and their lemmas (`_spec`, `_le`, `_eq_zero`,
`_le_iff`) are the lemmas of this file, applied to the family.
-/

namespace MobilityMatters.Measures

open Classical
open MobilityMatters.Goals

set_option warning.simp.varHead false

variable {C : Type*}

/-! ## The time of first success -/

/-- The **time of first success**: the least round at which the predicate `P`
holds in the run `c`.  The hypothesis `h` is the promise that the predicate holds
in some round; without it there is no first success. -/
noncomputable def firstTime {P : C → Prop} {c : ℕ → C} (h : Reach P c) : ℕ :=
  Nat.find (p := fun t => P (c t)) h

/-- The predicate holds in the round of the first success. -/
@[simp] theorem firstTime_spec {P : C → Prop} {c : ℕ → C} {h : Reach P c} :
    P (c (firstTime h)) := by
  exact Nat.find_spec (p := fun t => P (c t)) (H := h)

/-- The first success is no later than any other success. -/
@[simp] theorem firstTime_le {P : C → Prop} {c : ℕ → C} {h : Reach P c} {t : ℕ}
    (ht : P (c t)) : firstTime h ≤ t := by
  exact Nat.find_min' (p := fun t => P (c t)) (H := h) ht

/-- The first success is in round `0` exactly when the predicate holds in round
`0`. -/
@[simp] theorem firstTime_eq_zero_iff {P : C → Prop} {c : ℕ → C} {h : Reach P c} :
    firstTime h = 0 ↔ P (c 0) := by
  constructor
  · intro h0
    have hs : P (c (firstTime h)) := firstTime_spec (h := h)
    rwa [h0] at hs
  · intro hp
    have hle : firstTime h ≤ 0 := firstTime_le (h := h) hp
    omega

/-- The first success is the least round at which the predicate holds: it is at most
`t` exactly when the predicate holds in some round at most `t`. -/
theorem firstTime_le_iff {P : C → Prop} {c : ℕ → C} {h : Reach P c} (t : ℕ) :
    firstTime h ≤ t ↔ ∃ s ≤ t, P (c s) :=
  Goals.FirstTime_le_iff t

/-- **Monotonicity of the time measure**: a stronger predicate is met no earlier than
a weaker one, so if `P` implies `Q` then the first success of `Q` is no later than
the first success of `P`. -/
theorem firstTime_mono {P Q : C → Prop} {c : ℕ → C} {hp : Reach P c} {hq : Reach Q c}
    (hPQ : ∀ cfg, P cfg → Q cfg) : firstTime hq ≤ firstTime hp :=
  Goals.FirstTime_mono hPQ

/-- `firstTime` is `Goals.FirstTime`: the two are the same function, and the
lemmmas above are the lemmas of `Goals.FirstTime`. -/
theorem firstTime_eq_FirstTime {P : C → Prop} {c : ℕ → C} {h : Reach P c} :
    firstTime h = Goals.FirstTime c P h := rfl

/-- `Goals.StopTime` -- the round at which every entity is stopped -- is the
`firstTime` of the predicate "every entity is stopped". -/
theorem stopTime_eq_firstTime {R : Type*} {c : ℕ → C} {stopped : C → R → Prop}
    {h : ∃ t, ∀ r, stopped (c t) r} :
    Goals.StopTime c stopped h
      = firstTime (P := fun x => ∀ r, stopped x r) (c := c) h := rfl

/-! ## The epochs -/

/-- An **epoch index**: the map from the rounds to the epochs.  It starts at `0`
and is strictly increasing, so that every round belongs to exactly one epoch and
the epochs are ordered. -/
def EpochIndex (ep : ℕ → ℕ) : Prop := ep 0 = 0 ∧ StrictMono ep

/-- The **epoch of the first success**: the epoch in which the predicate holds for
the first time. -/
noncomputable def epochTime {P : C → Prop} {c : ℕ → C} (ep : ℕ → ℕ) (h : Reach P c) : ℕ :=
  ep (firstTime h)

/-- The epoch of the first success is no later than the epoch of any success. -/
theorem epochTime_le {P : C → Prop} {c : ℕ → C} (ep : ℕ → ℕ) (hep : EpochIndex ep)
    {h : Reach P c} {t : ℕ} (ht : P (c t)) : epochTime ep h ≤ ep t := by
  exact StrictMono.monotone hep.2 (firstTime_le (h := h) ht)

/-! ## The worst-case time -/

/-- The **worst-case time** over the runs the model admits: the infimum of the
uniform bounds.  The run `e` is *admitted* when `admitted e` holds, and the goal
is met by the round `t` when `goalAt e t` holds.  A number `T` is a **uniform
bound** when every admitted run meets the goal by the round `T`.

The value is `⊤` when there is no uniform bound: this is what makes the measure
say that the time of the algorithm is unbounded, instead of saying `0` (which
every bound would satisfy). -/
noncomputable def worstTime {E : Type*} (admitted : E → Prop) (goalAt : E → ℕ → Prop) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : ∀ e, admitted e → ∃ t ≤ T, goalAt e t), (T : ℕ∞)

/-- **A uniform bound is an upper bound of the worst-case time.** -/
theorem worstTime_le {E : Type*} {admitted : E → Prop} {goalAt : E → ℕ → Prop} {T : ℕ}
    (h : ∀ e, admitted e → ∃ t ≤ T, goalAt e t) :
    worstTime admitted goalAt ≤ (T : ℕ∞) := by
  unfold worstTime
  refine (iInf_le
    (f := fun T' : ℕ => iInf (fun _ : (∀ e, admitted e → ∃ t ≤ T', goalAt e t) => (T' : ℕ∞))) T).trans ?_
  exact iInf_le
    (f := fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞)) h

/-- **A uniform bound is an upper bound of the worst-case time**: the same
statement, with the bound written out. -/
theorem worstTime_of_bound {E : Type*} (admitted : E → Prop) (goalAt : E → ℕ → Prop)
    {T : ℕ} (h : ∀ e, admitted e → ∃ t ≤ T, goalAt e t) :
    worstTime admitted goalAt ≤ (T : ℕ∞) :=
  worstTime_le h

/-- **When no run is admitted, the worst-case time is `0`**: the goal is met
vacuously, by every bound. -/
theorem worstTime_of_isEmpty {E : Type*} {admitted : E → Prop} {goalAt : E → ℕ → Prop}
    (h : ∀ e, ¬ admitted e) : worstTime admitted goalAt = 0 := by
  have hbound : ∀ T : ℕ, ∀ e, admitted e → ∃ t ≤ T, goalAt e t := by
    intro T e he
    exact absurd he (h e)
  have hinner : ∀ T : ℕ,
      iInf (fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞)) = (T : ℕ∞) := by
    intro T
    apply le_antisymm
    · exact iInf_le
        (f := fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞)) (hbound T)
    · exact le_iInf (f := fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞))
        (a := (T : ℕ∞)) (fun _ => le_rfl)
  have houter : iInf (fun T : ℕ => (T : ℕ∞)) = 0 := by
    apply le_antisymm
    · exact iInf_le (f := fun T : ℕ => (T : ℕ∞)) 0
    · exact le_iInf (f := fun T : ℕ => (T : ℕ∞)) (a := (0 : ℕ∞)) (fun T => by simp)
  unfold worstTime
  have key : (fun T : ℕ => iInf (fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞)))
      = fun T : ℕ => (T : ℕ∞) := by
    funext T
    exact hinner T
  rw [key]
  exact houter

/-- **When there is no uniform bound, the worst-case time is `⊤`**: the time of
the algorithm is unbounded. -/
theorem worstTime_eq_top {E : Type*} {admitted : E → Prop} {goalAt : E → ℕ → Prop}
    (h : ∀ T : ℕ, ¬ (∀ e, admitted e → ∃ t ≤ T, goalAt e t)) :
    worstTime admitted goalAt = ⊤ := by
  have hinner : ∀ T : ℕ,
      iInf (fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞)) = ⊤ := by
    intro T
    apply le_antisymm
    · exact le_top
    · exact le_iInf (f := fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞))
        (a := ⊤) (fun i => absurd i (h T))
  have houter : iInf (fun _ : ℕ => (⊤ : ℕ∞)) = ⊤ := by
    apply le_antisymm
    · exact le_top
    · exact le_iInf (f := fun _ : ℕ => (⊤ : ℕ∞)) (a := ⊤) (fun _ => le_top)
  unfold worstTime
  have key : (fun T : ℕ => iInf (fun _ : (∀ e, admitted e → ∃ t ≤ T, goalAt e t) => (T : ℕ∞)))
      = fun _ : ℕ => (⊤ : ℕ∞) := by
    funext T
    exact hinner T
  rw [key]
  exact houter

/-- A natural number is a uniform deadline when every admitted execution meets
the goal by that round. -/
def UniformTimeBound {E : Type*} (admitted : E → Prop) (goalAt : E → ℕ → Prop)
    (T : ℕ) : Prop :=
  ∀ e, admitted e → ∃ t ≤ T, goalAt e t

/-- Uniform deadlines are upward closed. -/
theorem UniformTimeBound.mono {E : Type*} {admitted : E → Prop}
    {goalAt : E → ℕ → Prop} {S T : ℕ} (h : UniformTimeBound admitted goalAt S)
    (hST : S ≤ T) : UniformTimeBound admitted goalAt T := by
  intro e he
  obtain ⟨t, ht, hgoal⟩ := h e he
  exact ⟨t, ht.trans hST, hgoal⟩

/-- The worst-case time is top exactly when there is no uniform natural-number
deadline. This also handles the empty execution class: every natural number is
then a uniform deadline, and the worst-case time is zero. -/
theorem worstTime_eq_top_iff {E : Type*} {admitted : E → Prop}
    {goalAt : E → ℕ → Prop} :
    worstTime admitted goalAt = ⊤ ↔
      ∀ T : ℕ, ¬ UniformTimeBound admitted goalAt T := by
  constructor
  · intro htop T hbound
    have hle := worstTime_le hbound
    rw [htop] at hle
    exact (not_lt_of_ge hle) (ENat.natCast_lt_top T)
  · exact worstTime_eq_top

/-- If a uniform deadline exists, `worstTime` is the least one, represented by
`Nat.find`. The proof uses the infimum definition directly; in particular, it
does not assume that any execution reaches the goal when the admitted class is
empty. -/
theorem worstTime_eq_natFind {E : Type*} {admitted : E → Prop}
    {goalAt : E → ℕ → Prop} (hbound : ∃ T, UniformTimeBound admitted goalAt T) :
    worstTime admitted goalAt =
      (Nat.find hbound : ℕ∞) ∧
      UniformTimeBound admitted goalAt (Nat.find hbound) ∧
      ∀ T, UniformTimeBound admitted goalAt T → Nat.find hbound ≤ T := by
  have hspec := Nat.find_spec hbound
  have hmin : ∀ T, UniformTimeBound admitted goalAt T → Nat.find hbound ≤ T :=
    fun T hT => Nat.find_min' hbound hT
  constructor
  · unfold worstTime
    apply le_antisymm
    · exact (iInf_le
        (f := fun T : ℕ => iInf
          (fun _ : UniformTimeBound admitted goalAt T => (T : ℕ∞)))
        (Nat.find hbound)).trans
        (iInf_le (f := fun _ : UniformTimeBound admitted goalAt (Nat.find hbound) =>
          (Nat.find hbound : ℕ∞)) hspec)
    · apply le_iInf
      intro T
      apply le_iInf
      intro hT
      exact_mod_cast hmin T hT
  · exact ⟨hspec, hmin⟩

/-- The worst-case time is at most `T` exactly when `T` is a uniform deadline.
For the reverse implication, finiteness of the infimum supplies a least natural
deadline, and upward closure carries that deadline to `T`. -/
theorem worstTime_le_iff {E : Type*} {admitted : E → Prop}
    {goalAt : E → ℕ → Prop} {T : ℕ} :
    worstTime admitted goalAt ≤ (T : ℕ∞) ↔ UniformTimeBound admitted goalAt T := by
  constructor
  · intro hle
    have hex : ∃ S, UniformTimeBound admitted goalAt S := by
      by_contra hnone
      have htop := worstTime_eq_top_iff.mpr (by
        intro S hS
        exact hnone ⟨S, hS⟩)
      rw [htop] at hle
      exact (not_lt_of_ge hle) (ENat.natCast_lt_top T)
    obtain ⟨hEq, hminBound, hmin⟩ := worstTime_eq_natFind hex
    have hcast : (Nat.find hex : ℕ∞) ≤ (T : ℕ∞) := by simpa [hEq] using hle
    have hNat : Nat.find hex ≤ T := ENat.natCast_le_natCast.mp hcast
    exact hminBound.mono hNat
  · exact worstTime_le

end MobilityMatters.Measures
