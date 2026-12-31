module

public import MobilityMatters.Assemble.PlaneEventModel
public import MobilityMatters.Plane.LCM
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# The global abstraction of event runs, for any rule (with a frame-dependent bit)

`proof/gathering-lights-async.md` §8, step 2.  The rule-independent part of `LightsSimEvents`,
for any team `n`, any light type `L` and any rule `out : snapshot → robot → Bool → light × target`
given in global coordinates.  The `Bool` is a bit the robot's frame fixes at the *Look* (a
frame-dependent tie-break of the program; `Nakai.pn`).  Positions, lights, and per robot idle / a
snapshot (with the travel and the bit) / a target; the target of a *Compute* is the non-rigid stop
`stopPoint` on the way to the rule's destination.
-/

namespace MobilityMatters.Survey.Gathering.EventAbs

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents

set_option linter.unusedSectionVars false

variable {n : ℕ} {L : Type}

/-- A snapshot in global coordinates. -/
abbrev Snap (n : ℕ) (L : Type) := Fin n → P × L

/-- The global phase of a robot. -/
inductive GPh (n : ℕ) (L : Type) where
  | idle : GPh n L
  | looked (τ : ℝ) (b : Bool) (cf : Snap n L) : GPh n L
  | moving (y : P) : GPh n L

/-- The global state. -/
structure GS (n : ℕ) (L : Type) where
  pos : Fin n → P
  lt : Fin n → L
  ph : Fin n → GPh n L

/-- The current snapshot. -/
def cur (g : GS n L) : Snap n L := fun j => (g.pos j, g.lt j)

variable (out : Snap n L → Fin n → Bool → L × P)

/-- **The global effect of an event** (`tr`, `bit`: the travel and the bit the adversary's frame
gives at a *Look*). -/
noncomputable def gstep (g : GS n L) (tr : Fin n → ℝ) (bit : Fin n → Bool) : Ev n P → GS n L
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked (tr i) (bit i) (cur g)) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked τ b cf =>
      { g with lt := Function.update g.lt i (out cf i b).1
               ph := Function.update g.ph i (.moving (stopPoint (cf i).1 (out cf i b).2 τ 1)) }
    | _ => g
  | .progress i q =>
    match g.ph i with
    | .moving y => if q ∈ segment ℝ (g.pos i) y then
        { g with pos := Function.update g.pos i q } else g
    | _ => g
  | .arrive i =>
    match g.ph i with
    | .moving y => { g with pos := Function.update g.pos i y
                            ph := Function.update g.ph i .idle }
    | _ => g

/-! ## One robot across an event -/

variable {out}

theorem gstep_ph_idle {g : GS n L} {tr : Fin n → ℝ} {bit : Fin n → Bool} {e : Ev n P} {j : Fin n}
    (h : g.ph j = .idle) :
    (gstep out g tr bit e).ph j = .idle ∨
      (e = .look j ∧ (gstep out g tr bit e).ph j = .looked (tr j) (bit j) (cur g)) := by
  cases e with
  | idle => exact Or.inl h
  | look i =>
    by_cases hij : i = j
    · subst hij; right; refine ⟨rfl, ?_⟩; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | compute i =>
    by_cases hij : i = j
    · subst hij; left; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | progress i q =>
    left; cases hp : g.ph i <;> simp [gstep, hp, h] <;> split_ifs <;> simp [h]
  | arrive i =>
    by_cases hij : i = j
    · subst hij; left; simp [gstep, h]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

theorem gstep_ph_looked {g : GS n L} {tr : Fin n → ℝ} {bit : Fin n → Bool} {e : Ev n P}
    {j : Fin n} {τ : ℝ} {b : Bool} {cf : Snap n L} (h : g.ph j = .looked τ b cf) :
    (gstep out g tr bit e).ph j = .looked τ b cf ∨ e = .compute j := by
  cases e with
  | idle => exact Or.inl h
  | look i =>
    left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | compute i =>
    by_cases hij : i = j
    · subst hij; right; rfl
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  | progress i q =>
    left; cases hp : g.ph i <;> simp [gstep, hp, h] <;> split_ifs <;> simp [h]
  | arrive i =>
    left
    by_cases hij : i = j
    · subst hij; simp [gstep, h]
    · cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij), h]

theorem gstep_lt {g : GS n L} {tr : Fin n → ℝ} {bit : Fin n → Bool} {e : Ev n P} (j : Fin n) :
    (gstep out g tr bit e).lt j = g.lt j ∨ ∃ τ b cf, e = .compute j ∧ g.ph j = .looked τ b cf ∧
      (gstep out g tr bit e).lt j = (out cf j b).1 := by
  cases e with
  | idle => exact Or.inl rfl
  | look i => left; cases hp : g.ph i <;> simp [gstep, hp]
  | compute i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | looked τ b cf => right; exact ⟨τ, b, cf, rfl, rfl, by simp [gstep, hp]⟩
      | idle => left; simp [gstep, hp]
      | moving y => left; simp [gstep, hp]
    · left; cases hp : g.ph i <;> simp [gstep, hp, Function.update_of_ne (Ne.symm hij)]
  | progress i q => left; cases hp : g.ph i <;> simp [gstep, hp] <;> split_ifs <;> rfl
  | arrive i => left; cases hp : g.ph i <;> simp [gstep, hp]

theorem gstep_arrive_idle {g : GS n L} {tr : Fin n → ℝ} {bit : Fin n → Bool} {j : Fin n} {y : P}
    (h : g.ph j = .moving y) : (gstep out g tr bit (.arrive j)).ph j = .idle := by
  simp [gstep, h]

theorem gstep_compute_lt {g : GS n L} {tr : Fin n → ℝ} {bit : Fin n → Bool} {j : Fin n} {τ : ℝ}
    {b : Bool} {cf : Snap n L} (h : g.ph j = .looked τ b cf) :
    (gstep out g tr bit (.compute j)).lt j = (out cf j b).1 := by
  simp [gstep, h]

theorem gstep_compute_ph {g : GS n L} {tr : Fin n → ℝ} {bit : Fin n → Bool} {j : Fin n} {τ : ℝ}
    {b : Bool} {cf : Snap n L} (h : g.ph j = .looked τ b cf) :
    (gstep out g tr bit (.compute j)).ph j = .moving (stopPoint (cf j).1 (out cf j b).2 τ 1) := by
  simp [gstep, h]

/-! ## Runs -/

variable (out)

/-- **A fair run of the global abstraction.** -/
structure IsRun (g : ℕ → GS n L) (tr : ℕ → Fin n → ℝ) (bit : ℕ → Fin n → Bool)
    (ev : ℕ → Ev n P) : Prop where
  step : ∀ t, g (t + 1) = gstep out (g t) (tr t) (bit t) (ev t)
  fair : ∀ i T, ∃ t ≥ T, ev t = .arrive i ∧ ∃ y, (g t).ph i = .moving y

variable {out} {g : ℕ → GS n L} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool} {ev : ℕ → Ev n P}
  (hR : IsRun out g tr bit ev)
include hR

theorem compute_after {i : Fin n} {τ : ℝ} {b : Bool} {cf : Snap n L} {y : P} :
    ∀ k s, (g s).ph i = .looked τ b cf → (g (s + k)).ph i = .moving y →
      ∃ c, s ≤ c ∧ c < s + k ∧ (g c).ph i = .looked τ b cf ∧ ev c = .compute i := by
  intro k
  induction k with
  | zero => intro s hs hb; rw [Nat.add_zero, hs] at hb; cases hb
  | succ k ih =>
    intro s hs hb
    rcases gstep_ph_looked (out := out) (tr := tr s) (bit := bit s) (e := ev s) hs with h | h
    · rw [← hR.step] at h
      obtain ⟨c, h1, h2, h3, h4⟩ := ih (s + 1) h (by rw [show s + 1 + k = s + (k + 1) by ring]; exact hb)
      exact ⟨c, by omega, by omega, h3, h4⟩
    · exact ⟨s, le_rfl, by omega, hs, h⟩

theorem look_then_compute {i : Fin n} {y : P} :
    ∀ k a, (g a).ph i = .idle → (g (a + k)).ph i = .moving y →
      ∃ l c, a ≤ l ∧ l < c ∧
        (g c).ph i = .looked (tr l i) (bit l i) (cur (g l)) ∧ ev c = .compute i := by
  intro k
  induction k with
  | zero => intro a ha hb; rw [Nat.add_zero, ha] at hb; cases hb
  | succ k ih =>
    intro a ha hb
    rcases gstep_ph_idle (out := out) (tr := tr a) (bit := bit a) (e := ev a) ha with h | ⟨-, h⟩
    · rw [← hR.step] at h
      obtain ⟨l, c, h1, h2, h3, h4⟩ :=
        ih (a + 1) h (by rw [show a + 1 + k = a + (k + 1) by ring]; exact hb)
      exact ⟨l, c, by omega, h2, h3, h4⟩
    · rw [← hR.step] at h
      obtain ⟨c, h1, h2, h3, h4⟩ := compute_after hR k (a + 1) h
        (by rw [show a + 1 + k = a + (k + 1) by ring]; exact hb)
      exact ⟨a, c, le_rfl, by omega, h3, h4⟩

/-- **Every robot keeps looking and computing**: after any time, it looks and then computes on
that snapshot. -/
theorem activity (i : Fin n) (T : ℕ) :
    ∃ l c, T ≤ l ∧ l < c ∧
      (g c).ph i = .looked (tr l i) (bit l i) (cur (g l)) ∧ ev c = .compute i := by
  obtain ⟨t₁, ht₁, he₁, y₁, hy₁⟩ := hR.fair i T
  have hidle : (g (t₁ + 1)).ph i = .idle := by rw [hR.step, he₁]; exact gstep_arrive_idle hy₁
  obtain ⟨t₂, ht₂, -, y₂, hy₂⟩ := hR.fair i (t₁ + 1)
  obtain ⟨l, c, h1, h2, h3, h4⟩ := look_then_compute hR (t₂ - (t₁ + 1)) (t₁ + 1) hidle
    (by rw [show t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ by omega]; exact hy₂)
  exact ⟨l, c, by omega, h2, h3, h4⟩

/-- The light after a *Compute*. -/
theorem light_after {i : Fin n} {c : ℕ} {τ : ℝ} {b : Bool} {cf : Snap n L}
    (h1 : (g c).ph i = .looked τ b cf) (h2 : ev c = .compute i) :
    (g (c + 1)).lt i = (out cf i b).1 := by
  rw [hR.step, h2]; exact gstep_compute_lt h1

/-- The target after a *Compute*. -/
theorem target_after {i : Fin n} {c : ℕ} {τ : ℝ} {b : Bool} {cf : Snap n L}
    (h1 : (g c).ph i = .looked τ b cf) (h2 : ev c = .compute i) :
    (g (c + 1)).ph i = .moving (stopPoint (cf i).1 (out cf i b).2 τ 1) := by
  rw [hR.step, h2]; exact gstep_compute_ph h1

/-- How a light changes between two times: only by a *Compute* of the robot. -/
theorem light_step (t : ℕ) (j : Fin n) :
    (g (t + 1)).lt j = (g t).lt j ∨
      ∃ τ b cf, (g t).ph j = .looked τ b cf ∧ (g (t + 1)).lt j = (out cf j b).1 := by
  rcases gstep_lt (out := out) (g := g t) (tr := tr t) (bit := bit t) (e := ev t) j with
    h | ⟨τ, b, cf, -, hph, h⟩
  · left; rw [hR.step, h]
  · right; exact ⟨τ, b, cf, hph, by rw [hR.step, h]⟩

end MobilityMatters.Survey.Gathering.EventAbs
