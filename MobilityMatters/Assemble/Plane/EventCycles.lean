module

public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# Cycles of an event run: the shared lemmas (hub task #6489)

One version of the four lemmas about idle robots and cycles of an event run `ERun`, which were
stated in `Convergence/AsyncTime.lean`, copied in `Convergence/Rows/LimitedAsyncKirkpatrick.lean`
and (as `ep_*`) in `Rows/LightsAsyncOneAxis/Poudel2021FaultTolerant/Epochs.lean`.

| source | Lean name | status |
|---|---|---|
| an event other than the own *Look* keeps an idle robot idle | `ERun.phase_idle_succ` | PROVED |
| a robot idle at `s`, not idle at `b`, looked in between | `ERun.exists_looks_of_idle` | PROVED |
| a completed cycle leaves the robot idle | `ERun.phase_idle_of_completes` | PROVED |
| infinitely many completions give a full cycle after every time | `ERun.cycle_of_completes`, `ERun.cycle_of_fair` | PROVED |
-/

namespace MobilityMatters.Assemble.PlaneEvents

variable {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
  {alg : MobilityMatters.Common.Algorithm sys S} {paths : Paths sys}

/-- An event of another robot, or an event of robot `i` other than its *Look*, leaves an idle
robot `i` idle. -/
theorem ERun.phase_idle_succ (r : ERun sys alg paths) {t : ℕ} {i : Fin n}
    (hi : (r.state t).phase i = .idle) (hev : r.ev t ≠ .look i) :
    (r.state (t + 1)).phase i = .idle := by
  show ((r.state t).run alg paths (r.adv t) (r.ev t)).phase i = .idle
  generalize r.state t = s at hi
  generalize r.ev t = e at hev
  cases e with
  | idle => exact hi
  | look j =>
    have hji : j ≠ i := fun h => hev (h ▸ rfl)
    simp only [EState.run]
    split
    · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | compute j =>
    simp only [EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp_all
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | progress j q =>
    simp only [EState.run]
    split
    · split
      · exact hi
      · exact hi
    · exact hi
  | arrive j =>
    simp only [EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi

/-- A robot that is idle at time `s` and not idle at time `b` looks at some time of
`s, …, b - 1`. -/
theorem ERun.exists_looks_of_idle (r : ERun sys alg paths) {s : ℕ} {i : Fin n}
    (hs : (r.state s).phase i = .idle) :
    ∀ b, s ≤ b → (r.state b).phase i ≠ .idle → ∃ a, s ≤ a ∧ a < b ∧ r.Looks a i := by
  intro b hsb
  induction b, hsb using Nat.le_induction with
  | base => exact fun h => absurd hs h
  | succ b hsb ih =>
    intro hb
    by_cases hb' : (r.state b).phase i = .idle
    · by_cases hev : r.ev b = .look i
      · exact ⟨b, hsb, Nat.lt_succ_self b, hev, hb'⟩
      · exact absurd (r.phase_idle_succ hb' hev) hb
    · obtain ⟨a, h1, h2, h3⟩ := ih hb'
      exact ⟨a, h1, Nat.lt_succ_of_lt h2, h3⟩

/-- After it completes a cycle, a robot is idle. -/
theorem ERun.phase_idle_of_completes (r : ERun sys alg paths) {b : ℕ} {i : Fin n}
    (h : r.Completes b i) : (r.state (b + 1)).phase i = .idle := by
  obtain ⟨hev, y, hy⟩ := h
  show ((r.state b).run alg paths (r.adv b) (r.ev b)).phase i = .idle
  rw [hev]
  simp only [EState.run, hy]
  simp

/-- A robot that completes cycles at arbitrarily late times has a full cycle (a *Look*, then a
completion) after every time. -/
theorem ERun.cycle_of_completes (r : ERun sys alg paths) {i : Fin n}
    (hfair : ∀ T, ∃ t ≥ T, r.Completes t i) (s : ℕ) :
    ∃ a b, s ≤ a ∧ a ≤ b ∧ r.Looks a i ∧ r.Completes b i := by
  obtain ⟨b₁, hb₁, hc₁⟩ := hfair s
  obtain ⟨b₂, hb₂, hc₂⟩ := hfair (b₁ + 1)
  have hidle := r.phase_idle_of_completes hc₁
  have hmov : (r.state b₂).phase i ≠ .idle := by
    obtain ⟨-, y, hy⟩ := hc₂
    rw [hy]; exact fun h => by cases h
  obtain ⟨a, ha₁, ha₂, ha⟩ := r.exists_looks_of_idle hidle b₂ hb₂ hmov
  exact ⟨a, b₂, by omega, ha₂.le, ha, hc₂⟩

/-- **A fair run has a full cycle of every robot after every time**. -/
theorem ERun.cycle_of_fair (r : ERun sys alg paths) (hfair : r.Fair) (i : Fin n) (s : ℕ) :
    ∃ a b, s ≤ a ∧ a ≤ b ∧ r.Looks a i ∧ r.Completes b i :=
  r.cycle_of_completes (hfair i) s

end MobilityMatters.Assemble.PlaneEvents
