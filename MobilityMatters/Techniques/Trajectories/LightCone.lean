module

public import MobilityMatters.Techniques.Trajectories.Hits

@[expose] public section

/-!
# The light cone of face-to-face news

Two runs `γa`, `γb` of a team of `k` unit-speed robots, from the same start, with the exits
`va` and `vb`, first found (in their own runs) at the times `Fa` and `Fb`.  The causality
condition of face-to-face communication says: robot `i` may move differently in the two runs
at the time `s` only if some robot `j` has been at an exit (at `va` in run `a`, or at `vb` in
run `b`) by a time `u ≤ s` and then met `i` between `u` and `s`, or `j = i`.

Three readings of "met" are in play (`proof/search-commok-repair.md`):
* `F2FCausalSameRun`: the meeting is in the run of the discovery -- what the generated
  `CommOk .f2f` says since 10 November 2026;
* `F2FCausalCrossRun`: the meeting is in run `a`, the discovery in either run -- what the
  generated `CommOk .f2f` said before;
* `F2FCausal`: the meeting is in either run, the discovery in either run -- the weakest; both
  others imply it (`F2FCausal.of_sameRun`, `F2FCausal.of_crossRun`).  **The cone lemma is
  proved under `F2FCausal`**, so it holds for the strategies of either model.

**The cone lemma** (`cone_lemma`, `agree_or_cone`).  At every time `s` at which robot `i`
moves differently, its position `p` in run `a` lies in the light cone of one of the two
discoveries: `dist p va ≤ s - Fa` or `dist p vb ≤ s - Fb`.  The news travels at unit speed
from the place and the time of a discovery.

The proof is by the first divergence time `D i` of every robot (the infimum of the times it
moves differently), by induction over the robots ordered by `D` (a robot that diverges
because it met a robot `j` that diverged earlier inherits the cone of `j`), and by a limit
`ε → 0` at `D i` (`step_bound`).  A witness `j` whose meeting and discovery are in the same
run is directly in the cone of that run's exit (the positions of `i` in the two runs agree at
`D i`).  A witness that has found the exit of one run but met `i` in the other has either
moved the same way in both runs up to the discovery (then it was at that exit in both), or it
diverged by then, and is covered by the induction or, when it diverged at about the same
time, by the limit.

The lemma holds for every team; the face-to-face lower bounds of `FaceToFaceLower.lean` use
it on the vertices of the triangle and the corners of the square.
-/

namespace MobilityMatters.Survey.EvacuationRows.Cone

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

section Lip

/-- A unit-speed trajectory moves at most `|t₁ - t₂|` between two times. -/
theorem lip_abs {γ : ℝ → E} (h : SpeedBounded 1 γ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (γ s) (γ t) ≤ |s - t| := by
  rcases le_total s t with hst | hst
  · have := h s t hs hst
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have := h t s ht hst
    rw [dist_comm, abs_of_nonneg (by linarith)]
    linarith

/-- **Unit-speed Lipschitz bound (forward form).**  If `γ` is unit-speed and `0 ≤ s ≤ t`, then the distance between its positions at `s` and `t` is at most `t - s`.  This is the forward-time half of `lip_abs` and is used to propagate a position estimate along a trajectory between two times. -/
theorem lip_le {γ : ℝ → E} (h : SpeedBounded 1 γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (γ t) (γ s) ≤ t - s := by
  rw [dist_comm]
  have := h s t hs hst
  linarith

end Lip

variable {k : ℕ} (γa γb : Fin k → ℝ → E) (va vb : E) (Fa Fb : ℝ)

/-- The **light cones** of the two discoveries. -/
def InCone (p : E) (s : ℝ) : Prop := dist p va ≤ s - Fa ∨ dist p vb ≤ s - Fb

/-- The **face-to-face causality** of two runs, in its weakest reading: the meeting in one of
the two runs, the discovery in one of the two runs.  The cone lemma needs no more. -/
def F2FCausal : Prop :=
  ∀ (i : Fin k) (s : ℝ), γa i s ≠ γb i s → ∃ (j : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
    (FaceToFace γa j i u s ∨ FaceToFace γb j i u s) ∧
    ((∃ h, 0 ≤ h ∧ h ≤ u ∧ γa j h = va) ∨ (∃ h, 0 ≤ h ∧ h ≤ u ∧ γb j h = vb))

/-- The face-to-face causality **in the run of the discovery**: what the generated
`CommOk .f2f` says (since 10 November 2026). -/
def F2FCausalSameRun : Prop :=
  ∀ (i : Fin k) (s : ℝ), γa i s ≠ γb i s → ∃ (j : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
    ((FaceToFace γa j i u s ∧ ∃ h, 0 ≤ h ∧ h ≤ u ∧ γa j h = va) ∨
      (FaceToFace γb j i u s ∧ ∃ h, 0 ≤ h ∧ h ≤ u ∧ γb j h = vb))

/-- The face-to-face causality of the **former** generated condition: the meeting in run
`a`, the discovery in either run. -/
def F2FCausalCrossRun : Prop :=
  ∀ (i : Fin k) (s : ℝ), γa i s ≠ γb i s → ∃ (j : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
    FaceToFace γa j i u s ∧
    ((∃ h, 0 ≤ h ∧ h ≤ u ∧ γa j h = va) ∨ (∃ h, 0 ≤ h ∧ h ≤ u ∧ γb j h = vb))

/-- The times at which robot `i` moves differently in the two runs. -/
def divSet (i : Fin k) : Set ℝ := {s | 0 ≤ s ∧ γa i s ≠ γb i s}

/-- The **first divergence time** of robot `i`. -/
noncomputable def divTime (i : Fin k) : ℝ := sInf (divSet γa γb i)

variable {γa γb va vb Fa Fb}

/-- **The generated condition implies the weakest reading.** -/
theorem F2FCausal.of_sameRun (h : F2FCausalSameRun γa γb va vb) : F2FCausal γa γb va vb := by
  intro i s hne
  obtain ⟨j, u, hu0, hus, ⟨hm, hf⟩ | ⟨hm, hf⟩⟩ := h i s hne
  · exact ⟨j, u, hu0, hus, Or.inl hm, Or.inl hf⟩
  · exact ⟨j, u, hu0, hus, Or.inr hm, Or.inr hf⟩

/-- **The former condition implies the weakest reading.** -/
theorem F2FCausal.of_crossRun (h : F2FCausalCrossRun γa γb va vb) :
    F2FCausal γa γb va vb := by
  intro i s hne
  obtain ⟨j, u, hu0, hus, hm, hf⟩ := h i s hne
  exact ⟨j, u, hu0, hus, Or.inl hm, hf⟩

/-- **Cone monotonicity in time.**  If `p` is in the light cone of one of the two discoveries at time `s` and `q` is at most `t - s` from `p` (`dist q p ≤ t - s`), then `q` is in the cone at time `t`.  Hypotheses: `h` places `p` within the cone bound at `s`; `hpq` is a unit-speed-style displacement bound.  Consequence: the cone conclusion at an earlier time (e.g. the first divergence) transports forward to later times, which is how `cone_lemma` gets its bound at time `s` from the bound at `divTime`. -/
theorem cone_mono {p q : E} {s t : ℝ} (h : InCone va vb Fa Fb p s) (hpq : dist q p ≤ t - s) :
    InCone va vb Fa Fb q t := by
  rcases h with h | h
  · left
    have := dist_triangle q p va
    linarith
  · right
    have := dist_triangle q p vb
    linarith

/-- **The first divergence time is nonnegative.**  `divTime γa γb i`, the infimum of the times at which robot `i` moves differently in the two runs, is `≥ 0` because `divSet` only contains times `≥ 0`.  Hypotheses: none beyond the definition of `divSet`.  Consequence: `divTime` is a valid time to evaluate the runs at, and `divTime_le` can be applied. -/
theorem divTime_nonneg (i : Fin k) : 0 ≤ divTime γa γb i :=
  Real.sInf_nonneg (fun _ h => h.1)

/-- **Any divergence time is an upper bound for the first divergence time.**  If `s` is a time at which robot `i` moves differently (`s ∈ divSet`), then `divTime γa γb i ≤ s`.  Hypotheses: `hs` places `s` in `divSet`.  Consequence: a divergence at `s` lets downstream proofs bound `divTime` by `s` (used e.g. in `cone_lemma` and `agree_or_cone`). -/
theorem divTime_le {i : Fin k} {s : ℝ} (hs : s ∈ divSet γa γb i) : divTime γa γb i ≤ s :=
  csInf_le ⟨0, fun _ h => h.1⟩ hs

/-- **The runs agree strictly before the first divergence.**  If `0 ≤ t < divTime γa γb i`, then robot `i` moves the same way in both runs at time `t`.  Hypotheses: `ht0` nonnegativity and `ht` strict inequality against the first divergence time.  Consequence: positions in the two runs are interchangeable before the first divergence (used by `agree_upto` and the induction step). -/
theorem agree_below {i : Fin k} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < divTime γa γb i) :
    γa i t = γb i t := by
  by_contra hne
  have := divTime_le (γa := γa) (γb := γb) ⟨ht0, hne⟩
  linarith

/-- **The runs agree at the first divergence time.**  Under unit-speed bounds and equal initial positions, robot `i` is at the same point in both runs at `divTime γa γb i` (including the case `divTime = 0`).  Hypotheses: `hsa`, `hsb` (unit speed of every robot in both runs) and `h0` (equal positions at time 0).  Consequence: the position at the first divergence is a single well-defined point, used throughout the cone argument. -/
theorem agree_at (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0) (i : Fin k) :
    γa i (divTime γa γb i) = γb i (divTime γa γb i) := by
  rcases (divTime_nonneg (γa := γa) (γb := γb) i).lt_or_eq with hpos | hzero
  · exact agree_at_limit (hsa i) (hsb i) hpos (fun s hs0 hs => agree_below hs0 hs)
  · rw [← hzero]
    exact h0 i

/-- **The runs agree up to and including the first divergence.**  Under unit-speed bounds and equal initial positions, for `0 ≤ t ≤ divTime γa γb i`, robot `i` is at the same point in both runs.  Hypotheses: `hsa`, `hsb`, `h0`, plus `ht0` and `ht`.  Consequence: positions in the two runs are interchangeable on `[0, divTime]`, the basic agreement fact used by the cone proof and the limit step. -/
theorem agree_upto (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0) {i : Fin k} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ divTime γa γb i) : γa i t = γb i t := by
  rcases ht.lt_or_eq with hlt | heq
  · exact agree_below ht0 hlt
  · rw [heq]
    exact agree_at hsa hsb h0 i

/-- From `∀ ε > 0, X ≤ a + 4ε ∨ Y ≤ b + 4ε`, the limit. -/
theorem or_limit {X a Y b : ℝ} (h : ∀ ε > 0, X ≤ a + 4 * ε ∨ Y ≤ b + 4 * ε) :
    X ≤ a ∨ Y ≤ b := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  have hε : 0 < min (X - a) (Y - b) / 8 := by
    have := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
    positivity
  rcases h _ hε with h3 | h3
  · have := min_le_left (X - a) (Y - b)
    linarith
  · have := min_le_right (X - a) (Y - b)
    linarith

/-- The robot `i` is **good** when, if it ever diverges, its first divergence is in a
cone. -/
def Good (i : Fin k) : Prop :=
  (divSet γa γb i).Nonempty → InCone va vb Fa Fb (γa i (divTime γa γb i)) (divTime γa γb i)

/-- **The estimate of the step.**  Let `D` be the first divergence time of robot `i` and
`P` its position then (the same in both runs).  A robot `j` that met `i` at a time `m < D + ε`
in a run `ρ` (one of the two), and that was at the exit `v` of the run `σ` (one of the two,
opened at `F`) at a time `h ≤ m`, puts `P` within `4ε` of the cone of one of the exits --
provided the robots that diverged before `i` are good. -/
theorem step_bound (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (i : Fin k)
    (hprev : ∀ j, divTime γa γb j < divTime γa γb i →
      Good (γa := γa) (γb := γb) (va := va) (vb := vb) (Fa := Fa) (Fb := Fb) j)
    {ρ σ : Fin k → ℝ → E} (hρ : ρ = γa ∨ ρ = γb) {v : E} {F : ℝ}
    (hvF : (σ = γa ∧ v = va ∧ F = Fa) ∨ (σ = γb ∧ v = vb ∧ F = Fb))
    {ε : ℝ} (hε : 0 < ε) {j : Fin k} {h m : ℝ} (hh0 : 0 ≤ h) (hhm : h ≤ m)
    (hmε : m < divTime γa γb i + ε) (hmeet : ρ j m = ρ i m) (hfound : σ j h = v) :
    dist (γa i (divTime γa γb i)) va ≤ divTime γa γb i - Fa + 4 * ε ∨
      dist (γa i (divTime γa γb i)) vb ≤ divTime γa γb i - Fb + 4 * ε := by
  set δ := divTime γa γb i with hδ
  have hδ0 : 0 ≤ δ := divTime_nonneg i
  have hσ : σ = γa ∨ σ = γb := by
    rcases hvF with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hρs : ∀ x, SpeedBounded 1 (ρ x) := by
    rcases hρ with rfl | rfl
    · exact hsa
    · exact hsb
  have hσs : ∀ x, SpeedBounded 1 (σ x) := by
    rcases hσ with rfl | rfl
    · exact hsa
    · exact hsb
  have hρag : ∀ x t, 0 ≤ t → t ≤ divTime γa γb x → ρ x t = γa x t := by
    intro x t ht htx
    rcases hρ with rfl | rfl
    · rfl
    · exact (agree_upto hsa hsb h0 ht htx).symm
  have hσag : ∀ x t, 0 ≤ t → t ≤ divTime γa γb x → σ x t = γa x t := by
    intro x t ht htx
    rcases hσ with rfl | rfl
    · rfl
    · exact (agree_upto hsa hsb h0 ht htx).symm
  have hdiv : ∀ x t, 0 ≤ t → ρ x t ≠ σ x t → t ∈ divSet γa γb x := by
    intro x t ht hne
    refine ⟨ht, fun heq => hne ?_⟩
    rcases hρ with rfl | rfl <;> rcases hσ with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl
  have hm0 : 0 ≤ m := hh0.trans hhm
  have hP : ρ i δ = γa i δ := hρag i δ hδ0 le_rfl
  have hPm : dist (γa i δ) (ρ j m) ≤ |δ - m| := by
    rw [hmeet, ← hP]
    exact lip_abs (hρs i) hδ0 hm0
  have habs : |δ - m| + m ≤ δ + 2 * ε := by
    rcases le_total m δ with hle | hle
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  -- the generic case: `j` at time `m` (in run `ρ`) is in the cone of `v'`, opened at `F'`
  have generic : ∀ (v' : E) (F' : ℝ), dist (ρ j m) v' ≤ m - F' →
      dist (γa i δ) v' ≤ δ - F' + 2 * ε := by
    intro v' F' hv'
    have := dist_triangle (γa i δ) (ρ j m) v'
    linarith
  have hF : F ≤ h := by
    rcases hvF with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hFa j h hh0 hfound
    · exact hFb j h hh0 hfound
  have side : dist (γa i δ) v ≤ δ - F + 4 * ε →
      dist (γa i δ) va ≤ δ - Fa + 4 * ε ∨ dist (γa i δ) vb ≤ δ - Fb + 4 * ε := by
    intro hd
    rcases hvF with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact Or.inl hd
    · exact Or.inr hd
  by_cases hagj : ρ j h = σ j h
  · -- `j` was at `v` in run `ρ` as well
    apply side
    have := generic v F (by
      rw [← hfound, ← hagj]
      have := lip_le (hρs j) hh0 hhm
      linarith)
    linarith
  · -- `j` diverged by the time `h`
    have hmem := hdiv j h hh0 hagj
    have hDj : divTime γa γb j ≤ h := divTime_le hmem
    have hDj0 : 0 ≤ divTime γa γb j := divTime_nonneg j
    have hρD : ρ j (divTime γa γb j) = γa j (divTime γa γb j) := hρag j _ hDj0 le_rfl
    have hσD : σ j (divTime γa γb j) = γa j (divTime γa γb j) := hσag j _ hDj0 le_rfl
    have hjm : dist (ρ j m) (ρ j (divTime γa γb j)) ≤ m - divTime γa γb j :=
      lip_le (hρs j) hDj0 (hDj.trans hhm)
    rw [hρD] at hjm
    by_cases hlt : divTime γa γb j < δ
    · -- `j` diverged earlier: it is good
      rcases hprev j hlt ⟨h, hmem⟩ with hc' | hc'
      · left
        have := generic va Fa (by
          have := dist_triangle (ρ j m) (γa j (divTime γa γb j)) va
          linarith)
        linarith
      · right
        have := generic vb Fb (by
          have := dist_triangle (ρ j m) (γa j (divTime γa γb j)) vb
          linarith)
        linarith
    · -- `j` diverged at about the same time
      push Not at hlt
      apply side
      have hσh : dist (σ j (divTime γa γb j)) (σ j h) ≤ h - divTime γa γb j := by
        rw [dist_comm]; exact lip_le (hσs j) hDj0 hDj
      rw [hσD, hfound] at hσh
      have hPm' : dist (γa i δ) (ρ j m) ≤ m - δ := by
        rw [abs_of_nonpos (by linarith)] at hPm; linarith
      have h4 := dist_triangle4 (γa i δ) (ρ j m) (γa j (divTime γa γb j)) v
      linarith

/-- **The step of the induction**: a robot all of whose predecessors (in the order of the
first divergence) are good is good. -/
theorem good_step (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (i : Fin k)
    (hprev : ∀ j, divTime γa γb j < divTime γa γb i →
      Good (γa := γa) (γb := γb) (va := va) (vb := vb) (Fa := Fa) (Fb := Fb) j) :
    Good (γa := γa) (γb := γb) (va := va) (vb := vb) (Fa := Fa) (Fb := Fb) i := by
  intro hne
  apply or_limit
  intro ε hε
  -- a divergence time of `i` just after its first divergence
  obtain ⟨s, ⟨hs0, hsne⟩, hsδ⟩ :=
    exists_lt_of_csInf_lt hne (show divTime γa γb i < divTime γa γb i + ε by linarith)
  obtain ⟨j, u, hu0, hus, hff, hfound⟩ := hc i s hsne
  -- a run `ρ` and a meeting time `m ∈ [u, s]` of `j` and `i` in it
  obtain ⟨ρ, hρ, m, hum, hms, hmeet⟩ : ∃ ρ : Fin k → ℝ → E, (ρ = γa ∨ ρ = γb) ∧
      ∃ m, u ≤ m ∧ m ≤ s ∧ ρ j m = ρ i m := by
    rcases hff with (rfl | ⟨m, h1, h2, h3⟩) | (rfl | ⟨m, h1, h2, h3⟩)
    · exact ⟨γa, Or.inl rfl, s, hus, le_rfl, rfl⟩
    · exact ⟨γa, Or.inl rfl, m, h1, h2, h3⟩
    · exact ⟨γb, Or.inr rfl, s, hus, le_rfl, rfl⟩
    · exact ⟨γb, Or.inr rfl, m, h1, h2, h3⟩
  have hmε : m < divTime γa γb i + ε := lt_of_le_of_lt hms hsδ
  rcases hfound with ⟨h, hh0, hhu, hhv⟩ | ⟨h, hh0, hhu, hhv⟩
  · exact step_bound hsa hsb h0 hFa hFb i hprev hρ (σ := γa) (Or.inl ⟨rfl, rfl, rfl⟩) hε
      hh0 (hhu.trans hum) hmε hmeet hhv
  · exact step_bound hsa hsb h0 hFa hFb i hprev hρ (σ := γb) (Or.inr ⟨rfl, rfl, rfl⟩) hε
      hh0 (hhu.trans hum) hmε hmeet hhv

/-- **Every robot is good.** -/
theorem all_good (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (i : Fin k) :
    Good (γa := γa) (γb := γb) (va := va) (vb := vb) (Fa := Fa) (Fb := Fb) i := by
  classical
  by_contra hbad
  let S := Finset.univ.filter (fun j : Fin k =>
    ¬ Good (γa := γa) (γb := γb) (va := va) (vb := vb) (Fa := Fa) (Fb := Fb) j)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (divTime γa γb) hS
  apply (Finset.mem_filter.mp hi₀).2
  apply good_step hsa hsb h0 hFa hFb hc i₀
  intro j hj
  by_contra hjbad
  have := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjbad⟩)
  linarith

/-- **The cone lemma.**  At every time a robot moves differently in the two runs, its
position in run `a` is in the light cone of one of the two discoveries. -/
theorem cone_lemma (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (i : Fin k) {s : ℝ} (hs0 : 0 ≤ s) (hne : γa i s ≠ γb i s) :
    InCone va vb Fa Fb (γa i s) s := by
  have hmem : s ∈ divSet γa γb i := ⟨hs0, hne⟩
  have hg := all_good hsa hsb h0 hFa hFb hc i ⟨s, hmem⟩
  exact cone_mono hg (lip_le (hsa i) (divTime_nonneg i) (divTime_le hmem))

/-- **The cone at the first divergence.**  Up to a time `τ`, a robot either moves the same
way in the two runs, or there is a time `D ≤ τ` up to which it does, at which it is at
the same point in both runs, and that point is in a cone. -/
theorem agree_or_cone (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (i : Fin k) (τ : ℝ) :
    (∀ t, 0 ≤ t → t ≤ τ → γa i t = γb i t) ∨
      ∃ D, 0 ≤ D ∧ D ≤ τ ∧ (∀ t, 0 ≤ t → t ≤ D → γa i t = γb i t) ∧
        InCone va vb Fa Fb (γa i D) D := by
  by_cases h : ∃ s, 0 ≤ s ∧ s ≤ τ ∧ γa i s ≠ γb i s
  · right
    obtain ⟨s, hs0, hsτ, hne⟩ := h
    have hmem : s ∈ divSet γa γb i := ⟨hs0, hne⟩
    exact ⟨divTime γa γb i, divTime_nonneg i, (divTime_le hmem).trans hsτ,
      fun t ht0 ht => agree_upto hsa hsb h0 ht0 ht,
      all_good hsa hsb h0 hFa hFb hc i ⟨s, hmem⟩⟩
  · left
    intro t ht0 htτ
    by_contra hne
    exact h ⟨t, ht0, htτ, hne⟩

/-- **The runs agree before both first discoveries.** -/
theorem agree_before (hsa : ∀ i, SpeedBounded 1 (γa i)) (hsb : ∀ i, SpeedBounded 1 (γb i))
    (h0 : ∀ i, γa i 0 = γb i 0)
    (hFa : ∀ j h, 0 ≤ h → γa j h = va → Fa ≤ h) (hFb : ∀ j h, 0 ≤ h → γb j h = vb → Fb ≤ h)
    (hc : F2FCausal γa γb va vb) (hpos : 0 < min Fa Fb) (i : Fin k) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ min Fa Fb) : γa i t = γb i t := by
  have key : ∀ s, 0 ≤ s → s < min Fa Fb → γa i s = γb i s := by
    intro s hs0 hs
    by_contra hne
    rcases cone_lemma hsa hsb h0 hFa hFb hc i hs0 hne with h | h
    · have := dist_nonneg (x := γa i s) (y := va)
      have := min_le_left Fa Fb
      linarith
    · have := dist_nonneg (x := γa i s) (y := vb)
      have := min_le_right Fa Fb
      linarith
  rcases ht.lt_or_eq with hlt | heq
  · exact key t ht0 hlt
  · rw [heq]
    exact agree_at_limit (hsa i) (hsb i) hpos key

end MobilityMatters.Survey.EvacuationRows.Cone
