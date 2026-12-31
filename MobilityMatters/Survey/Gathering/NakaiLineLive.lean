module

public import MobilityMatters.Survey.Gathering.NakaiLineRank

@[expose] public section

/-!
# Nakai et al., three robots: cycles of a robot in a fair run of the one-dimensional model

`proof/gathering-lights-async.md` §8, step 3.  How one robot's fields change across a step
(`step_idle`, `step_pend`, `step_mv`), and **cycles**: from any time a robot is idle, it looks, holds
the outcome, computes, moves toward its cut target and arrives there (`cycle_from_idle`); every robot
is idle again after any time (`to_idle`); a held outcome is computed (`pend_comp`).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {s s' : S1} {i : Fin 3}

/-! ## One robot across a step -/

/-- One step seen from an idle robot `i`: either it stays idle, or it looks and then holds the outcome
of `lumi1` on the current configuration `cur1 s`, for some `b`. In both cases its position and colour
do not change. Used in `idle_exit`. -/
theorem step_idle (hs : Step1 s s') (h : s.ph i = .idle) :
    (s'.ph i = .idle ∧ s'.x i = s.x i ∧ s'.c i = s.c i) ∨
      ∃ b, s'.ph i = .pend (lumi1 (cur1 s) i b).1 (lumi1 (cur1 s) i b).2 ∧ s'.x i = s.x i ∧
        s'.c i = s.c i := by
  rcases hs with rfl | ⟨j, hL | hC | hP | hA⟩
  · exact Or.inl ⟨h, rfl, rfl⟩
  · obtain ⟨hx, hc, hph, -, b, hpi⟩ := hL.view
    by_cases hij : i = j
    · subst hij; exact Or.inr ⟨b, hpi, by rw [hx], by rw [hc]⟩
    · exact Or.inl ⟨by rw [hph i hij]; exact h, by rw [hx], by rw [hc]⟩
  · obtain ⟨w, d, y, h0, -, hx, hj, -, -⟩ := hC.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [(hj i hij).2]; exact h, by rw [hx], (hj i hij).1⟩
  · obtain ⟨y, z, h0, -, hc, hph, hx, -⟩ := hP.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [hph]; exact h, hx i hij, by rw [hc]⟩
  · obtain ⟨y, h0, hc, hj, -, -⟩ := hA.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [(hj i hij).2]; exact h, (hj i hij).1, by rw [hc]⟩

/-- One step seen from a robot `i` that holds the outcome (colour `w`, destination `d`): either its
phase, position and colour do not change, or it computes, that is, it takes the colour `w`, keeps its
position and starts to move to some `y` with `Cut (s.x i) d y`. Used in `pend_comp`. -/
theorem step_pend {w : Fin 3} {d : ℝ} (hs : Step1 s s') (h : s.ph i = .pend w d) :
    (s'.ph i = .pend w d ∧ s'.x i = s.x i ∧ s'.c i = s.c i) ∨
      (s'.c i = w ∧ s'.x i = s.x i ∧ ∃ y, s'.ph i = .mv y ∧ Cut (s.x i) d y) := by
  rcases hs with rfl | ⟨j, hL | hC | hP | hA⟩
  · exact Or.inl ⟨h, rfl, rfl⟩
  · obtain ⟨hx, hc, hph, h0, -⟩ := hL.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [hph i hij]; exact h, by rw [hx], by rw [hc]⟩
  · obtain ⟨w', d', y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    by_cases hij : i = j
    · subst hij; rw [h] at h0; cases h0
      exact Or.inr ⟨hci, by rw [hx], y, hphi, hcut⟩
    · exact Or.inl ⟨by rw [(hj i hij).2]; exact h, by rw [hx], (hj i hij).1⟩
  · obtain ⟨y, z, h0, -, hc, hph, hx, -⟩ := hP.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [hph]; exact h, hx i hij, by rw [hc]⟩
  · obtain ⟨y, h0, hc, hj, -, -⟩ := hA.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [(hj i hij).2]; exact h, (hj i hij).1, by rw [hc]⟩

/-- One step seen from a robot `i` that is moving to `y`: either it is still moving to `y`, at a point
between its old position and `y`, or it arrives at `y` and becomes idle. In both cases its colour
does not change. Used in `mv_arr`. -/
theorem step_mv {y : ℝ} (hs : Step1 s s') (h : s.ph i = .mv y) :
    (s'.ph i = .mv y ∧ s'.c i = s.c i ∧ s'.x i ∈ Set.uIcc (s.x i) y) ∨
      (s'.ph i = .idle ∧ s'.c i = s.c i ∧ s'.x i = y) := by
  rcases hs with rfl | ⟨j, hL | hC | hP | hA⟩
  · exact Or.inl ⟨h, rfl, Set.left_mem_uIcc⟩
  · obtain ⟨hx, hc, hph, h0, -⟩ := hL.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [hph i hij]; exact h, by rw [hc], by rw [hx]; exact Set.left_mem_uIcc⟩
  · obtain ⟨w', d', y', h0, -, hx, hj, -, -⟩ := hC.view
    have hij : i ≠ j := by intro e; subst e; rw [h] at h0; cases h0
    exact Or.inl ⟨by rw [(hj i hij).2]; exact h, (hj i hij).1, by rw [hx]; exact Set.left_mem_uIcc⟩
  · obtain ⟨y', z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
    by_cases hij : i = j
    · subst hij; rw [h] at h0; cases h0
      exact Or.inl ⟨by rw [hph]; exact h, by rw [hc], by rw [hxi]; exact hz⟩
    · exact Or.inl ⟨by rw [hph]; exact h, by rw [hc], by rw [hx i hij]; exact Set.left_mem_uIcc⟩
  · obtain ⟨y', h0, hc, hj, hxi, hphi⟩ := hA.view
    by_cases hij : i = j
    · subst hij; rw [h] at h0; cases h0
      exact Or.inr ⟨hphi, by rw [hc], hxi⟩
    · exact Or.inl ⟨by rw [(hj i hij).2]; exact h, by rw [hc], by rw [(hj i hij).1]; exact Set.left_mem_uIcc⟩

/-! ## Along a run -/

variable {s : ℕ → S1} (hR : IsRun1 s)
include hR

/-- Every robot is idle again after any time. -/
theorem to_idle (i : Fin 3) (T : ℕ) : ∃ t ≥ T, (s t).ph i = .idle := by
  obtain ⟨t, ht, y, -, he⟩ := hR.fair i T
  refine ⟨t + 1, by omega, ?_⟩
  rw [he]; simp

/-- A robot is not idle at some time after any time. -/
theorem busy_after (i : Fin 3) (T : ℕ) : ∃ t ≥ T, ∃ y, (s t).ph i = .mv y := by
  obtain ⟨t, ht, y, h0, -⟩ := hR.fair i T
  exact ⟨t, ht, y, h0⟩

/-- The first exit from idle is a look; nothing changes before it. -/
theorem idle_exit (t : ℕ) (h : (s t).ph i = .idle) :
    ∃ l ≥ t, (∀ u, t ≤ u → u ≤ l → (s u).ph i = .idle ∧ (s u).x i = (s t).x i ∧ (s u).c i = (s t).c i) ∧
      ∃ b, (s (l + 1)).ph i = .pend (lumi1 (cur1 (s l)) i b).1 (lumi1 (cur1 (s l)) i b).2 ∧
        (s (l + 1)).x i = (s t).x i ∧ (s (l + 1)).c i = (s t).c i := by
  obtain ⟨T, hT, y, hy⟩ := busy_after hR i t
  -- by induction on the distance to `T`
  have key : ∀ n u, t ≤ u → u + n = T → (∀ v, t ≤ v → v ≤ u → (s v).ph i = .idle ∧ (s v).x i = (s t).x i ∧
      (s v).c i = (s t).c i) →
      ∃ l ≥ t, (∀ v, t ≤ v → v ≤ l → (s v).ph i = .idle ∧ (s v).x i = (s t).x i ∧ (s v).c i = (s t).c i) ∧
      ∃ b, (s (l + 1)).ph i = .pend (lumi1 (cur1 (s l)) i b).1 (lumi1 (cur1 (s l)) i b).2 ∧
        (s (l + 1)).x i = (s t).x i ∧ (s (l + 1)).c i = (s t).c i := by
    intro n
    induction n with
    | zero =>
      intro u hu hn hall
      have := (hall u hu le_rfl).1; rw [add_zero] at hn; subst hn; rw [hy] at this; cases this
    | succ n ih =>
      intro u hu hn hall
      obtain ⟨h1, h2, h3⟩ := hall u hu le_rfl
      rcases step_idle (hR.step u) h1 with ⟨e1, e2, e3⟩ | ⟨b, e1, e2, e3⟩
      · apply ih (u + 1) (by omega) (by omega)
        intro v hv1 hv2
        rcases Nat.lt_or_ge v (u + 1) with hv | hv
        · exact hall v hv1 (by omega)
        · have : v = u + 1 := by omega
          subst this; exact ⟨e1, by rw [e2, h2], by rw [e3, h3]⟩
      · exact ⟨u, hu, hall, b, e1, by rw [e2, h2], by rw [e3, h3]⟩
  exact key (T - t) t le_rfl (by omega) (fun v hv1 hv2 => by
    have : v = t := by omega
    subst this; exact ⟨h, rfl, rfl⟩)

/-- A held outcome is computed; nothing changes before it. -/
theorem pend_comp {w : Fin 3} {d : ℝ} (t : ℕ) (h : (s t).ph i = .pend w d) :
    ∃ c ≥ t, (∀ u, t ≤ u → u ≤ c → (s u).ph i = .pend w d ∧ (s u).x i = (s t).x i ∧ (s u).c i = (s t).c i) ∧
      (s (c + 1)).c i = w ∧ (s (c + 1)).x i = (s t).x i ∧
      ∃ y, (s (c + 1)).ph i = .mv y ∧ Cut ((s t).x i) d y := by
  obtain ⟨T, hT, y, hy⟩ := busy_after hR i t
  have key : ∀ n u, t ≤ u → u + n = T → (∀ v, t ≤ v → v ≤ u → (s v).ph i = .pend w d ∧
      (s v).x i = (s t).x i ∧ (s v).c i = (s t).c i) →
      ∃ c ≥ t, (∀ v, t ≤ v → v ≤ c → (s v).ph i = .pend w d ∧ (s v).x i = (s t).x i ∧
        (s v).c i = (s t).c i) ∧ (s (c + 1)).c i = w ∧ (s (c + 1)).x i = (s t).x i ∧
        ∃ y, (s (c + 1)).ph i = .mv y ∧ Cut ((s t).x i) d y := by
    intro n
    induction n with
    | zero =>
      intro u hu hn hall
      have := (hall u hu le_rfl).1; rw [add_zero] at hn; subst hn; rw [hy] at this; cases this
    | succ n ih =>
      intro u hu hn hall
      obtain ⟨h1, h2, h3⟩ := hall u hu le_rfl
      rcases step_pend (hR.step u) h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, y', e3, e4⟩
      · apply ih (u + 1) (by omega) (by omega)
        intro v hv1 hv2
        rcases Nat.lt_or_ge v (u + 1) with hv | hv
        · exact hall v hv1 (by omega)
        · have : v = u + 1 := by omega
          subst this; exact ⟨e1, by rw [e2, h2], by rw [e3, h3]⟩
      · exact ⟨u, hu, hall, e1, by rw [e2, h2], y', e3, by rw [← h2]; exact e4⟩
  exact key (T - t) t le_rfl (by omega) (fun v hv1 hv2 => by
    have : v = t := by omega
    subst this; exact ⟨h, rfl, rfl⟩)

/-- A move ends with an arrival at the target; the robot stays between its start and the target. -/
theorem mv_arr {y : ℝ} (t : ℕ) (h : (s t).ph i = .mv y) :
    ∃ a ≥ t, (∀ u, t ≤ u → u ≤ a → (s u).ph i = .mv y ∧ (s u).c i = (s t).c i ∧
        (s u).x i ∈ Set.uIcc ((s t).x i) y) ∧
      (s (a + 1)).ph i = .idle ∧ (s (a + 1)).c i = (s t).c i ∧ (s (a + 1)).x i = y := by
  obtain ⟨T, hT, y', -, he⟩ := hR.fair i t
  have hidle : (s (T + 1)).ph i ≠ .mv y := by rw [he]; simp
  have key : ∀ n u, t ≤ u → u + n = T + 1 → (∀ v, t ≤ v → v ≤ u → (s v).ph i = .mv y ∧
      (s v).c i = (s t).c i ∧ (s v).x i ∈ Set.uIcc ((s t).x i) y) →
      ∃ a ≥ t, (∀ v, t ≤ v → v ≤ a → (s v).ph i = .mv y ∧ (s v).c i = (s t).c i ∧
        (s v).x i ∈ Set.uIcc ((s t).x i) y) ∧
      (s (a + 1)).ph i = .idle ∧ (s (a + 1)).c i = (s t).c i ∧ (s (a + 1)).x i = y := by
    intro n
    induction n with
    | zero =>
      intro u hu hn hall
      have := (hall u hu le_rfl).1; rw [add_zero] at hn; subst hn; exact absurd this hidle
    | succ n ih =>
      intro u hu hn hall
      obtain ⟨h1, h2, h3⟩ := hall u hu le_rfl
      rcases step_mv (hR.step u) h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · apply ih (u + 1) (by omega) (by omega)
        intro v hv1 hv2
        rcases Nat.lt_or_ge v (u + 1) with hv | hv
        · exact hall v hv1 (by omega)
        · have : v = u + 1 := by omega
          subst this
          refine ⟨e1, by rw [e2, h2], ?_⟩
          have hyI : y ∈ Set.uIcc ((s t).x i) y := Set.right_mem_uIcc
          exact (Set.uIcc_subset_uIcc h3 hyI) e3
      · exact ⟨u, hu, hall, e1, by rw [e2, h2], e3⟩
  exact key (T + 1 - t) t le_rfl (by omega) (fun v hv1 hv2 => by
    have : v = t := by omega
    subst this; exact ⟨h, rfl, Set.left_mem_uIcc⟩)

/-- **A full cycle** from an idle time: a look at `l` (outcome `o = lumi1 (cur1 (s l)) i b`), the
outcome held until the compute at `c`, the move toward the cut target `y`, the arrival at `a`. -/
theorem cycle_from_idle (t : ℕ) (h : (s t).ph i = .idle) :
    ∃ l c a b y, t ≤ l ∧ l < c + 1 ∧ c < a + 1 ∧
      (∀ u, t ≤ u → u ≤ c → (s u).x i = (s t).x i ∧ (s u).c i = (s t).c i) ∧
      (∀ u, t ≤ u → u ≤ l → (s u).ph i = .idle) ∧
      (∀ u, l < u → u ≤ c → (s u).ph i = .pend (lumi1 (cur1 (s l)) i b).1 (lumi1 (cur1 (s l)) i b).2) ∧
      Cut ((s t).x i) (lumi1 (cur1 (s l)) i b).2 y ∧
      (∀ u, c < u → u ≤ a → (s u).ph i = .mv y ∧ (s u).c i = (lumi1 (cur1 (s l)) i b).1 ∧
        (s u).x i ∈ Set.uIcc ((s t).x i) y) ∧
      (s (a + 1)).ph i = .idle ∧ (s (a + 1)).c i = (lumi1 (cur1 (s l)) i b).1 ∧ (s (a + 1)).x i = y := by
  obtain ⟨l, hl, hidle, b, hp1, hp2, hp3⟩ := idle_exit hR t h
  obtain ⟨c, hc, hpend, hc1, hc2, y, hc3, hcut⟩ := pend_comp hR (l + 1) hp1
  obtain ⟨a, ha, hmv, ha1, ha2, ha3⟩ := mv_arr hR (c + 1) hc3
  rw [hp2] at hcut hc2
  refine ⟨l, c, a, b, y, hl, by omega, by omega, fun u hu1 hu2 => ?_, fun u hu1 hu2 => (hidle u hu1 hu2).1,
    fun u hu1 hu2 => (hpend u (by omega) hu2).1, hcut, fun u hu1 hu2 => ?_, ha1, by rw [ha2, hc1], by rw [ha3]⟩
  · rcases Nat.lt_or_ge u (l + 1) with hu | hu
    · exact ⟨(hidle u hu1 (by omega)).2.1, (hidle u hu1 (by omega)).2.2⟩
    · obtain ⟨-, e2, e3⟩ := hpend u hu hu2
      exact ⟨by rw [e2, hp2], by rw [e3, hp3]⟩
  · obtain ⟨e1, e2, e3⟩ := hmv u (by omega) hu2
    exact ⟨e1, by rw [e2, hc1], by rw [hc2] at e3; exact e3⟩

end MobilityMatters.Survey.Gathering.Nakai
