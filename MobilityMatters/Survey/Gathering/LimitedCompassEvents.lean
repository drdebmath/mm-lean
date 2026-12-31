module

public import MobilityMatters.Survey.Gathering.LimitedCompassRule

@[expose] public section

/-!
# Event-run facts for limited-compass gathering

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), §2–3 and Lemma 4.1, p. 157 | planned_succ, pos_succ_segment, planned_reached, looks_cofinal | PROVED (native event run with `δ = V = 1`) |
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- A native event run of the limited-compass program. -/
abbrev Run (k : ℕ) (F : Multiset P) :=
  PlaneEventRun axes_limited_compass ((flProg.run k).at F)

/-- The compass and common-unit requirements on the run's Looks. -/
abbrev FramesOK {k : ℕ} {F : Multiset P} (r : Run k F) : Prop :=
  parts_limited_compass.framesOkRun axes_limited_compass ((flProg.run k).at F) r.adv

/-- The point at which the current cycle ends. For a waiting robot this is its position. -/
noncomputable def planned {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i : Fin k) : P :=
  match (r.state t).phase i with
  | .idle => r.posAt t i
  | .looked _ cf => flDest (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))
  | .moving q => q

/-- The robot has no outstanding nonzero move, including one computed from its held Look. -/
def Ready {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i : Fin k) : Prop :=
  planned r t i = r.posAt t i

/-- The only events that change the phase of this robot are its successful cycle events. -/
private theorem phase_succ_cases {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i : Fin k) :
    r.Looks t i ∨
      (∃ a cf, r.ev t = .compute i ∧ (r.state t).phase i = .looked a cf) ∨
      r.Completes t i ∨ (r.state (t + 1)).phase i = (r.state t).phase i := by
  rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
  · right; right; right
    simp only [ERun.state, he, EState.run]
  · by_cases hij : i = j
    · subst j
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · exact Or.inl ⟨he, hp⟩
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
    · right; right; right
      cases hp : (r.state t).phase j <;>
        simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · by_cases hij : i = j
    · subst j
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · exact Or.inr (Or.inl ⟨a, cf, rfl, rfl⟩)
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
    · right; right; right
      cases hp : (r.state t).phase j <;>
        simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · right; right; right
    cases hp : (r.state t).phase j <;> simp only [ERun.state, he, EState.run, hp]
    split <;> rfl
  · by_cases hij : i = j
    · subst j
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · exact Or.inr (Or.inr (Or.inl ⟨he, y, hp⟩))
    · right; right; right
      cases hp : (r.state t).phase j <;>
        simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]

private theorem look_phase_succ {k : ℕ} {F : Multiset P} (r : Run k F) {t : ℕ} {i : Fin k}
    (hl : r.Looks t i) : (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
  simp only [ERun.state, hl.1, EState.run, hl.2, Function.update_self]

private theorem arrive_succ {k : ℕ} {F : Multiset P} (r : Run k F) {t : ℕ} {i : Fin k} {y : P}
    (he : r.ev t = .arrive i) (hp : (r.state t).phase i = .moving y) :
    (r.state (t + 1)).phase i = .idle ∧ r.posAt (t + 1) i = y := by
  constructor
  · simp only [ERun.state, he, EState.run, hp, Function.update_self]
  · change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf i).1.1 = y
    rw [he]
    exact EState.pos_arrive _ _ _ hp

/-- Idleness persists until a Look and begins again at a completion. -/
private theorem phase_idle_succ {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i : Fin k) :
    (r.state (t + 1)).phase i = .idle ↔
      ((r.state t).phase i = .idle ∧ ¬ r.Looks t i) ∨ r.Completes t i := by
  rcases phase_succ_cases r t i with hl | ⟨a, cf, he, hp⟩ | hc | hs
  · have hn : ¬ r.Completes t i := by simp [ERun.Completes, hl.1]
    simp [look_phase_succ r hl, hl, hn]
  · have hn : ¬ r.Completes t i := by simp [ERun.Completes, he]
    simp [ERun.state, he, EState.run, hp, hn]
  · obtain ⟨he, y, hp⟩ := hc
    exact iff_of_true (arrive_succ r he hp).1 (Or.inr ⟨he, y, hp⟩)
  · have hl : ¬ r.Looks t i := by
      intro h
      rw [look_phase_succ r h, h.2] at hs
      cases hs
    have hc : ¬ r.Completes t i := by
      rintro ⟨he, y, hp⟩
      rw [(arrive_succ r he hp).1, hp] at hs
      cases hs
    simp [hs, hl, hc]

private theorem pos_succ_cases {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i = r.posAt t i ∨
      ∃ y : P, (r.state t).phase i = .moving y ∧
        (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) :=
  EState.pos_run (r.state t) (r.adv t) (r.ev t) i

private theorem pos_succ_of_not_moving {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ)
    (i : Fin k) (hn : ∀ y : P, (r.state t).phase i ≠ .moving y) :
    r.posAt (t + 1) i = r.posAt t i := by
  rcases pos_succ_cases r t i with h | ⟨y, hp, _⟩
  · exact h
  · exact (hn y hp).elim

/-- The planned point changes only at a successful Look, which uses the current configuration. -/
theorem planned_succ {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (t : ℕ) (i : Fin k) :
    planned r (t + 1) i =
      if r.Looks t i then flDest (r.posAt t i) (Finset.univ.image (r.posAt t))
      else planned r t i := by
  rcases phase_succ_cases r t i with hl | ⟨a, cf, he, hp⟩ | ⟨he, y, hp⟩ | hs
  · have hpos := pos_succ_of_not_moving r t i (by simp [hl.2])
    rw [ite_eq_left hl, planned, look_phase_succ r hl, hpos]
    rfl
  · have hn : ¬ r.Looks t i := by simp [ERun.Looks, he]
    have hnew := LimitedCompassRule.compute_rule r hfr t i a cf he hp
    simp only [ite_eq_right hn, planned, hnew, hp]
  · have hn : ¬ r.Looks t i := by simp [ERun.Looks, he]
    obtain ⟨hnew, hpos⟩ := arrive_succ r he hp
    rw [ite_eq_right hn]
    simp only [planned, hnew, hp, hpos]
    rfl
  · have hn : ¬ r.Looks t i := by
      intro hl
      rw [look_phase_succ r hl, hl.2] at hs
      cases hs
    rw [ite_eq_right hn]
    rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
    · have hpos := pos_succ_of_not_moving r t i (by simp [hp])
      simp only [planned, hs, hp, hpos]
    · have hpos := pos_succ_of_not_moving r t i (by simp [hp])
      simp only [planned, hs, hp, hpos]
    · simp only [planned, hs, hp]
      rfl

/-- Every positional step lies on the segment from the current position to the planned point. -/
theorem pos_succ_segment {k : ℕ} {F : Multiset P} (r : Run k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (planned r t i) := by
  rcases pos_succ_cases r t i with hpos | ⟨y, hp, hseg | hpos⟩
  · rw [hpos]
    exact left_mem_segment ℝ _ _
  · simpa only [planned, hp] using hseg
  · rw [planned, hp, hpos]
    exact right_mem_segment ℝ _ _

/-- The current planned point is attained during a fair run. -/
theorem planned_reached {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (hf : r.Fair) (t : ℕ) (i : Fin k) :
    ∃ u ≥ t, r.posAt u i = planned r t i := by
  by_cases hi : (r.state t).phase i = .idle
  · exact ⟨t, le_rfl, by rw [planned, hi]⟩
  let c := Nat.find (hf i t)
  have hc : t ≤ c ∧ r.Completes c i := Nat.find_spec (hf i t)
  have hbefore (v : ℕ) (hv : t ≤ v) (hvc : v < c) : ¬ r.Completes v i := by
    intro hcomp
    exact (Nat.not_le_of_lt hvc) (Nat.find_min' (hf i t) ⟨hv, hcomp⟩)
  have hstable (d : ℕ) : t + d ≤ c →
      (r.state (t + d)).phase i ≠ .idle ∧ planned r (t + d) i = planned r t i := by
    induction d with
    | zero =>
      intro _
      exact ⟨hi, rfl⟩
    | succ d ih =>
      intro hd
      have hlt : t + d < c := by omega
      obtain ⟨hnidle, hplan⟩ := ih (Nat.le_of_lt hlt)
      have hncomp := hbefore (t + d) (by omega) hlt
      have hnlook : ¬ r.Looks (t + d) i := fun hl => hnidle hl.2
      rw [Nat.add_succ]
      refine ⟨?_, ?_⟩
      · intro h
        rcases (phase_idle_succ r (t + d) i).mp h with ⟨h', _⟩ | h'
        · exact hnidle h'
        · exact hncomp h'
      · rw [planned_succ r hfr, ite_eq_right hnlook, hplan]
  have hplan : planned r c i = planned r t i := by
    have hs : t + (c - t) = c := by omega
    have h := (hstable (c - t) (by rw [hs])).2
    rwa [hs] at h
  obtain ⟨he, y, hp⟩ := hc.2
  refine ⟨c + 1, by omega, ?_⟩
  rw [← hplan, planned, hp]
  exact (arrive_succ r he hp).2

/-- Fairness supplies a fresh Look for each robot after every time. -/
theorem looks_cofinal {k : ℕ} {F : Multiset P} (r : Run k F) (hf : r.Fair)
    (t : ℕ) (i : Fin k) :
    ∃ u ≥ t, r.Looks u i := by
  obtain ⟨a, hta, hca⟩ := hf i t
  obtain ⟨b, hab, hcb⟩ := hf i (a + 1)
  by_contra h
  have hn (v : ℕ) (hv : t ≤ v) : ¬ r.Looks v i := fun hl => h ⟨v, hv, hl⟩
  have hi (d : ℕ) : (r.state (a + 1 + d)).phase i = .idle := by
    induction d with
    | zero => exact (phase_idle_succ r a i).mpr (Or.inr hca)
    | succ d ih =>
      rw [Nat.add_succ]
      exact (phase_idle_succ r (a + 1 + d) i).mpr
        (Or.inl ⟨ih, hn (a + 1 + d) (by omega)⟩)
  obtain ⟨_, y, hp⟩ := hcb
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  have hb := hi (b - (a + 1))
  rw [heq, hp] at hb
  cases hb

end MobilityMatters.Survey.Gathering.LimitedCompassRun
