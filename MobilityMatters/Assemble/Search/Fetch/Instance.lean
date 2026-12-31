module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Hits

@[expose] public section

/-!
# Search-and-fetch on the unit disk

Two robots start at the centre. They know the shorter arc distance between the
treasure and the exit, but learn their locations only through observations.
The treasure is picked up on its first visit; the exit stays observable.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] §1.1, p. 2, placements and transport | `FetchInstance.WellFormed`, `FetchStrategy.Delivers` | DEFINED |
| §1.1, p. 2, communication; §3.1, pp. 14–16, rendezvous inference | `FetchStrategy.Admissible`, `FetchStrategy.Learned` | DEFINED |
| Consequences of the face-to-face information rule | `FetchStrategy.first_divergence`, `FetchStrategy.f2f_admissible_wireless` | PROVED |
-/

namespace MobilityMatters.Assemble.Search.Fetch

open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (agree_at_limit)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-- The two labelled points and the public shorter arc distance. -/
structure FetchInstance where
  treasure : Point
  exit : Point
  α : ℝ

/-- On the unit circle the chord determines the shorter arc in `[0, π]`. -/
def FetchInstance.WellFormed (w : FetchInstance) : Prop :=
  ‖w.treasure‖ = 1 ∧ ‖w.exit‖ = 1 ∧ 0 ≤ w.α ∧ w.α ≤ Real.pi ∧
    dist w.exit w.treasure = 2 * Real.sin (w.α / 2)

/-- There is one deterministic run per placement, and a deadline per public arc distance. -/
structure FetchStrategy where
  γ : FetchInstance → Fin 2 → ℝ → Point
  T : ℝ → ℝ

namespace FetchStrategy

/-- No robot has already picked up the treasure before `t`. -/
def TreasureAvailable (A : FetchStrategy) (w : FetchInstance) (t : ℝ) : Prop :=
  ∀ j v, 0 ≤ v → v < t → A.γ w j v ≠ w.treasure

/-- The local observations record the available treasure and the exit independently. -/
noncomputable def observe (A : FetchStrategy) (w : FetchInstance) (i : Fin 2) (t : ℝ) :
    Bool × Bool := by
  classical
  exact (decide (A.γ w i t = w.treasure ∧ A.TreasureAvailable w t),
    decide (A.γ w i t = w.exit))

/-- A robot that first visits the treasure carries it to the exit by the deadline. -/
def Delivers (A : FetchStrategy) (w : FetchInstance) (d : ℝ) : Prop :=
  ∃ i t₁ t₂, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ d ∧ A.γ w i t₁ = w.treasure ∧
    A.TreasureAvailable w t₁ ∧ A.γ w i t₂ = w.exit

/-- The robot has followed the same trajectory in the two runs through `u`. -/
def Agree (A : FetchStrategy) (w w' : FetchInstance) (i : Fin 2) (u : ℝ) : Prop :=
  ∀ v, 0 ≤ v → v ≤ u → A.γ w i v = A.γ w' i v

theorem Agree.mono {A : FetchStrategy} {w w' : FetchInstance} {i : Fin 2} {u v : ℝ}
    (h : A.Agree w w' i v) (huv : u ≤ v) : A.Agree w w' i u :=
  fun t ht0 ht => h t ht0 (ht.trans huv)

/-- A robot can distinguish runs by its own observations, by the presence or
absence of its partner, or by exchanging news at a meeting in both runs. In
each case the recipient's path agrees up to the event licensing divergence. -/
inductive Learned (A : FetchStrategy) (w w' : FetchInstance) : Fin 2 → ℝ → Prop
  | sees {i : Fin 2} {u s : ℝ} :
      0 ≤ u → u ≤ s → A.Agree w w' i u →
      A.observe w i u ≠ A.observe w' i u → Learned A w w' i s
  | meets {i j : Fin 2} {u s : ℝ} :
      0 ≤ u → u ≤ s → A.Agree w w' i u →
      (A.γ w j u = A.γ w i u) ≠ (A.γ w' j u = A.γ w' i u) → Learned A w w' i s
  | told {i j : Fin 2} {u s : ℝ} :
      0 ≤ u → u ≤ s → A.Agree w w' i u →
      A.γ w j u = A.γ w i u → A.γ w' j u = A.γ w' i u →
      Learned A w w' j u → Learned A w w' i s

/-- A distinguishing observation by a robot while still on its common path.
Wireless messages make this information immediately available to either robot. -/
def WirelessNews (A : FetchStrategy) (w w' : FetchInstance) (s : ℝ) : Prop :=
  ∃ j u, 0 ≤ u ∧ u ≤ s ∧ A.Agree w w' j u ∧ A.observe w j u ≠ A.observe w' j u

theorem WirelessNews.mono {A : FetchStrategy} {w w' : FetchInstance} {s t : ℝ}
    (h : A.WirelessNews w w' s) (hst : s ≤ t) : A.WirelessNews w w' t := by
  obtain ⟨j, u, hu0, hu, ha, hn⟩ := h
  exact ⟨j, u, hu0, hu.trans hst, ha, hn⟩

/-- Information licensed by the two communication modes of the paper. -/
def Knows (c : Communication) (A : FetchStrategy) (w w' : FetchInstance)
    (i : Fin 2) (s : ℝ) : Prop :=
  match c with
  | .f2f => A.Learned w w' i s
  | .wireless => A.WirelessNews w w' s
  | .sr => False

/-- Physical and information constraints on trajectories. The same speed bound
applies whether the robot is empty or carrying the treasure. -/
structure Admissible (c : Communication) (A : FetchStrategy) : Prop where
  start : ∀ w, w.WellFormed → ∀ i, A.γ w i 0 = 0
  speed : ∀ w, w.WellFormed → ∀ i s t, 0 ≤ s → 0 ≤ t →
    dist (A.γ w i s) (A.γ w i t) ≤ |s - t|
  domain : ∀ w, w.WellFormed → ∀ i t, 0 ≤ t → ‖A.γ w i t‖ ≤ 1
  information : ∀ w w', w.WellFormed → w'.WellFormed → w.α = w'.α →
    ∀ i s, 0 ≤ s → A.γ w i s ≠ A.γ w' i s → Knows c A w w' i s

theorem Admissible.speedBounded {c : Communication} {A : FetchStrategy}
    (h : Admissible c A) {w : FetchInstance} (hw : w.WellFormed) (i : Fin 2) :
    SpeedBounded 1 (A.γ w i) := by
  intro s t hs hst
  simpa [abs_of_nonpos (sub_nonpos.mpr hst), one_mul] using
    h.speed w hw i s t hs (hs.trans hst)

private theorem Learned.event {A : FetchStrategy} {w w' : FetchInstance} {i : Fin 2}
    {s : ℝ} (h : A.Learned w w' i s) :
    ∃ u, 0 ≤ u ∧ u ≤ s ∧ A.Agree w w' i u ∧ A.Learned w w' i u := by
  cases h with
  | sees hu0 hu ha hn => exact ⟨_, hu0, hu, ha, .sees hu0 le_rfl ha hn⟩
  | meets hu0 hu ha hn => exact ⟨_, hu0, hu, ha, .meets hu0 le_rfl ha hn⟩
  | told hu0 hu ha hm hm' hk => exact ⟨_, hu0, hu, ha, .told hu0 le_rfl ha hm hm' hk⟩

private theorem Learned.observation_of_agreement {A : FetchStrategy} {w w' : FetchInstance}
    {i : Fin 2} {s : ℝ} (h : A.Learned w w' i s) :
    (∀ j, A.Agree w w' j s) → A.WirelessNews w w' s := by
  induction h with
  | sees hu0 hu ha hn => exact fun _ => ⟨_, _, hu0, hu, ha, hn⟩
  | @meets i j u s hu0 hu _ hn =>
    intro ha
    exact False.elim (hn (by rw [ha j u hu0 hu, ha i u hu0 hu]))
  | told _ hu _ _ _ _ ih =>
    intro ha
    exact (ih (fun j => (ha j).mono hu)).mono hu

private theorem exists_earliest_prefix (A : FetchStrategy) (w w' : FetchInstance) :
    ∃ i, ∀ u, A.Agree w w' i u → ∀ j, A.Agree w w' j u := by
  classical
  by_cases h : ∀ u, A.Agree w w' 0 u → A.Agree w w' 1 u
  · refine ⟨0, fun u hu j => ?_⟩
    fin_cases j
    · exact hu
    · exact h u hu
  · push Not at h
    obtain ⟨v, hv, hnv⟩ := h
    refine ⟨1, fun u hu j => ?_⟩
    fin_cases j
    · have huv : u ≤ v := le_of_not_ge (fun hvu => hnv (hu.mono hvu))
      exact hv.mono huv
    · exact hu

/-- The nonnegative times at which some robot's two trajectories disagree.
Its infimum can itself be a time of agreement. -/
def disagreementTimes (A : FetchStrategy) (w w' : FetchInstance) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ i, A.γ w i s ≠ A.γ w' i s}

/-- At the first possible divergence of the team, every path still agrees
and there has already been a distinguishing observation. In particular a
difference in meeting attendance cannot initiate divergence by itself. -/
theorem first_divergence {A : FetchStrategy} (h : Admissible .f2f A)
    {w w' : FetchInstance} (hw : w.WellFormed) (hw' : w'.WellFormed) (hα : w.α = w'.α)
    (hne : (A.disagreementTimes w w').Nonempty) :
    let d := sInf (A.disagreementTimes w w')
    0 ≤ d ∧ (∀ j, A.Agree w w' j d) ∧ A.WirelessNews w w' d := by
  classical
  let D := A.disagreementTimes w w'
  have hb : BddBelow D := ⟨0, fun _ ht => ht.1⟩
  have hd0 : 0 ≤ sInf D := le_csInf hne (fun _ ht => ht.1)
  have hlt : ∀ j t, 0 ≤ t → t < sInf D → A.γ w j t = A.γ w' j t := by
    intro j t ht htd
    by_contra hn
    exact (not_le_of_gt htd) (csInf_le hb ⟨ht, j, hn⟩)
  have hcommon : ∀ j, A.Agree w w' j (sInf D) := by
    intro j t ht htd
    rcases htd.lt_or_eq with htd | rfl
    · exact hlt j t ht htd
    · rcases hd0.eq_or_lt with hd | hd
      · rw [← hd, h.start w hw j, h.start w' hw' j]
      · exact agree_at_limit (h.speedBounded hw j) (h.speedBounded hw' j) hd (hlt j)
  obtain ⟨i, hi⟩ := exists_earliest_prefix A w w'
  have hdne : D.Nonempty := hne
  obtain ⟨s, hs0, j, hn⟩ := hne
  have hns : ¬ A.Agree w w' i s := fun ha => hn (hi s ha j s hs0 le_rfl)
  have hex : ∃ t, 0 ≤ t ∧ t ≤ s ∧ A.γ w i t ≠ A.γ w' i t := by
    by_contra! hsame
    exact hns (fun t ht hts => hsame t ht hts)
  obtain ⟨t, ht0, _, hnt⟩ := hex
  obtain ⟨u, _, _, hau, hlearn⟩ :=
    Learned.event (h.information w w' hw hw' hα i t ht0 hnt)
  have hud : u ≤ sInf D := by
    apply le_csInf hdne
    intro v hv
    by_contra! hvu
    obtain ⟨hv0, k, hkv⟩ := hv
    exact hkv (hi u hau k v hv0 hvu.le)
  exact ⟨hd0, hcommon, (hlearn.observation_of_agreement (fun j => (hcommon j).mono hud)).mono hud⟩

/-- Wireless robots can use any admissible face-to-face pair of trajectories. -/
theorem f2f_admissible_wireless {A : FetchStrategy} (h : Admissible .f2f A) :
    Admissible .wireless A := by
  refine ⟨h.start, h.speed, h.domain, ?_⟩
  intro w w' hw hw' hα i s hs hns
  have hmem : s ∈ A.disagreementTimes w w' := ⟨hs, i, hns⟩
  have hb : BddBelow (A.disagreementTimes w w') := ⟨0, fun _ ht => ht.1⟩
  exact (first_divergence h hw hw' hα ⟨s, hmem⟩).2.2.mono (csInf_le hb hmem)

end FetchStrategy
end MobilityMatters.Assemble.Search.Fetch
