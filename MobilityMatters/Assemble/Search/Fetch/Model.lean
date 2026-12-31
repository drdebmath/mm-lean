module

public import MobilityMatters.Assemble.Search.Fetch.Instance

@[expose] public section

/-!
# The two search-and-fetch models

The objective is delivery of the treasure by a robot. The real cost is the
strategy's deadline for the public arc distance. The first visitor carries the
treasure and may carry it at the same speed at which it searched.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] §1.1, p. 2 | `fetchModel`, `fetchArc` | DEFINED |
| Admitted placements at every public arc distance | `slice_nonempty`, `separated` | PROVED |
| Two boundary laps after a radial approach | `lap_admissible`, `lap_delivers`, `slice_solvable` | PROVED |
| Model checks for the information and delivery conditions | `clairvoyant_not_admissible`, `idle_fails` | PROVED |
| [Georgiou2019SearchFetch] Thms. 2.1, 3.1, 4.1 | Survey bounds | NOT STATED in this module |
-/

namespace MobilityMatters.Assemble.Search.Fetch

open MobilityMatters.Formalization (Assumptions Model)
open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Survey.EvacuationDisk
  (circlePoint circlePoint_mem_sphere dist_circlePoint_sq exists_angle
   startPoint norm_startPoint walkPos walkPos_zero walkPos_one dist_walkPos_le norm_walkPos_le)
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (hit_spec)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-- All source placements, including coincident and antipodal points. -/
abbrev World := {w : FetchInstance // w.WellFormed}

/-- The public advice. The generated real-parameter interface will read this accessor. -/
def fetchArc (w : World) : ℝ := w.1.α

/-- Both modes use the same placements and transport goal. -/
noncomputable def fetchModel (asm : Assumptions) (c : Communication) : Model where
  assumptions := asm
  World := World
  Algo := {A : FetchStrategy // FetchStrategy.Admissible c A}
  goal A w := ∃ d, A.1.Delivers w.1 d
  Solves A w := A.1.Delivers w.1 (A.1.T (fetchArc w))
  team _ := 2
  size _ := 1
  edges _ := 0
  degree _ := 2
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time A w := Nat.ceil (A.1.T (fetchArc w))
  cost A w := A.1.T (fetchArc w)

private theorem FetchInstance.treasure_ne_zero {w : FetchInstance} (hw : w.WellFormed) :
    w.treasure ≠ 0 := by
  intro hz
  have ht := hw.1
  rw [hz, norm_zero] at ht
  norm_num at ht

/-- Positive arc advice forces the two labelled points to be distinct. -/
theorem separated (w : World) (hα : 0 < fetchArc w) : w.1.exit ≠ w.1.treasure := by
  have hs : 0 < Real.sin (w.1.α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by unfold fetchArc at hα; linarith)
      (by linarith [w.2.2.2.2.1, Real.pi_pos])
  intro h
  have hd := w.2.2.2.2.2
  rw [h, dist_self] at hd
  linarith

/-- Every shorter arc distance in the source admits an ordered placement. -/
theorem slice_nonempty (α : ℝ) (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ∃ w : World, fetchArc w = α := by
  have he : ‖circlePoint α‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using circlePoint_mem_sphere α
  have hs : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hd : dist (circlePoint α) startPoint = 2 * Real.sin (α / 2) := by
    change dist (circlePoint α) (circlePoint 0) = _
    have hsq' : dist (circlePoint α) (circlePoint 0) ^ 2 = (2 * Real.sin (α / 2)) ^ 2 := by
      have hcos := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at hcos
      have hsq₀ := dist_circlePoint_sq α 0
      rw [sub_zero, hcos] at hsq₀
      nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
    exact (pow_left_inj₀ dist_nonneg (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp hsq'
  exact ⟨⟨⟨startPoint, circlePoint α, α⟩, norm_startPoint, he, hα₀, hαπ, hd⟩, rfl⟩

/-- Robot 0 walks to the boundary and around it twice by its deadline. Robot 1 stays
at the centre. The trajectory is independent of both hidden points. -/
noncomputable def lapStrategy : FetchStrategy where
  γ _ i t := if i = 0 then walkPos t else 0
  T _ := 1 + 4 * Real.pi

private theorem walk_speed : SpeedBounded 1 walkPos := by
  intro s t hs hst
  simpa using dist_walkPos_le hs hst

theorem lap_admissible (c : Communication) : FetchStrategy.Admissible c lapStrategy := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ h => (h rfl).elim⟩
  · intro w hw i
    simp [lapStrategy]
  · intro w hw i s t hs ht
    by_cases hi : i = 0
    · rcases le_total s t with hst | hts
      · simpa [lapStrategy, hi, abs_of_nonpos (sub_nonpos.mpr hst)] using dist_walkPos_le hs hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hts), dist_comm]
        simpa [lapStrategy, hi] using dist_walkPos_le ht hts
    · simp [lapStrategy, hi]
  · intro w hw i t ht
    by_cases hi : i = 0
    · simpa [lapStrategy, hi] using norm_walkPos_le ht
    · simp [lapStrategy, hi]

private theorem walk_at_angle {θ : ℝ} (hθ : 0 ≤ θ) :
    walkPos (1 + θ) = circlePoint θ := by
  rcases hθ.eq_or_lt with hθ | hθ
  · rw [← hθ, add_zero, walkPos_one]
    rfl
  · rw [walkPos, ite_eq_right (by linarith : ¬ 1 + θ ≤ 1), show 1 + θ - 1 = θ by ring]

private theorem walk_hits_both_laps {p : Point} (hp : ‖p‖ = 1) :
    ∃ t, 1 ≤ t ∧ t ≤ 1 + 2 * Real.pi ∧
      walkPos t = p ∧ walkPos (t + 2 * Real.pi) = p := by
  have hp' : p ∈ Metric.sphere (0 : Point) 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hp
  obtain ⟨θ, hθ0, hθπ, hθp⟩ := exists_angle ⟨p, hp'⟩
  change circlePoint θ = p at hθp
  refine ⟨1 + θ, by linarith, by linarith, (walk_at_angle hθ0).trans hθp, ?_⟩
  rw [add_assoc, walk_at_angle (by linarith [Real.pi_pos] : 0 ≤ θ + 2 * Real.pi), ← hθp]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [Real.cos_add_two_pi]
  · simp [Real.sin_add_two_pi]

/-- The first treasure visit is in the first lap. The second lap supplies an
exit visit after it, even when the exit was also visited before pickup. -/
theorem lap_delivers (w : World) :
    lapStrategy.Delivers w.1 (lapStrategy.T (fetchArc w)) := by
  obtain ⟨u, hu1, huπ, hut, _⟩ := walk_hits_both_laps w.2.1
  obtain ⟨v, hv1, hvπ, _, hve⟩ := walk_hits_both_laps w.2.2.1
  obtain ⟨t, ht0, htp, hfirst⟩ := hit_spec walk_speed ⟨u, by linarith, hut⟩
  have htu := hfirst u (by linarith) hut
  refine ⟨0, t, v + 2 * Real.pi, ht0, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · change v + 2 * Real.pi ≤ 1 + 4 * Real.pi
    linarith
  · simpa [lapStrategy] using htp
  · intro i r hr0 hrt
    by_cases hi : i = 0
    · intro hr
      have hr' : walkPos r = w.1.treasure := by simpa [lapStrategy, hi] using hr
      exact (not_le_of_gt hrt) (hfirst r hr0 hr')
    · simpa [lapStrategy, hi] using (FetchInstance.treasure_ne_zero w.2).symm
  · simpa [lapStrategy] using hve

/-- One admissible algorithm solves every placement at the chosen arc distance. -/
theorem slice_solvable (asm : Assumptions) (c : Communication) (α : ℝ)
    (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ∃ A : (fetchModel asm c).Algo,
      (∃ w : (fetchModel asm c).World, fetchArc w = α ∧ (fetchModel asm c).admits A w) ∧
      ∀ w : (fetchModel asm c).World, fetchArc w = α → (fetchModel asm c).Solves A w := by
  refine ⟨⟨lapStrategy, lap_admissible c⟩, ?_, fun w _ => lap_delivers w⟩
  obtain ⟨w, hw⟩ := slice_nonempty α hα₀ hαπ
  exact ⟨w, hw, trivial⟩

/-- The clairvoyant trajectory used to test the information rule. -/
noncomputable def directToExit : FetchStrategy where
  γ w _ t := min t 1 • w.exit
  T _ := 1

/-- Moving straight to a hidden exit can violate even wireless causality.
The two placements share `α = 0` and have opposite locations. -/
theorem clairvoyant_not_admissible (c : Communication) :
    ¬ FetchStrategy.Admissible c directToExit := by
  intro h
  let w : FetchInstance := ⟨startPoint, startPoint, 0⟩
  let w' : FetchInstance := ⟨-startPoint, -startPoint, 0⟩
  have hw : w.WellFormed := by simp [w, FetchInstance.WellFormed, norm_startPoint, Real.pi_nonneg]
  have hw' : w'.WellFormed := by simp [w', FetchInstance.WellFormed, norm_startPoint, Real.pi_nonneg]
  have hne (i : Fin 2) : directToExit.γ w i 1 ≠ directToExit.γ w' i 1 := by
    intro he
    have hx := congrArg (fun p : Point => p 0) he
    norm_num [directToExit, w, w', startPoint] at hx
  have noNews : ¬ directToExit.WirelessNews w w' 1 := by
    rintro ⟨j, u, hu0, hu1, ha, hn⟩
    have hu : u < 1 := lt_of_le_of_ne hu1 (fun he => hne j (ha 1 (by norm_num) he.ge))
    have noSite {z : FetchInstance} (hz : z.WellFormed) :
        directToExit.observe z j u = (false, false) := by
      have hg : ‖directToExit.γ z j u‖ = u := by
        simp [directToExit, min_eq_left hu.le, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hu0, hz.2.1]
      have hT : directToExit.γ z j u ≠ z.treasure := fun he => by
        rw [he, hz.1] at hg
        linarith
      have hE : directToExit.γ z j u ≠ z.exit := fun he => by
        rw [he, hz.2.1] at hg
        linarith
      simp [FetchStrategy.observe, hT, hE]
    exact hn ((noSite hw).trans (noSite hw').symm)
  cases c with
  | wireless => exact noNews (h.information w w' hw hw' rfl 0 1 (by norm_num) (hne 0))
  | f2f =>
    exact noNews
      ((FetchStrategy.f2f_admissible_wireless h).information w w' hw hw' rfl 0 1
        (by norm_num) (hne 0))
  | sr => exact h.information w w' hw hw' rfl 0 1 (by norm_num) (hne 0)

/-- Staying at the centre cannot pick up the treasure for any deadline. -/
theorem idle_fails (w : World) (d : ℝ) :
    ¬ FetchStrategy.Delivers ⟨fun _ _ _ => 0, fun _ => d⟩ w.1 d := by
  rintro ⟨_, _, _, _, _, _, hp, _, _⟩
  exact FetchInstance.treasure_ne_zero w.2 hp.symm

end MobilityMatters.Assemble.Search.Fetch
