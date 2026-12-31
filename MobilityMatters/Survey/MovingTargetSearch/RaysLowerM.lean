module

public import MobilityMatters.Techniques.Search.Star
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwaySpeed
public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.RaysTwoSrAwayDistance

@[expose] public section

/-!
# Moving-target search on `m` rays: two robots need the ratio `m` ([Jawhar2026Capturing], Lemma 4.1)

Two unit-speed robots on the star of `m` rays, a target moving away from the origin.  Whatever
the robots know of the target (its speed, its distance) and however they communicate, every
strategy that captures every target has, for every number `m ≥ 2` of rays, a target on `m`
rays whose capture takes at least `m` times the optimal time (`rays_two_lower`).

**The adversary.**  The `m` instances `lbInst m r`: the target stands still (`u = 0`) at
distance `1` on ray `r`.  They look the same to the robots (same team, same `m`, same `d` and
`u`), so the runs agree until a robot meets the target in one of them (`CommOk.met`).  Let
`τ_r` be the first time some robot meets the target of run `r` (`first_meet`, a closed set),
and `r*` the ray with the largest `τ_r`.  In the run of `r*`, by the time `τ_r` some robot
has stood on the point at distance `1` of every ray `r` (the runs of `r` and `r*` agree up to
`τ_r`, `agree_at`), and at the capture time `t_c` both robots stand on the point of ray `r*`.
A robot that visits the points of `j` different rays at distance `1` needs the time `2j - 1`
(`visits_lower`: it starts at the origin, and between two rays it passes through the junction,
the crossing lemma of `Techniques/Search/Star.lean`).  The two robots visit `m + 1`
points between them (the point of ray `r*` twice), so `2 t_c ≥ 2(m+1) - 2`: `t_c ≥ m`, while
the optimal time is `1`.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.RaysLowerM

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Assemble.Search (Communication Learns rayPoint starPlane)
open MobilityMatters.Survey.MovingTargetSearch.Models
open MobilityMatters.Techniques.Search.Star (rayPoint_zero dist_rayPoint_zero)

/-! ## Paths of the star -/

/-- **The first meeting** of a finite team with a point is attained. -/
lemma first_meet {k : ℕ} (g : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (P : EuclideanSpace ℝ (Fin 2))
    (hlip : ∀ i s t, 0 ≤ s → s ≤ t → dist (g i s) (g i t) ≤ t - s)
    (hex : ∃ t, 0 ≤ t ∧ ∃ i, g i t = P) :
    ∃ τ, 0 ≤ τ ∧ (∃ i, g i τ = P) ∧ ∀ t, 0 ≤ t → (∃ i, g i t = P) → τ ≤ t := by
  set S : Set ℝ := ⋃ i, Set.Ici 0 ∩ g i ⁻¹' {P} with hS
  have hcl : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro i
    exact (MobilityMatters.Techniques.Search.Star.continuousOn_of_lip
      (hlip i)).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hmem : ∀ t, t ∈ S ↔ 0 ≤ t ∧ ∃ i, g i t = P := by
    intro t
    simp only [hS, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, h0, h⟩; exact ⟨h0, i, h⟩
    · rintro ⟨h0, i, h⟩; exact ⟨i, h0, h⟩
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, (hmem t).2 ht⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => ((hmem s).1 hs).1⟩
  have hin := (hmem _).1 (hcl.csInf_mem hne hbdd)
  exact ⟨sInf S, hin.1, hin.2, fun t ht hi => csInf_le hbdd ((hmem t).2 ⟨ht, hi⟩)⟩

/-- Two paths of unit speed that agree before the time `e > 0` agree at `e`. -/
lemma agree_at {f g : ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ} (he : 0 < e)
    (hf : ∀ s t, 0 ≤ s → s ≤ t → dist (f s) (f t) ≤ t - s)
    (hg : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hagree : ∀ s, 0 ≤ s → s < e → f s = g s) : f e = g e := by
  apply dist_le_zero.1
  apply le_of_forall_pos_le_add
  intro δ hδ
  set s := max 0 (e - δ / 2) with hs_def
  have hs0 : 0 ≤ s := le_max_left _ _
  have hse : s < e := max_lt he (by linarith)
  have hes : e - s ≤ δ / 2 := by have := le_max_right 0 (e - δ / 2); linarith
  have h1 := hf s e hs0 hse.le
  have h2 := hg s e hs0 hse.le
  have h3 := dist_triangle (f e) (f s) (g e)
  rw [dist_comm] at h1
  have h4 : dist (f s) (g e) ≤ e - s := by rw [hagree s hs0 hse]; exact h2
  linarith

/-- **A robot that visits the points at distance `1` of `n + 1` different rays** needs the
time `2n + 1`: it starts at the origin and passes through the junction between two rays. -/
lemma visits_lower {m : ℕ} (hm : 2 ≤ m) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane m) (h0 : g 0 = 0) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n + 1 → (∀ r ∈ S, r < m) → (∀ r ∈ S, 0 ≤ a r) →
      (∀ r ∈ S, g (a r) = rayPoint m r 1) → ∃ r ∈ S, 2 * (n : ℝ) + 1 ≤ a r := by
  intro n
  induction n with
  | zero =>
    intro S hS _ ha hg
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hS
    refine ⟨r, Finset.mem_singleton_self r, ?_⟩
    have h := hlip 0 (a r) le_rfl (ha r (Finset.mem_singleton_self r))
    rw [h0, hg r (Finset.mem_singleton_self r), dist_comm, dist_rayPoint_zero] at h
    norm_num at h ⊢
    linarith
  | succ n ih =>
    intro S hS hm' ha hg
    have hne : S.Nonempty := by rw [← Finset.card_pos, hS]; omega
    obtain ⟨r0, hr0, hmax⟩ := S.exists_max_image a hne
    have hcard : (S.erase r0).card = n + 1 := by
      rw [Finset.card_erase_of_mem hr0, hS]; rfl
    obtain ⟨r', hr', hle⟩ := ih (S.erase r0) hcard
      (fun r hr => hm' r (Finset.mem_of_mem_erase hr))
      (fun r hr => ha r (Finset.mem_of_mem_erase hr))
      (fun r hr => hg r (Finset.mem_of_mem_erase hr))
    have hr'S := Finset.mem_of_mem_erase hr'
    have hne' : r' ≠ r0 := Finset.ne_of_mem_erase hr'
    have hord : a r' ≤ a r0 := hmax r' hr'S
    obtain ⟨u, hu1, hu2, hgu⟩ := MobilityMatters.Techniques.Search.Star.crossing hm hlip
      hstar (ha r' hr'S) hord (hm' r' hr'S) (hm' r0 hr0) hne' one_pos one_pos (hg r' hr'S)
      (hg r0 hr0)
    have d1 := hlip (a r') u (ha r' hr'S) hu1.le
    have d2 := hlip u (a r0) (le_trans (ha r' hr'S) hu1.le) hu2.le
    rw [hg r' hr'S, hgu, dist_rayPoint_zero] at d1
    rw [hg r0 hr0, hgu, dist_comm, dist_rayPoint_zero] at d2
    norm_num at d1 d2
    refine ⟨r0, hr0, ?_⟩
    push_cast
    linarith

/-! ## The adversary's instances -/

/-- The target stands still (`u = 0`) at distance `1` on ray `r` of the star of `m` rays. -/
def lbInst (m r : ℕ) : MTInstance := ⟨2, m, r, false, 1, 0⟩

/-- **The adversary's instances are admitted**: for an axes record with two robots, the domain
`rays` and the direction `away`, and for `2 ≤ m` and `r < m`, `lbInst m r` is well formed.  Used
by `rays_two_lower` and `rays_two_lower_attained`. -/
lemma lbInst_wf {axes : MTAxes} (hrob : axes.robots = .two) (hdom : axes.domain = .rays)
    (hdir : axes.direction = .away) {m r : ℕ} (hm : 2 ≤ m) (hr : r < m) :
    WellFormed axes (lbInst m r) := by
  refine ⟨?_, ?_, ?_, le_rfl, le_rfl, fun _ => by norm_num [lbInst]⟩
  · rw [hrob]; rfl
  · rw [hdom]; exact ⟨hm, hr⟩
  · rw [hdir]; rfl

/-- The target of `lbInst m r` stands at every time on the point of ray `r` at distance `1`,
`rayPoint m r 1`, as the static target is.  Used by `rays_two_lower`. -/
lemma lbInst_target (m r : ℕ) (t : ℝ) : targetPos (lbInst m r) t = rayPoint m r 1 := by
  simp [targetPos, targetDist, lbInst]

/-- The optimal time of `lbInst m r` is `1`: a robot walks straight to the static target at
distance `1`.  Used by `rays_two_lower`. -/
lemma lbInst_opt (m r : ℕ) : optTime (lbInst m r) = 1 := by
  simp [optTime, lbInst]

/-! ## The lower bound -/

/-- **Two robots on `m` rays need the ratio `m`** [Jawhar2026Capturing, Lemma 4.1]: every
admissible strategy that captures every target has, on `m` rays, a static target at distance
`1` whose claimed ratio is at least `m`. -/
theorem rays_two_lower (axes : MTAxes) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away) (alg : MTStrategy)
    (hadm : Admissible axes alg) (hk : alg.k = 2)
    (hsolves : ∀ w, WellFormed axes w → w.k = alg.k → CapturesWithin alg w)
    {m : ℕ} (hm : 2 ≤ m) : ∃ r, r < m ∧ (m : ℝ) ≤ alg.T (lbInst m r) := by
  obtain ⟨-, hstart, hspeed, hstar, hcomm⟩ := hadm
  have hwf : ∀ r, r < m → WellFormed axes (lbInst m r) := fun r hr =>
    lbInst_wf hrob hdom hdir hm hr
  have hlip : ∀ r, r < m → ∀ i s t, 0 ≤ s → s ≤ t →
      dist (alg.γ (lbInst m r) i s) (alg.γ (lbInst m r) i t) ≤ t - s := by
    intro r hr i s t hs hst
    have := hspeed (lbInst m r) (hwf r hr) i s t hs hst
    linarith
  have hcap : ∀ r, r < m → CapturesWithin alg (lbInst m r) := fun r hr =>
    hsolves _ (hwf r hr) (by rw [hk]; rfl)
  set i0 : Fin alg.k := ⟨0, by omega⟩ with hi0
  set i1 : Fin alg.k := ⟨1, by omega⟩ with hi1
  have hcases : ∀ i : Fin alg.k, i = i0 ∨ i = i1 := by
    intro i
    have := i.isLt
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  -- the first meeting of every run
  have hfirst : ∀ r, r < m → ∃ τ, 0 ≤ τ ∧ (∃ i, alg.γ (lbInst m r) i τ = rayPoint m r 1) ∧
      ∀ t, 0 ≤ t → (∃ i, alg.γ (lbInst m r) i t = rayPoint m r 1) → τ ≤ t := by
    intro r hr
    apply first_meet _ _ (hlip r hr)
    obtain ⟨t, ht0, -, htc⟩ := hcap r hr
    exact ⟨t, ht0, i0, by rw [htc i0, lbInst_target]⟩
  choose! τ hτ0 hτmeet hτmin using hfirst
  have hτ1 : ∀ r, r < m → 1 ≤ τ r := by
    intro r hr
    obtain ⟨i, hi⟩ := hτmeet r hr
    have h := hlip r hr i 0 (τ r) le_rfl (hτ0 r hr)
    rw [hstart _ (hwf r hr) i, hi, dist_comm, dist_rayPoint_zero] at h
    norm_num at h
    linarith
  -- the runs agree until the first meeting in one of them
  have hagree : ∀ r r', r < m → r' < m → ∀ i s, 0 ≤ s → s < τ r → s < τ r' →
      alg.γ (lbInst m r) i s = alg.γ (lbInst m r') i s := by
    intro r r' hr hr' i s hs h1 h2
    by_contra hne
    have hsame : SameKnown axes.knowledge (lbInst m r) (lbInst m r') :=
      ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨j, v, hv0, hvs, hmet⟩ :=
      CommOk.met (hcomm _ _ (hwf r hr) (hwf r' hr')) hsame i s hs hne
    rcases hmet with h | h
    · have := hτmin r hr v hv0 ⟨j, by rw [Met, lbInst_target] at h; exact h⟩
      linarith
    · have := hτmin r' hr' v hv0 ⟨j, by rw [Met, lbInst_target] at h; exact h⟩
      linarith
  -- the last ray met
  obtain ⟨rs, hrs, hmax⟩ := (Finset.range m).exists_max_image τ ⟨0, by simp; omega⟩
  rw [Finset.mem_range] at hrs
  have hmax' : ∀ r, r < m → τ r ≤ τ rs := fun r hr => hmax r (Finset.mem_range.2 hr)
  have : Nonempty (Fin alg.k) := ⟨i0⟩
  choose! jr hjr using hτmeet
  -- in the run of `rs`, robot `jr r` stands on the point of ray `r` at `τ r`
  have hvisit : ∀ r, r < m → alg.γ (lbInst m rs) (jr r) (τ r) = rayPoint m r 1 := by
    intro r hr
    rw [← hjr r hr]
    symm
    apply agree_at (by linarith [hτ1 r hr]) (hlip r hr (jr r)) (hlip rs hrs (jr r))
    intro s hs hsr
    exact hagree r rs hr hrs (jr r) s hs hsr (lt_of_lt_of_le hsr (hmax' r hr))
  -- the capture of the target of `rs`
  obtain ⟨tc, htc0, htcT, htc⟩ := hcap rs hrs
  rw [lbInst_opt, mul_one] at htcT
  have htcP : ∀ i, alg.γ (lbInst m rs) i tc = rayPoint m rs 1 := fun i => by
    rw [htc i, lbInst_target]
  have htcτ : τ rs ≤ tc := hτmin rs hrs tc htc0 ⟨i0, htcP i0⟩
  -- what each robot visits
  set a : ℕ → ℝ := fun r => if r = rs then tc else τ r with ha
  set S : Fin alg.k → Finset ℕ := fun i =>
    insert rs ((Finset.range m).filter (fun r => jr r = i)) with hS
  have hbound : ∀ i, 2 * ((S i).card : ℝ) - 1 ≤ tc := by
    intro i
    have hpos : 0 < (S i).card := Finset.card_pos.2 ⟨rs, Finset.mem_insert_self _ _⟩
    have hmemS : ∀ r ∈ S i, r < m ∧ (r = rs ∨ jr r = i) := by
      intro r hr
      rcases Finset.mem_insert.1 hr with h | h
      · exact ⟨h ▸ hrs, Or.inl h⟩
      · rw [Finset.mem_filter, Finset.mem_range] at h
        exact ⟨h.1, Or.inr h.2⟩
    obtain ⟨r, hr, hle⟩ := visits_lower hm (hlip rs hrs i) (fun t ht => hstar _ (hwf rs hrs) i t ht)
      (hstart _ (hwf rs hrs) i) a ((S i).card - 1) (S i) (by omega)
      (fun r hr => (hmemS r hr).1)
      (fun r hr => by
        simp only [ha]; split_ifs
        · exact htc0
        · exact hτ0 r (hmemS r hr).1)
      (fun r hr => by
        simp only [ha]; split_ifs with h
        · rw [h]; exact htcP i
        · rcases (hmemS r hr).2 with h' | h'
          · exact absurd h' h
          · rw [← h']; exact hvisit r (hmemS r hr).1)
    have har : a r ≤ tc := by
      simp only [ha]; split_ifs
      · exact le_rfl
      · exact (hmax' r (hmemS r hr).1).trans htcτ
    have hc : (((S i).card - 1 : ℕ) : ℝ) = ((S i).card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at hle
    linarith
  -- the two robots visit `m + 1` points between them
  have hunion : Finset.range m ⊆ S i0 ∪ S i1 := by
    intro r hr
    rw [Finset.mem_union]
    rcases hcases (jr r) with h | h
    · left; exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, h⟩)
    · right; exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, h⟩)
  have hinter : 0 < (S i0 ∩ S i1).card :=
    Finset.card_pos.2 ⟨rs, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_self _ _⟩⟩
  have hsum : m + 1 ≤ (S i0).card + (S i1).card := by
    rw [← Finset.card_union_add_card_inter]
    have := Finset.card_le_card hunion
    rw [Finset.card_range] at this
    omega
  have hsumR : (m : ℝ) + 1 ≤ ((S i0).card : ℝ) + ((S i1).card : ℝ) := by exact_mod_cast hsum
  refine ⟨rs, hrs, ?_⟩
  have h0 := hbound i0
  have h1 := hbound i1
  linarith

private theorem rays_two_lower_attained (axes : MTAxes) (goal : MTGoal)
    (hrob : axes.robots = .two) (hdom : axes.domain = .rays) (hdir : axes.direction = .away) :
    ∀ alg : (assemble axes goal).Algo,
      (∀ w : (assemble axes goal).World, (assemble axes goal).admits alg w →
        (assemble axes goal).Solves alg w) →
      ∀ w₀ : (assemble axes goal).World,
        ∃ w₁ : (assemble axes goal).World, (assemble axes goal).admits alg w₁ ∧
          (assemble axes goal).edges w₁ = (assemble axes goal).edges w₀ ∧
          ((assemble axes goal).edges w₀ : ℝ) ≤ (assemble axes goal).cost alg w₁ := by
  intro alg hsolves w₀
  have hk : alg.1.k = 2 := by
    have := alg.2.1
    rw [hrob] at this
    exact this
  have hm : 2 ≤ w₀.1.m := by
    have := w₀.2.2.1
    rw [hdom] at this
    exact this.1
  obtain ⟨r, hr, hT⟩ := rays_two_lower axes hrob hdom hdir alg.1 alg.2 hk
    (fun w hw hwk => hsolves ⟨w, hw⟩ hwk) hm
  exact ⟨⟨lbInst w₀.1.m r, lbInst_wf hrob hdom hdir hm hr⟩, hk.symm, rfl, hT⟩

/-- **The rows' shape**: in the model of a variant with two robots on `m` rays and a target
moving away, every strategy that captures every admitted target has, for every admitted
instance `w₀`, an admitted instance with the same number of rays whose time is at least
that number. -/
theorem rays_two_lower_rows (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away) :
    ∀ alg : (assemble axes goal).Algo, (∃ w : (assemble axes goal).World,
      (assemble axes goal).admits alg w) →
      (∀ w : (assemble axes goal).World, (assemble axes goal).admits alg w →
        (assemble axes goal).Solves alg w) →
      ∀ w₀ : (assemble axes goal).World, (assemble axes goal).admits alg w₀ →
        ∃ w₁ : (assemble axes goal).World, (assemble axes goal).admits alg w₁ ∧
          (assemble axes goal).edges w₁ = (assemble axes goal).edges w₀ ∧
          (¬ (assemble axes goal).timeBounded alg w₁ ∨
            (assemble axes goal).edges w₁ ≤ (assemble axes goal).time alg w₁) := by
  intro alg _ hsolves w₀ _
  obtain ⟨w₁, hw₁, hm, hT⟩ :=
    rays_two_lower_attained axes goal hrob hdom hdir alg hsolves w₀
  refine ⟨w₁, hw₁, hm, Or.inr ?_⟩
  change (assemble axes goal).edges w₁ ≤ Nat.ceil ((assemble axes goal).cost alg w₁)
  rw [hm]
  exact Nat.cast_le.1 (hT.trans (Nat.le_ceil _))

/-- **Lemma 4.1 ([Jawhar2026Capturing], p. 11).** For each number of rays, the worst-case
real competitive ratio of two robots is at least that number. -/
theorem rays_two_lower_real (axes : MTAxes) (goal : MTGoal) (hrob : axes.robots = .two)
    (hdom : axes.domain = .rays) (hdir : axes.direction = .away) :
    RNeedsAt (assemble axes goal) (fun w => (assemble axes goal).edges w)
      (fun _ => True) (fun w => ((assemble axes goal).edges w : ℝ)) := by
  apply RNeedsAt.of_attained
  intro alg hsolves w₀ _ _
  exact rays_two_lower_attained axes goal hrob hdom hdir alg hsolves w₀

/-! ## The rows -/

namespace Rows

/-- **Row: [Jawhar2026Capturing, Lemma 4.1]**, a sender and a receiver on `m` rays knowing `u`:
for every number `m` of rays, a target forcing a real competitive ratio of at least `m`. -/
theorem obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_speed_0
      model_rays_two_sr_away_speed model_rays_two_sr_away_speed_assumptions :=
  rays_two_lower_real axes_rays_two_sr_away_speed familyGoal rfl rfl rfl

/-- **Row: [Jawhar2026Capturing, Lemma 4.1]**, a sender and a receiver on `m` rays knowing `d`:
for every number `m` of rays, a target forcing a real competitive ratio of at least `m`. -/
theorem obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0 :
    Claims.moving_target_search.obligation_lb_Jawhar2026Capturing_rays_two_sr_away_distance_0
      model_rays_two_sr_away_distance model_rays_two_sr_away_distance_assumptions :=
  rays_two_lower_real axes_rays_two_sr_away_distance familyGoal rfl rfl rfl

end Rows

end MobilityMatters.Survey.MovingTargetSearch.RaysLowerM
