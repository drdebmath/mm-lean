module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious

@[expose] public section

/-!
# Uniform circle formation in ASYNC: one event of Move All to SEC

Source: [Flocchini2017Uniform], Lemma 5.3.3, pp. 58–59.

The argument is the event induction of `AsyncCircleCautiousEvents.cautious_arrival_or_annulus`,
rebuilt on the lightweight model lemmas of `AsyncCirclePhaseCautious` (`pc_look`, `pc_other`,
`pc_frozen_iff`, `pc_segment_spec`) so that the import closure stays small, and with the radial
tracks exposed. Over the prefix every robot stays on the segment from its start to the end of its
track (its foot on `SEC` for a mover, its start otherwise), and its pending *Move* ends between its
position and that endpoint. If every mover has arrived, every pending end is the position: the
swarm is frozen. Otherwise, if no robot lies in the open annulus, every robot is at its start or
at its endpoint; a mover still at its start lies on `SEC/3`, so every nontrivial command of the
prefix is issued to a robot on `SEC/3` (minimal radius), and `CritOk.annulus_stop` puts it strictly
inside the open annulus: no robot is commanded to its endpoint, so no robot has moved.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.3, outward event and annulus | `invalid_outward_event` | PROVED |
| the same, for either direction of a cautious move | `ie_core` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- An idle robot has no pending Move: its pending end `pcPend` equals its current position. -/
theorem ie_pend_idle {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (i : Fin n)
    (h : (r.state t).phase i = .idle) : pcPend r t i = r.posAt t i := by
  unfold pcPend pcPendS
  rw [h]
  rfl

/-- Radial segment lemma: if `x` lies in the closed annulus `R/3 ≤ dist x c ≤ R`, and `ρ` is `R` or `R/3`, then every point `p` of the segment from `x` to the radial projection of `x` onto the circle of radius `ρ` stays in the annulus, and is either `x`, that projection, or strictly inside the open annulus. -/
theorem ie_radial {c x p : P} {ρ R : ℝ} (hd : 0 < dist x c) (hρ : ρ = R ∨ ρ = R / 3)
    (hR : 0 < R) (hx3 : R / 3 ≤ dist x c) (hxR : dist x c ≤ R)
    (hp : p ∈ segment ℝ x (c + (ρ / dist x c) • (x - c))) :
    R / 3 ≤ dist p c ∧ dist p c ≤ R ∧
      (p = x ∨ p = c + (ρ / dist x c) • (x - c) ∨ (R / 3 < dist p c ∧ dist p c < R)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hρ1 : R / 3 ≤ ρ := by rcases hρ with rfl | rfl <;> linarith
  have hρ2 : ρ ≤ R := by rcases hρ with rfl | rfl <;> linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hrepr : a • x + b • (c + (ρ / dist x c) • (x - c)) =
      c + (a + b * (ρ / dist x c)) • (x - c) := by
    rw [show a = 1 - b by linarith]; module
  have hco : 0 ≤ a + b * (ρ / dist x c) := by
    have : 0 ≤ ρ / dist x c := div_nonneg hρ0 hd.le
    positivity
  have hdist : dist (a • x + b • (c + (ρ / dist x c) • (x - c))) c = a * dist x c + b * ρ := by
    rw [hrepr, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hco,
      ← dist_eq_norm, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  rw [hdist]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rcases hb.lt_or_eq with hb' | hb'
  · rcases ha.lt_or_eq with ha' | ha'
    · by_cases hdρ : dist x c = ρ
      · left
        rw [← hdρ, div_self hd.ne', one_smul, add_sub_cancel, ← add_smul, hab, one_smul]
      · right; right
        rcases hρ with h | h
        · subst h
          have hlt : dist x c < ρ := lt_of_le_of_ne hxR hdρ
          constructor
          · nlinarith [mul_pos hb' (sub_pos.mpr hlt)]
          · nlinarith [mul_pos ha' (sub_pos.mpr hlt)]
        · subst h
          have hlt : R / 3 < dist x c := lt_of_le_of_ne hx3 (Ne.symm hdρ)
          constructor
          · nlinarith [mul_pos ha' (sub_pos.mpr hlt)]
          · nlinarith [mul_pos hb' hR]
    · right; left
      rw [← ha', zero_smul, zero_add, show b = 1 by linarith, one_smul]
  · left
    rw [← hb', zero_smul, add_zero, show a = 1 by linarith, one_smul]

/-- Radial track of a cautious move: for a robot at `x` in the closed annulus of the smallest enclosing circle `SEC` of `S` (radius `R`, `R/3 ≤ dist ≤ R`), every point `p` of the segment from `x` to its end `pcEnd S dir x` stays in the annulus, and is `x`, the end, or strictly inside the open annulus. -/
theorem ie_track {S : Finset P} {dir : Bool} {x p : P} (hr : 0 < radius S)
    (hx3 : radius S / 3 ≤ dist x (center S)) (hxR : dist x (center S) ≤ radius S)
    (hp : p ∈ segment ℝ x (pcEnd S dir x)) :
    radius S / 3 ≤ dist p (center S) ∧ dist p (center S) ≤ radius S ∧
      (p = x ∨ p = pcEnd S dir x ∨
        (radius S / 3 < dist p (center S) ∧ dist p (center S) < radius S)) := by
  rw [pcEnd_formula] at hp ⊢
  exact ie_radial (lt_of_lt_of_le (by positivity) hx3) (by cases dir <;> simp) hr hx3 hxR hp

/-- The end of a cautious move from `x` (not at the centre) lies at distance `radius S` from the centre of `SEC` if `dir` is outward, and at `radius S / 3` otherwise. -/
theorem ie_end_dist {S : Finset P} {dir : Bool} {x : P} (hr : 0 < radius S)
    (hd : 0 < dist x (center S)) :
    dist (pcEnd S dir x) (center S) = if dir then radius S else radius S / 3 := by
  rw [pcEnd_formula]
  exact pc_radial_dist hd (by cases dir <;> simp <;> linarith)

/-- One event along a cautious prefix (either direction) from a frozen start: the radial tracks
contain the successor positions; arrival of all movers freezes the swarm; otherwise the
configuration is unchanged or some robot lies in the open annulus. -/
theorem ie_core {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hC : CritOk W Fs Cr n) {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg))
    {u s : ℕ} {dir : Bool} {movers : Finset (Fin n)}
    (hfrozen : FrozenAt r u) (hp : CautiousPrefix W Fs r u s dir movers)
    (hI : ∀ v ≤ s, Function.Injective (r.posAt v))
    (hr : 0 < radius (cfgAt r u))
    (hbound : ∀ x ∈ cfgAt r u, radius (cfgAt r u) / 3 ≤ dist x (center (cfgAt r u)))
    (E : Fin n → P)
    (hE : E = fun i => if i ∈ movers then pcEnd (cfgAt r u) dir (r.posAt u i) else r.posAt u i) :
    (∀ i, r.posAt (s + 1) i ∈ segment ℝ (r.posAt u i) (E i)) ∧
    ((∀ i ∈ movers, r.posAt (s + 1) i = pcEnd (cfgAt r u) dir (r.posAt u i)) →
        FrozenAt r (s + 1)) ∧
      (¬ (∀ i ∈ movers, r.posAt (s + 1) i = pcEnd (cfgAt r u) dir (r.posAt u i)) →
        r.posAt (s + 1) = r.posAt u ∨
        ∃ i, radius (cfgAt r u) / 3 < dist (r.posAt (s + 1) i) (center (cfgAt r u)) ∧
          dist (r.posAt (s + 1) i) (center (cfgAt r u)) < radius (cfgAt r u)) := by
  have hEm : ∀ i ∈ movers, E i = pcEnd (cfgAt r u) dir (r.posAt u i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have hEn : ∀ i ∉ movers, E i = r.posAt u i := by
    intro i hi; rw [hE]; exact ite_eq_right hi
  have hx0in : ∀ i, r.posAt u i ∈ cfgAt r u := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hxR : ∀ i, dist (r.posAt u i) (center (cfgAt r u)) ≤ radius (cfgAt r u) := fun i =>
    (isSED_center ⟨_, hx0in i⟩).1 _ (hx0in i)
  have hx3 : ∀ i, radius (cfgAt r u) / 3 ≤ dist (r.posAt u i) (center (cfgAt r u)) := fun i =>
    hbound _ (hx0in i)
  have hd : ∀ i, 0 < dist (r.posAt u i) (center (cfgAt r u)) := fun i =>
    lt_of_lt_of_le (by positivity) (hx3 i)
  have hcard : ∀ t, t ≤ s → (cfgAt r t).card = n := by
    intro t ht
    simp [cfgAt, Finset.card_image_of_injective _ (hI t ht)]
  -- the commands issued in the prefix
  have F1 : ∀ t, u ≤ t → t ≤ s → ∀ i D, D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i) →
      D ∈ segment ℝ (r.posAt t i) (E i) ∧ (D ≠ r.posAt t i → i ∈ movers ∧
        r.posAt t i ∈ movers.image (r.posAt t) ∧
        D ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t)) (Cr (cfgAt r t)) dir
          (r.posAt t i) ∧
        (if dir then ∀ y ∈ movers.image (r.posAt t),
            dist (r.posAt t i) (center (cfgAt r t)) ≤ dist y (center (cfgAt r t))
          else ∀ y ∈ movers.image (r.posAt t),
            dist y (center (cfgAt r t)) ≤ dist (r.posAt t i) (center (cfgAt r t)))) := by
    intro t h1 h2 i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hp.2 t h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := pc_segment_spec hD
    by_cases hDx : D = r.posAt t i
    · subst hDx
      exact ⟨left_mem_segment ℝ _ _, fun h => (h rfl).elim⟩
    obtain ⟨hxM, hfar⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI t h2 hji ▸ hj
    have hEi : pcEnd (cfgAt r t) dir (r.posAt t i) = E i := by
      rw [hEm i hi]
      obtain ⟨hf, ha⟩ := hfeet i hi
      cases dir
      · exact ha
      · exact hf
    rw [hEi] at hseg
    exact ⟨hseg, fun _ => ⟨hi, hxM, hD, hfar⟩⟩
  -- one event of the prefix
  have hstep : ∀ t, u ≤ t → t ≤ s → ∀ i,
      pcPend r t i ∈ segment ℝ (r.posAt t i) (E i) →
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (E i) ∧
        pcPend r (t + 1) i ∈ segment ℝ (r.posAt (t + 1) i) (E i) := by
    intro t h1 h2 i h
    by_cases hL : r.ev t = .look i ∧ (r.state t).phase i = .idle
    · obtain ⟨hx, -, D, hD, τ, hpend⟩ := pc_look hT r t i hL.2 hL.1
      have hDseg := (F1 t h1 h2 i D hD).1
      rw [hx, hpend]
      exact ⟨left_mem_segment ℝ _ _, (convex_segment _ _).segment_subset
        (left_mem_segment ℝ _ _) hDseg (stopPoint_mem_segment _ _ _ _)⟩
    · obtain ⟨hpe, hpos⟩ := pc_other r t i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  -- the track invariant
  have hinvk : ∀ k, u + k ≤ s + 1 → ∀ i,
      r.posAt (u + k) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        pcPend r (u + k) i ∈ segment ℝ (r.posAt (u + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      rw [Nat.add_zero, (pc_frozen_iff r u).1 hfrozen i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro hk i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨h3, h4⟩ := hstep (u + k) (Nat.le_add_right _ _) (by omega) i h2
      exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩
  have hinv : ∀ t, u ≤ t → t ≤ s + 1 → ∀ i,
      r.posAt t i ∈ segment ℝ (r.posAt u i) (E i) ∧
        pcPend r t i ∈ segment ℝ (r.posAt t i) (E i) := by
    intro t h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact hinvk k h2
  have hus : u ≤ s + 1 := by have := hp.1; omega
  refine ⟨fun i => (hinv (s + 1) hus le_rfl i).1, fun harr => ?_, fun hna => ?_⟩
  · -- all movers arrived: every pending end is the robot's position
    apply (pc_frozen_iff r (s + 1)).2
    intro i
    obtain ⟨h1, h2⟩ := hinv (s + 1) hus le_rfl i
    have hpE : r.posAt (s + 1) i = E i := by
      by_cases hi : i ∈ movers
      · rw [hEm i hi]; exact harr i hi
      · rw [hEn i hi, segment_same] at h1
        rw [hEn i hi]; exact h1
    rw [hpE, segment_same] at h2
    rw [hpE]; exact h2
  by_cases hann : ∃ i, radius (cfgAt r u) / 3 < dist (r.posAt (s + 1) i) (center (cfgAt r u)) ∧
      dist (r.posAt (s + 1) i) (center (cfgAt r u)) < radius (cfgAt r u)
  · exact Or.inr hann
  left
  push Not at hna hann
  obtain ⟨j, hj, hjne⟩ := hna
  -- after the prefix every robot is at its start or at its endpoint
  have htri : ∀ i, r.posAt (s + 1) i = r.posAt u i ∨ r.posAt (s + 1) i = E i := by
    intro i
    obtain ⟨h1, -⟩ := hinv (s + 1) hus le_rfl i
    by_cases hi : i ∈ movers
    · rw [hEm i hi] at h1 ⊢
      obtain ⟨-, -, h | h | h⟩ := ie_track hr (hx3 i) (hxR i) h1
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hann i h.1) (not_le.mpr h.2)
    · left; rw [hEn i hi, segment_same] at h1; exact h1
  have hj0 : r.posAt (s + 1) j = r.posAt u j :=
    (htri j).resolve_right (by rw [hEm j hj]; exact hjne)
  have hjE : pcEnd (cfgAt r u) dir (r.posAt u j) ≠ r.posAt u j :=
    fun h => hjne (hj0.trans h.symm)
  -- `j` stays on the opposite boundary
  have hjb : dist (r.posAt u j) (center (cfgAt r u)) =
      if dir then radius (cfgAt r u) / 3 else radius (cfgAt r u) := by
    have hnot := hann j
    rw [hj0] at hnot
    have h3 := hx3 j
    have hR := hxR j
    cases dir
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : dist (r.posAt u j) (center (cfgAt r u)) = radius (cfgAt r u) / 3
      · exact absurd (pc_end_self (by simpa using h)) hjE
      · exact le_antisymm hR (hnot (lt_of_le_of_ne h3 (Ne.symm h)))
    · simp only [ite_true]
      by_cases h : dist (r.posAt u j) (center (cfgAt r u)) = radius (cfgAt r u)
      · exact absurd (pc_end_self (by simpa using h)) hjE
      · by_contra h'
        have hlt : radius (cfgAt r u) / 3 < dist (r.posAt u j) (center (cfgAt r u)) :=
          lt_of_le_of_ne h3 (Ne.symm h')
        exact h (le_antisymm hR (hnot hlt))
  -- the remaining distance never increases
  have hmono : ∀ k, ∀ t, u ≤ t → t + k = s + 1 → ∀ i,
      r.posAt (s + 1) i ∈ segment ℝ (r.posAt t i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro t _ htk i
      rw [Nat.add_zero] at htk
      subst htk
      exact left_mem_segment ℝ _ _
    | succ k ih =>
      intro t h1 htk i
      have hnext := ih (t + 1) (by omega) (by omega) i
      have hst := (hstep t h1 (by omega) i (hinv t h1 (by omega) i).2).1
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp hst).trans_right (mem_segment_iff_wbtw.mp hnext))
  have hjt : ∀ t, u ≤ t → t ≤ s + 1 → r.posAt t j = r.posAt u j := by
    intro t h1 h2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    have hm := hmono k t h1 hk.symm j
    rw [hj0] at hm
    have hp1 := (hinv t h1 h2 j).1
    exact ((mem_segment_iff_wbtw.mp hp1).swap_left_iff.mp (mem_segment_iff_wbtw.mp hm)).symm
  -- no robot is ever commanded to its endpoint
  have hinv2k : ∀ k, u + k ≤ s + 1 → ∀ i ∈ movers, r.posAt u i ≠ E i →
      pcPend r (u + k) i ≠ E i := by
    intro k
    induction k with
    | zero =>
      intro _ i _ hne
      rw [Nat.add_zero, (pc_frozen_iff r u).1 hfrozen i]
      exact hne
    | succ k ih =>
      intro hk i hi hne
      have h1 : u ≤ u + k := Nat.le_add_right _ _
      have h2 : u + k ≤ s := by omega
      show pcPend r (u + k + 1) i ≠ E i
      by_cases hL : r.ev (u + k) = .look i ∧ (r.state (u + k)).phase i = .idle
      · obtain ⟨-, -, D, hD, τ, hpend0⟩ := pc_look hT r (u + k) i hL.2 hL.1
        have hpend : pcPend r (u + k + 1) i ∈ segment ℝ (r.posAt (u + k) i) D := by
          rw [hpend0]; exact stopPoint_mem_segment _ _ _ _
        have hp_ne : r.posAt (u + k) i ≠ E i := by
          rw [← ie_pend_idle r (u + k) i hL.2]; exact ih (by omega) i hi hne
        obtain ⟨hDseg, hDsel⟩ := F1 (u + k) h1 h2 i D hD
        by_cases hDx : D = r.posAt (u + k) i
        · rw [hDx, segment_same, Set.mem_singleton_iff] at hpend
          rw [hpend]; exact hp_ne
        obtain ⟨-, hxM, hDc, hfar⟩ := hDsel hDx
        have hpi := (hinv (u + k) h1 (by omega) i).1
        rw [hEm i hi] at hpi
        obtain ⟨hp3, hpR, -⟩ := ie_track hr (hx3 i) (hxR i) hpi
        have hjM : r.posAt u j ∈ movers.image (r.posAt (u + k)) := by
          rw [← hjt (u + k) h1 (by omega)]; exact Finset.mem_image_of_mem _ hj
        obtain ⟨hjob, hcen, hrad, -, -⟩ := hp.2 (u + k) h1 h2
        have hbd : if dir then OnSEC3 (cfgAt r (u + k)) (r.posAt (u + k) i)
            else OnSEC (cfgAt r (u + k)) (r.posAt (u + k) i) := by
          unfold OnSEC3 OnSEC
          rw [hcen, hrad]
          have hfj := hjb
          cases dir
          · simp only [Bool.false_eq_true, ite_false] at hfar hfj ⊢
            have := hfar _ hjM
            rw [hcen, hfj] at this
            exact le_antisymm hpR this
          · simp only [ite_true] at hfar hfj ⊢
            have := hfar _ hjM
            rw [hcen, hfj] at this
            exact le_antisymm this hp3
        obtain ⟨hDlo, hDhi⟩ := hC.annulus_stop (hcard (u + k) h2) hjob _ hxM hbd D hDc hDx
        rw [hcen, hrad] at hDlo hDhi
        intro hpe
        rw [hpe] at hpend
        have hDE : D = E i :=
          (mem_segment_iff_wbtw.mp hDseg).swap_right_iff.mp (mem_segment_iff_wbtw.mp hpend)
        have hEd := ie_end_dist (dir := dir) hr (hd i)
        rw [← hEm i hi, ← hDE] at hEd
        cases dir
        · simp only [Bool.false_eq_true, ite_false] at hEd; linarith
        · simp only [ite_true] at hEd; linarith
      · obtain ⟨hpe, -⟩ := pc_other r (u + k) i hL
        rw [hpe]; exact ih (by omega) i hi hne
  have hinv2 : ∀ i ∈ movers, r.posAt u i ≠ E i → pcPend r (s + 1) i ≠ E i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hus
    rw [hk]; exact hinv2k k hk.symm.le
  funext i
  rcases htri i with h | h
  · exact h
  by_contra hne
  have hi : i ∈ movers := by
    by_contra hi
    rw [hEn i hi] at h
    exact hne h
  have h2 := (hinv (s + 1) hus le_rfl i).2
  rw [h, segment_same, Set.mem_singleton_iff] at h2
  exact hinv2 i hi (fun h' => hne (h.trans h'.symm)) h2

/-- One event along an outward cautious prefix preserves the radial tracks and residual
segments. On arrival the swarm freezes. Otherwise, any changed configuration has an
open-annulus robot. -/
theorem invalid_outward_event {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hC : CritOk W Fs Cr n) {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (hI : ∀ v, Function.Injective (r.posAt v))
    {u s : ℕ} {movers : Finset (Fin n)} (hz : FrozenAt r u)
    (hp : CautiousPrefix W Fs r u s true movers)
    (hr : 0 < radius (cfgAt r u))
    (hb : ∀ x ∈ cfgAt r u, radius (cfgAt r u) / 3 ≤ dist x (center (cfgAt r u))) :
    let I := cfgAt r u
    let E (i : Fin n) := if i ∈ movers then foot I (r.posAt u i) else r.posAt u i
    let arrived := ∀ i ∈ movers, r.posAt (s + 1) i = foot I (r.posAt u i)
    (∀ i, r.posAt (s + 1) i ∈ segment ℝ (r.posAt u i) (E i)) ∧
      (arrived → FrozenAt r (s + 1)) ∧
      (¬ arrived → r.posAt (s + 1) = r.posAt u ∨
        ∃ i, radius I / 3 < dist (r.posAt (s + 1) i) (center I) ∧
          dist (r.posAt (s + 1) i) (center I) < radius I) := by
  exact ie_core hC hT r hz hp (fun v _ => hI v) hr hb _ rfl
end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
