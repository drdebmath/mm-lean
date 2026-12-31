module

public import MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

@[expose] public section

/-!
# Energy delivery on a line: the push schedule is feasible

Hub task 903 (split). [Anaya2014Convergecast] Lemma 1 (PDF p. 5), the push strategy: agents in
the order of the list `σ`, each goes back to `bᵢ = min(fᵢ₋₁, Pos[i])` and carries the message to
`fᵢ = P + 2bᵢ - Pos[i]`; if the target is between the source and the push frontier, the schedule
(cut at the target) is feasible within the budgets.

The schedule is `pushLegs`: the frontier `g` starts at the source coordinate; agent `i` moves the
message from `g` to `g' = min (pushStep P g (pos i)) t` (one leg, emitted when `g < g'`). Its
route is start → `pt g` → `pt g'`, of length at most `|pos i - g| + (g' - g) ≤ P` by the 4th
clause of `LineChart` and the push update. The cut frontier ends at `min (pushReach …) t = t`, so
the last leg drops at `pt t = .node tgt`.

| Source | Lean name | Status |
|---|---|---|
| The push schedule delivers to every target up to its frontier (Lemma 1, p. 5) | `exists_feasible_of_le_pushReach` | PROVED (helpers `pushLegs`, `foldl_cut_eq`, `chain_pushLegs`, `valid_pushLegs`, `routeLen_pushLegs`, `leg_cost_le`) |
-/

namespace MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPushSchedule

open MobilityMatters.Assemble.EnergyDelivery
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

/-- The **push schedule**, cut at the target coordinate `t`: from the frontier `g`, agent `i`
carries the message to `min (pushStep P g (pos i)) t` (a leg only when the frontier advances). -/
noncomputable def pushLegs {n k : ℕ} (P t : ℝ) (pos : Fin k → ℝ) (pt : ℝ → Pt n) :
    ℝ → List (Fin k) → List (Leg n k)
  | _, [] => []
  | g, i :: σ =>
    if g < min (pushStep P g (pos i)) t then
      ⟨i, pt g, pt (min (pushStep P g (pos i)) t)⟩ :: pushLegs P t pos pt (min (pushStep P g (pos i)) t) σ
    else pushLegs P t pos pt (min (pushStep P g (pos i)) t) σ

/-- The push fold never goes below its start. -/
theorem le_foldl_pushStep (P : ℝ) : ∀ (l : List ℝ) (x : ℝ), x ≤ l.foldl (pushStep P) x
  | [], x => le_refl x
  | a :: l, x => (pushStep_ge P x a).trans (le_foldl_pushStep P l _)

/-- The fold cut at `t` is the push frontier cut at `t`. -/
theorem foldl_cut_eq {k : ℕ} (P t : ℝ) (pos : Fin k → ℝ) :
    ∀ (σ : List (Fin k)) (g : ℝ), g ≤ t →
      σ.foldl (fun g i => min (pushStep P g (pos i)) t) g =
        min ((σ.map pos).foldl (pushStep P) g) t
  | [], g, hg => by
    simp only [List.foldl_nil, List.map_nil]
    exact (min_eq_left hg).symm
  | i :: σ, g, hg => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons,
      foldl_cut_eq P t pos σ _ (min_le_right _ _)]
    rcases le_total (pushStep P g (pos i)) t with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have h1 := le_foldl_pushStep P (σ.map pos) t
      have h2 := le_foldl_pushStep P (σ.map pos) (pushStep P g (pos i))
      rw [min_eq_right h1, min_eq_right (h.trans h2)]

/-- The legs chain from `pt g` to the target when the cut frontier reaches `t`. -/
theorem chain_pushLegs (w : EInstance) {pt : ℝ → Pt w.n} (P t : ℝ) (pos : Fin w.k → ℝ)
    (htgt : pt t = .node w.tgt) :
    ∀ (σ : List (Fin w.k)) (g : ℝ), g ≤ t →
      σ.foldl (fun g i => min (pushStep P g (pos i)) t) g = t →
      ChainFrom w (pt g) (pushLegs P t pos pt g σ)
  | [], g, _, hf => by
    simp only [List.foldl_nil] at hf
    simp only [pushLegs, ChainFrom]
    rw [hf]; exact htgt
  | i :: σ, g, hg, hf => by
    have hg' : g ≤ min (pushStep P g (pos i)) t := le_min (pushStep_ge P g (pos i)) hg
    rw [List.foldl_cons] at hf
    have ih := chain_pushLegs w P t pos htgt σ _ (min_le_right _ _) hf
    simp only [pushLegs]
    split_ifs with hlt
    · exact ⟨rfl, ih⟩
    · have he := le_antisymm (not_lt.mp hlt) hg'
      rw [he] at ih ⊢
      exact ih

/-- Every leg of the push schedule picks up and drops at valid points. -/
theorem valid_pushLegs (w : EInstance) {C : Pt w.n → ℝ} {pt : ℝ → Pt w.n} {lo hi : ℝ}
    (hC : LineChart w C pt lo hi) (P t : ℝ) (pos : Fin w.k → ℝ) (hthi : t ≤ hi) :
    ∀ (σ : List (Fin w.k)) (g : ℝ), lo ≤ g → g ≤ t →
      ∀ l ∈ pushLegs P t pos pt g σ, l.pick.Valid w ∧ l.drop.Valid w
  | [], g, _, _ => by
    intro l hl
    simp [pushLegs] at hl
  | i :: σ, g, hlo, hg => by
    have hg' : g ≤ min (pushStep P g (pos i)) t := le_min (pushStep_ge P g (pos i)) hg
    have ih := valid_pushLegs w hC P t pos hthi σ _ (hlo.trans hg') (min_le_right _ _)
    intro l hl
    simp only [pushLegs] at hl
    split_ifs at hl with hlt
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨(hC.2.2.1 g ⟨hlo, hg.trans hthi⟩).1,
          (hC.2.2.1 _ ⟨hlo.trans hg', (min_le_right _ _).trans hthi⟩).1⟩
      · exact ih l hl
    · exact ih l hl

/-- Every leg of the push schedule over `σ` is driven by an agent of `σ`. -/
theorem agent_mem_pushLegs {n k : ℕ} (P t : ℝ) (pos : Fin k → ℝ) (pt : ℝ → Pt n) :
    ∀ (σ : List (Fin k)) (g : ℝ), ∀ l ∈ pushLegs P t pos pt g σ, l.agent ∈ σ
  | [], g => by
    intro l hl
    simp [pushLegs] at hl
  | i :: σ, g => by
    intro l hl
    simp only [pushLegs] at hl
    split_ifs at hl
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (agent_mem_pushLegs P t pos pt σ _ l hl)
    · exact List.mem_cons_of_mem _ (agent_mem_pushLegs P t pos pt σ _ l hl)

/-- One leg of the push update costs at most `P`: back from `p` to the frontier `g`, then
forward to `g' ≤ pushStep P g p`. -/
theorem leg_cost_le (P g p g' : ℝ) (hlt : g < g') (hle : g' ≤ pushStep P g p) :
    |p - g| + |g - g'| ≤ P := by
  unfold pushStep at hle
  have hX : g' ≤ P + 2 * min g p - p := by
    rcases le_max_iff.mp hle with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact h
  rw [abs_of_neg (by linarith : g - g' < 0)]
  rcases le_total g p with h | h
  · rw [min_eq_left h] at hX
    rw [abs_of_nonneg (by linarith : 0 ≤ p - g)]
    linarith
  · rw [min_eq_right h] at hX
    rw [abs_of_nonpos (by linarith : p - g ≤ 0)]
    linarith

/-- An itinerary of one point has zero route length: an agent that never moves spends no budget. -/
theorem routeLen_single (w : EInstance) (x : Pt w.n) : routeLen w [x] = 0 := rfl

/-- An itinerary `[a, b, c]` has route length `pdist w a b + (pdist w b c + 0)`. In the push schedule this is `start j → pick → drop`, so one leg costs the distance from the agent start to the pick point plus the distance from pick to drop; `leg_cost_le` bounds that sum by `P`. -/
theorem routeLen_three (w : EInstance) (a b c : Pt w.n) :
    routeLen w [a, b, c] = pdist w a b + (pdist w b c + 0) := rfl

/-- An agent with no leg in the schedule does not move: its itinerary is the single point `start i`. -/
theorem itinerary_of_filter_nil (w : EInstance) (S : Schedule w.n w.k) (i : Fin w.k)
    (h : S.filter (fun l => l.agent = i) = []) : itinerary w S i = [.node (w.start i)] := by
  unfold itinerary
  rw [h]; rfl

/-- A leg of agent `j` followed by a schedule containing no other leg of `j` gives `j` the itinerary `start j → p → d`; this is the one-leg case used by the push schedule. -/
theorem itinerary_cons_self (w : EInstance) (S : Schedule w.n w.k) (j : Fin w.k) (p d : Pt w.n)
    (h : S.filter (fun l => l.agent = j) = []) :
    itinerary w (⟨j, p, d⟩ :: S) j = [.node (w.start j), p, d] := by
  simp [itinerary, h]

theorem itinerary_cons_ne (w : EInstance) (S : Schedule w.n w.k) (L : Leg w.n w.k) (i : Fin w.k)
    (h : L.agent ≠ i) : itinerary w (L :: S) i = itinerary w S i := by
  simp [itinerary, h]

/-- Every agent's route in the push schedule has length at most `P`. -/
theorem routeLen_pushLegs (w : EInstance) {C : Pt w.n → ℝ} {pt : ℝ → Pt w.n} {lo hi : ℝ}
    (hC : LineChart w C pt lo hi) (P : ℝ) (hP0 : 0 ≤ P) (t : ℝ) (pos : Fin w.k → ℝ)
    (hpos : ∀ j, pos j ∈ Set.Icc lo hi ∧ pt (pos j) = .node (w.start j)) (hthi : t ≤ hi) :
    ∀ (σ : List (Fin w.k)), σ.Nodup → ∀ (g : ℝ), lo ≤ g → g ≤ t → ∀ i,
      routeLen w (itinerary w (pushLegs P t pos pt g σ) i) ≤ P
  | [], _, g, _, _, i => by
    rw [itinerary_of_filter_nil w _ i (by simp [pushLegs]), routeLen_single]
    exact hP0
  | j :: σ, hnd, g, hlo, hg, i => by
    obtain ⟨hjσ, hnd'⟩ := List.nodup_cons.mp hnd
    have hg' : g ≤ min (pushStep P g (pos j)) t := le_min (pushStep_ge P g (pos j)) hg
    have ih := routeLen_pushLegs w hC P hP0 t pos hpos hthi σ hnd' _ (hlo.trans hg')
      (min_le_right _ _)
    have hnil : (pushLegs P t pos pt (min (pushStep P g (pos j)) t) σ).filter
        (fun l => l.agent = j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl hlj
      have hlj' : l.agent = j := of_decide_eq_true hlj
      apply hjσ
      rw [← hlj']
      exact agent_mem_pushLegs P t pos pt σ _ l hl
    by_cases hij : i = j
    · rw [hij]
      simp only [pushLegs]
      split_ifs with hlt
      · rw [itinerary_cons_self w _ j _ _ hnil, routeLen_three, ← (hpos j).2]
        have h1 := hC.2.2.2 (pos j) (hpos j).1 g ⟨hlo, hg.trans hthi⟩
        have h2 := hC.2.2.2 g ⟨hlo, hg.trans hthi⟩ _
          ⟨hlo.trans hg', (min_le_right _ _).trans hthi⟩
        have h3 := leg_cost_le P g (pos j) _ hlt (min_le_left _ _)
        linarith
      · rw [itinerary_of_filter_nil w _ j hnil, routeLen_single]
        exact hP0
    · simp only [pushLegs]
      split_ifs with hlt
      · rw [itinerary_cons_ne w _ _ i (Ne.symm hij)]
        exact ih i
      · exact ih i

/-- **Achievability**: in a line chart, with budgets `P ≥ 0`, if the target lies between the
source and the push frontier of distinct agents `σ`, some schedule is feasible. -/
theorem exists_feasible_of_le_pushReach (w : EInstance) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ i, w.budget i = P)
    {C : Pt w.n → ℝ} {pt : ℝ → Pt w.n} {lo hi : ℝ} (hC : LineChart w C pt lo hi)
    (σ : List (Fin w.k)) (hσ : σ.Nodup) (hst : C (.node w.src) ≤ C (.node w.tgt))
    (ht : C (.node w.tgt) ≤ pushReach P (C (.node w.src)) (σ.map fun i => C (.node (w.start i)))) :
    ∃ S, Feasible w 1 S := by
  have hs := hC.2.1 w.src
  have htg := hC.2.1 w.tgt
  refine ⟨pushLegs P (C (.node w.tgt)) (fun i => C (.node (w.start i))) pt (C (.node w.src)) σ,
    ?_, ?_, ?_⟩
  · have hft := (foldl_cut_eq P (C (.node w.tgt)) (fun i => C (.node (w.start i))) σ _ hst).trans
      (min_eq_right ht)
    have hch := chain_pushLegs w P _ _ htg.2 σ _ hst hft
    rwa [hs.2] at hch
  · exact valid_pushLegs w hC P _ _ htg.1.2 σ _ hs.1.1 hst
  · intro i
    rw [hP i, one_mul]
    exact routeLen_pushLegs w hC P hP0 _ _ (fun j => hC.2.1 (w.start j)) htg.1.2 σ hσ _ hs.1.1
      hst i

end MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPushSchedule
