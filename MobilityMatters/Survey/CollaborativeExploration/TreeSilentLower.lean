module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentDelay
public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentCompetitive

@[expose] public section

/-!
# The count-blind lower bound: offline certificate and the restricted `CompetitiveLower`

Items 7 and 8 of the dependency table of `proof/silent-tree-lower-design.md` (§3.6, §4.5,
§4.6).

* `hard_offlineBound`: an explicit offline plan covers the hard tree by the round `4k`
  (agent `i` walks down the main branch to `v_i`, then visits the children of `v_i` one by
  one, returning to `v_i` after each); `hard_opt`: the offline optimum exists, is positive
  and is at most `4k`.
* `time_lower_of_misses`: a coverage miss in the canonical (fully synchronous, fault-free)
  execution of the actual model bounds the actual time measure from below, whenever the
  time is bounded at all.  The numerical bound is never applied to the default `0` of an
  unbounded run.
* `hard_instance`: for every count-blind uniform program and every `s ≥ 8` there is an
  admitted instance with `k = 4s + 1` agents, `opt ≤ 4k`, and time at least `k s` if bounded.
  No solver hypothesis is needed.
* `competitiveLower_countBlind`: the restricted lower bound, with the constant `20`.

The generated rows (`obligation_lb_Fraigniaud2006Collective_tree_silent_0`,
`obligation_optimal_time_tree_silent`) are not booked here.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentLower

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentRanks
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPotential
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentDelay

/-! ## Item 7: the offline certificate -/

/-- The `c`-th child of the main node `v_i` (or `v_i` itself when there is no such child). -/
def childOf (s : ℕ) (σ : Word s) (i : ℕ) (c : ℕ) : Node s :=
  if h : i < m s then
    if hc : c < b s then Sum.inr (Sum.inl (⟨i, h⟩, ⟨c, hc⟩)) else mainNode s σ i
  else if hc : c < k s then Sum.inr (Sum.inr ⟨c, hc⟩) else mainNode s σ i

/-- The offline plan on `Node s`: walk down to `v_i` (rounds `0..m`), then visit the
children of `v_i` at the rounds `m + 1 + 2c`, back at `v_i` in between. -/
def planPos (s : ℕ) (σ : Word s) (t : ℕ) (i : ℕ) : Node s :=
  if t ≤ m s then mainNode s σ (min t i)
  else if (t - m s - 1) % 2 = 0 then childOf s σ i ((t - m s - 1) / 2) else mainNode s σ i

/-- Consecutive main nodes `v_t` and `v_{t+1}` (for `t < m`) are adjacent in the parent graph
of the hard tree: the main branch is a path.  Used in `planPos_step` for the walk down the
main branch. -/
theorem mainNode_adj (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (t : ℕ) (ht : t < m s) :
    (parentGraph s σ hs).Adj (mainNode s σ t) (mainNode s σ (t+1)) := by
  have h1 := mainNode_after s σ ⟨t, ht⟩
  have h0 := mainNode_before s σ ⟨t, ht⟩
  simp only at h0 h1
  rw [h0, h1]
  right
  exact ⟨mainAfter_ne_root s σ _, parent_mainAfter s σ hs _⟩

/-- Every `childOf` node of `v_i` (`i ≤ m`) is either `v_i` itself (the fallback when there is no
such child) or adjacent to `v_i` in the parent graph.  Used in `planPos_step` for the moves
between `v_i` and its children. -/
theorem childOf_adj (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (i c : ℕ) (hi : i ≤ m s) :
    childOf s σ i c = mainNode s σ i ∨
      (parentGraph s σ hs).Adj (mainNode s σ i) (childOf s σ i c) := by
  unfold childOf
  by_cases h : i < m s
  · rw [dite_eq_left h]
    by_cases hc : c < b s
    · rw [dite_eq_left hc]
      right; right
      refine ⟨by simp [root], ?_⟩
      have := mainNode_before s σ ⟨i, h⟩
      simp only at this
      rw [this]
      rfl
    · rw [dite_eq_right hc]; left; rfl
  · rw [dite_eq_right h]
    by_cases hc : c < k s
    · rw [dite_eq_left hc]
      right; right
      refine ⟨by simp [root], ?_⟩
      have hi' : i = m s := by omega
      subst hi'
      rw [← lastMain_eq s σ hs]
      rfl
    · rw [dite_eq_right hc]; left; rfl

/-- The offline plan moves along the tree: for every agent `i ≤ m` and round `t`, the position at
round `t + 1` is the same as at round `t` or adjacent to it in the parent graph.  Built from
`mainNode_adj` and `childOf_adj`; used to define the `step` field of `hardPlan`. -/
theorem planPos_step (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (t i : ℕ) (hi : i ≤ m s) :
    planPos s σ (t+1) i = planPos s σ t i ∨
      (parentGraph s σ hs).Adj (planPos s σ t i) (planPos s σ (t+1) i) := by
  unfold planPos
  by_cases ht : t + 1 ≤ m s
  · rw [ite_eq_left ht, ite_eq_left (by omega : t ≤ m s)]
    by_cases hti : t < i
    · right
      rw [show min (t+1) i = min t i + 1 by omega, show min t i = t by omega]
      exact mainNode_adj s σ hs t (by omega)
    · left
      rw [show min (t+1) i = i by omega, show min t i = i by omega]
  · rw [ite_eq_right ht]
    by_cases ht' : t ≤ m s
    · -- t = m: from `v_i` to the first child
      rw [ite_eq_left ht', show min t i = i by omega,
        ite_eq_left (by omega : (t + 1 - m s - 1) % 2 = 0)]
      rcases childOf_adj s σ hs i ((t + 1 - m s - 1) / 2) hi with h | h
      · left; exact h
      · right; exact h
    · rw [ite_eq_right ht']
      by_cases hp : (t - m s - 1) % 2 = 0
      · rw [ite_eq_left hp, ite_eq_right (by omega : ¬ (t + 1 - m s - 1) % 2 = 0)]
        rcases childOf_adj s σ hs i ((t - m s - 1) / 2) hi with h | h
        · left; exact h.symm
        · right; exact h.symm
      · rw [ite_eq_right hp, ite_eq_left (by omega : (t + 1 - m s - 1) % 2 = 0)]
        rcases childOf_adj s σ hs i ((t + 1 - m s - 1) / 2) hi with h | h
        · left; exact h
        · right; exact h

/-- The explicit offline plan on the hard instance. -/
noncomputable def hardPlan (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    OfflinePlan (hardWorld s σ hs) where
  position t i := nodeEquiv s (planPos s σ t i.val)
  initial i := by
    change nodeEquiv s (planPos s σ 0 i.val) = nodeEquiv s (root s)
    congr 1
  step t i := by
    have hi : i.val ≤ m s := by
      have := i.isLt
      change i.val < k s at this
      simp only [k, m] at this ⊢
      omega
    rcases planPos_step s σ hs t i.val hi with h | h
    · left; rw [h]
    · right
      change (codedSimpleGraph s σ hs).Adj _ _
      simp only [codedSimpleGraph, SimpleGraph.comap_adj, Equiv.symm_apply_apply]
      exact h

/-- **Item 7: the hard tree is covered offline by the round `4k`.** -/
theorem hard_offlineBound (s : ℕ) (hs : 1 ≤ s) (σ : Word s) :
    OfflineBound (hardWorld s σ hs) (4 * k s) := by
  refine ⟨hardPlan s σ hs, fun v => ?_⟩
  have hkm : k s = m s + 1 := by simp [k, m]
  have hbk : b s = k s + 1 := rfl
  obtain ⟨x, rfl⟩ := (nodeEquiv s).surjective v
  rcases x with a | (⟨j, c⟩ | l)
  · cases a
    refine ⟨0, Nat.zero_le _, ⟨0, by simp [hardWorld, k]⟩, ?_⟩
    change nodeEquiv s (planPos s σ 0 0) = nodeEquiv s (Sum.inl ())
    congr 1
  · refine ⟨m s + 1 + 2 * c.val, ?_, ⟨j.val, ?_⟩, ?_⟩
    · have := c.isLt; omega
    · change j.val < k s; have := j.isLt; omega
    · change nodeEquiv s (planPos s σ _ j.val) = _
      congr 1
      unfold planPos
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      unfold childOf
      rw [dite_eq_left j.isLt, dite_eq_left (by omega)]
      congr 3
      apply Fin.ext
      simp only
      omega
  · refine ⟨m s + 1 + 2 * l.val, ?_, ⟨m s, ?_⟩, ?_⟩
    · have := l.isLt; omega
    · change m s < k s; omega
    · change nodeEquiv s (planPos s σ _ (m s)) = _
      congr 1
      unfold planPos
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      unfold childOf
      rw [dite_eq_right (lt_irrefl _), dite_eq_left (by omega)]
      congr 2
      apply Fin.ext
      simp only
      omega

/-- The graph of the hard instance `hardWorld s σ hs` is a tree, transported from
`parentGraph_isTree` along `nodeEquiv`.  Used in `hard_opt` to apply
`TreeSilentCompetitive.offline_opt`. -/
theorem hardWorld_tree (s : ℕ) (σ : Word s) (hs : 1 ≤ s) :
    (hardWorld s σ hs).H.IsTree :=
  ((SimpleGraph.Iso.comap (nodeEquiv s).symm (parentGraph s σ hs)).isTree_iff).2
    (parentGraph_isTree s σ hs)

/-- **Item 7: the offline optimum of the hard instance exists, is positive, and is at most
`4k`.** -/
theorem hard_opt (s : ℕ) (hs : 1 ≤ s) (σ : Word s) :
    ∃ opt, offlineTime (hardWorld s σ hs) = some opt ∧ 0 < opt ∧ opt ≤ 4 * k s := by
  obtain ⟨opt, hopt, hn⟩ := TreeSilentCompetitive.offline_opt (hardWorld s σ hs)
    (hardWorld_tree s σ hs) (nodeEquiv s (root s)) (fun _ => rfl)
  refine ⟨opt, hopt, ?_, offlineTime_min _ _ _ hopt (hard_offlineBound s hs σ)⟩
  by_contra h0
  have h0' : opt = 0 := by omega
  rw [h0'] at hn
  change k s ^ 2 + k s ≤ 1 + k s * 0 at hn
  have : 1 ≤ k s := by simp [k]
  nlinarith

/-! ## Item 8: the time bridge and the restricted lower bound -/

/-- **The time bridge.**  If the canonical execution misses the goal at every round before
`L`, the actual time measure is at least `L` whenever it is bounded. -/
theorem time_lower_of_misses (u : (partsOf ax collaborativeExplorationGoal).UniformAlgo)
    (w : GraphAgentInstance) (L : ℕ)
    (hmiss : ∀ t < L,
      ¬ (partsOf ax collaborativeExplorationGoal).holdsAt
          (canonical u.1 w) t) :
    (composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).timeBounded u w →
      L ≤ (composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).time u w := by
  intro hb
  obtain ⟨h, t, ht⟩ := hb
  change L ≤ leastTime ((partsOf ax collaborativeExplorationGoal).TimeBound ax (u.1.runAlgorithm w.team) w)
  obtain ⟨htim, hconf, hok, hdel⟩ := canonical_admitted u.1 w
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec (B := (partsOf ax collaborativeExplorationGoal).TimeBound ax
    (u.1.runAlgorithm w.team) w) h ⟨t, ht⟩ (canonical u.1 w) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  by_contra hlt
  exact hmiss r (by omega) hgoal

/-- **The hard instance** for a count-blind uniform program (design §4.6): admitted, with
`k = 4s + 1` agents, `opt ≤ 4k`, and time at least `k · s` whenever the time is bounded.
No solver hypothesis is used. -/
theorem hard_instance (u : (partsOf ax collaborativeExplorationGoal).UniformAlgo) (hu : CountBlind u.1)
    (s : ℕ) (hs : 8 ≤ s) :
    ∃ w : GraphAgentInstance, ∃ opt : ℕ,
      (partsOf ax collaborativeExplorationGoal).instanceOk ax w ∧ w.team = 4*s+1 ∧ w.n = w.team^2+w.team ∧
      offlineTime w = some opt ∧ 0 < opt ∧ opt ≤ 4*w.team ∧
      ((composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).timeBounded u w →
        w.team*s ≤ (composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).time u w) := by
  have hs1 : 1 ≤ s := by omega
  obtain ⟨σ, hlate⟩ := many_late s hs (probeRanks u.1 s)
  obtain ⟨opt, hopt, hpos, hle⟩ := hard_opt s hs1 σ
  refine ⟨hardWorld s σ hs1, opt, hardWorld_ok s σ hs1, rfl, rfl, hopt, hpos, hle, ?_⟩
  exact time_lower_of_misses u (hardWorld s σ hs1) (k s * s)
    (misses_before u.1 hu s hs hs1 σ hlate)

/-- **The restricted lower bound** (Fraigniaud et al. 2006, Theorem 5.1, for count-blind
programs): `CompetitiveLower` over the generated model of `tree-silent` restricted to the
count-blind programs, with the constant `20`. -/
theorem competitiveLower_countBlind :
    CompetitiveLower (model_tree_silent.onPrograms countBlindClass)
      ((partsMeasures axes_tree_silent (by decide)).onPrograms countBlindClass) := by
  intro a _hsolves
  refine ⟨20, by norm_num, fun N => ?_⟩
  obtain ⟨u, hu⟩ := a
  let u' : (partsOf ax collaborativeExplorationGoal).UniformAlgo := u
  have hu' : CountBlind u'.1 := hu
  obtain ⟨w, opt, hok, hteam, -, hopt, hpos, hle, htime⟩ :=
    hard_instance u' hu' (max 8 N) (le_max_left _ _)
  refine ⟨w, opt, (composeU_admits ax familyGoal false _ u' w).2 hok, ?_, hopt, hpos, ?_⟩
  · change N ≤ w.team
    have := le_max_right 8 N
    omega
  · by_cases hb : (composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).timeBounded u' w
    · right
      change w.team * opt ≤ 20 * (composeU ax collaborativeExplorationGoal false (partsOf ax collaborativeExplorationGoal)).time u' w
      have ht := htime hb
      have h8 := le_max_left 8 N
      calc w.team * opt ≤ w.team * (4 * w.team) := Nat.mul_le_mul_left _ hle
        _ ≤ w.team * (20 * max 8 N) := Nat.mul_le_mul_left _ (by rw [hteam]; omega)
        _ = 20 * (w.team * max 8 N) := by ring
        _ ≤ 20 * _ := Nat.mul_le_mul_left _ ht
    · left; exact hb

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentLower
