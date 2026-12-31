module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.DynCap
public import MobilityMatters.Survey.Dispersion.RingTimeLowerLemmas
public import MobilityMatters.Survey.Dispersion.Models.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.Models.DynamicRing
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicGlobal
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DynamicRing

@[expose] public section

/-!
# Time lower bounds in the capability engine (11 Nov 2026)

The dynamic dispersion models are `composeCap graphs (partsOf axes familyGoal) caps counted axes
familyGoal` (`Assemble/GraphAgents/DynCap.lean`; the legacy `assembleCap`): the agents see what
their sources let them see (present-edge
sensing, 1-hop visibility, global communication, the ring).  Whatever an agent sees, it moves at
most one edge per round.  So in the synchronous run in which the adversary keeps every edge
(`syncRunP`, admitted by every reading of the round graphs that admits the full graph of a
connected instance), the `n = m + 3` agents that start on node `0` of the ring of `m + 3`
nodes occupy, after `r` rounds, nodes `j mod n` with `|j| ≤ r` only: dispersed at round `r`
forces `m + 3 ≤ 2 r + 1`.  Any time bound of the program bounds such an `r`, so
`size = team ≤ 2 · time + 2` (one constant, `c = 2`, for every program).

The rows `lb_Kshemkalyani2020Dynamic_dynamic_global_0` (`Ω(k)`) and
`lb_Mondal2025DkDDynamicRing_dynamic_ring_0` (`Ω(n)` when `k = n`) follow, exactly as generated.
Both rows have a solver in the same model: `DynGlobalSolver` (`dynamic-global`) and
`DynRingRows` (`dynamic-ring`, [Agarwalla2018DynamicRings]'s `VP-1-Interval-Chain`).

Task 90: the capability model over the parts (`Compose.Parts`) has no synchronous run, time facts
or move lemma of its own in the shared engine; this file proves them (`syncRunP`,
`syncRunP_admitted`, `syncRunP_pos_succ`, `capTime_le_parts`, `capTime_spec_parts`), as the
legacy `capSyncRun`, `capSyncRun_admitted`, `capSync_pos_succ`, `capTime_le`, `capTime_spec`.
-/

namespace MobilityMatters.Survey.Dispersion.CapTimeLower

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.Models MobilityMatters.Survey.Dispersion.RingTimeLower
open Fin.CommRing
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents.Compose

/-! ## The capability model over the parts: the synchronous run and the time -/

section parts

/-- The configurations of the synchronous run in which the adversary keeps every edge and the
whiteboards empty (the legacy `capSyncConf`, over the parts). -/
noncomputable def syncConfP (X : Parts) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) :
    ℕ → Common.Configuration (capSystem caps w u w.team) (Fin u.states)
  | 0 => X.capInitialConf axes caps u w
  | t + 1 => Common.step (capSystem caps w u w.team) (u.toAlgorithm caps w w.team) Set.univ
      ⟨fun _ => 0, w.H⟩ (syncConfP X axes caps u w t)

/-- **The synchronous run with every edge present** (the legacy `capSyncRun`, over the parts). -/
noncomputable def syncRunP (X : Parts) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : CapRun caps u w where
  conf := syncConfP X axes caps u w
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, w.H⟩

/-- **The synchronous run is admitted** in a synchronous variant, by a reading of the round graphs
that admits the full graph of the instance (the legacy `capSyncRun_admitted`). -/
theorem syncRunP_admitted (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) (hsync : axes.timing = .sync)
    (hfull : graphs w (fun _ => w.H)) :
    (partsOf axes goal).CapAdmitted graphs axes caps u w
      (syncRunP (partsOf axes goal) axes caps u w) := by
  refine ⟨?_, rfl, fun t i => rfl, fun _ _ _ => rfl, fun _ => rfl, hfull⟩
  show (timingOf axes.timing).predicate _
  rw [hsync]
  intro t
  rfl

/-- **A move is a step along a port or a stay** (the legacy `capMove_cases`). -/
theorem capMove_casesP (w : GraphAgentInstance) (G : SimpleGraph (Fin w.n)) (v : Fin w.n)
    (a : AgentAct (Fin w.D)) :
    capMove w G v a = v ∨ ∃ q : Fin w.D, capMove w G v a = w.G.nbr v q := by
  classical
  unfold capMove
  cases a with
  | stay => exact Or.inl rfl
  | terminate => exact Or.inl rfl
  | leave q =>
    simp only
    split_ifs
    · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl rfl

/-- **In a round of the synchronous run an agent stays or crosses one port** (the legacy
`capSync_pos_succ`). -/
theorem syncRunP_pos_succ (X : Parts) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) (t : ℕ) (i : Fin w.team) :
    ((syncRunP X axes caps u w).conf (t + 1) i).1.1 = ((syncRunP X axes caps u w).conf t i).1.1 ∨
      ∃ q : Fin w.D, ((syncRunP X axes caps u w).conf (t + 1) i).1.1 =
        w.G.nbr ((syncRunP X axes caps u w).conf t i).1.1 q := by
  classical
  have h : ((syncRunP X axes caps u w).conf (t + 1) i).1.1 =
      capMove w w.H ((syncRunP X axes caps u w).conf t i).1.1
        ((u.toAlgorithm caps w w.team).compute ((syncRunP X axes caps u w).conf t i).2
          ((capSystem caps w u w.team).look ⟨fun _ => 0, w.H⟩
            (fun j => ((syncRunP X axes caps u w).conf t j).1) i)).2.2 := by
    show (Common.step (capSystem caps w u w.team) (u.toAlgorithm caps w w.team) Set.univ
      ⟨fun _ => 0, w.H⟩ (syncConfP X axes caps u w t) i).1.1 = _
    unfold Common.step
    rw [ite_eq_left (Set.mem_univ i)]
    rfl
  rw [h]
  exact capMove_casesP w w.H _ _

/-- The time of the capability model is at most every uniform bound (the legacy `capTime_le`). -/
theorem capTime_le_parts (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) (t : ℕ)
    (ht : X.CapTimeBound graphs axes caps u w t) : X.capTime graphs axes caps u w ≤ t := by
  classical
  unfold Parts.capTime
  rw [dite_eq_left ⟨t, ht⟩]
  exact Nat.find_min' _ ht

/-- The time of the capability model is a uniform bound when there is one (the legacy
`capTime_spec`). -/
theorem capTime_spec_parts (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance)
    (hex : ∃ t, X.CapTimeBound graphs axes caps u w t) :
    X.CapTimeBound graphs axes caps u w (X.capTime graphs axes caps u w) := by
  classical
  unfold Parts.capTime
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

end parts

/-! ## The bound on one ring -/

/-- The node of agent `i` after `t` rounds of the synchronous run on the ring instance. -/
noncomputable def ringPos (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (m k : ℕ) (hk : 1 ≤ k) (t : ℕ) (i : Fin k) : Fin (m + 3) :=
  ((syncRunP (partsOf axes familyGoal) axes caps u (ringInst m k hk)).conf t i).1.1

/-- **Locality**: in the synchronous run on the ring instance, after `t` rounds every agent is at
`j mod n` with `|j| ≤ t`, whatever it sees. -/
theorem capSync_pos_near (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (m k : ℕ) (hk : 1 ≤ k) (t : ℕ) (i : Fin k) :
    ∃ j : ℤ, |j| ≤ t ∧ ringPos axes caps u m k hk t i = ((j : ℤ) : Fin (m + 3)) := by
  induction t with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    change (0 : Fin (m + 3)) = ((0 : ℤ) : Fin (m + 3))
    simp
  | succ t ih =>
    obtain ⟨j, hj, hpos⟩ := ih
    have hstep : ringPos axes caps u m k hk (t + 1) i = ringPos axes caps u m k hk t i ∨
        ∃ q : Fin 2, ringPos axes caps u m k hk (t + 1) i =
          (if q.val = 0 then ringPos axes caps u m k hk t i + 1
            else ringPos axes caps u m k hk t i - 1) :=
      syncRunP_pos_succ _ axes caps u (ringInst m k hk) t i
    rcases hstep with hs | ⟨q, hq⟩
    · exact ⟨j, by push_cast; linarith, hs.trans hpos⟩
    · rw [hq, hpos]
      split
      · refine ⟨j + 1, ?_, by push_cast; ring⟩
        have := abs_add_le j 1; push_cast; simp at this ⊢; linarith
      · refine ⟨j - 1, ?_, by push_cast; ring⟩
        have := abs_sub_le j 0 1; push_cast; simp at this ⊢; linarith

/-- Dispersed agents of the synchronous run on the ring after `r` rounds: `k ≤ 2r + 1`. -/
theorem capSync_card_le (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (m k : ℕ) (hk : 1 ≤ k) (r : ℕ)
    (hinj : Function.Injective (ringPos axes caps u m k hk r)) :
    k ≤ 2 * r + 1 := by
  classical
  let pos : Fin k → Fin (m + 3) := ringPos axes caps u m k hk r
  let S : Finset (Fin (m + 3)) :=
    (Finset.Icc (-(r : ℤ)) r).image (fun j : ℤ => ((j : ℤ) : Fin (m + 3)))
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)), pos i ∈ S := by
    intro i _
    obtain ⟨j, hj, hpos⟩ := capSync_pos_near axes caps u m k hk r i
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpos.symm⟩
    · have := neg_abs_le j; linarith
    · have := le_abs_self j; linarith
  have hinj' : Set.InjOn pos (Finset.univ : Finset (Fin k)) := fun a _ b _ hab => hinj hab
  have h1 := Finset.card_le_card_of_injOn pos hmaps hinj'
  have h2 : S.card ≤ (Finset.Icc (-(r : ℤ)) r).card := Finset.card_image_le
  rw [Int.card_Icc] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  omega

/-- **The bound on one ring**: a program with a time bound on the ring of `m + 3` nodes with
`k` agents on node `0` takes at least `(k - 1) / 2` rounds, whatever its capabilities. -/
theorem team_le_capTime (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (m k : ℕ) (hk : 1 ≤ k) (hsync : axes.timing = .sync) (graphs : GraphReading)
    (hfull : ∀ w : GraphAgentInstance, w.H.Connected → graphs w (fun _ => w.H))
    (hb : ∃ t, (partsOf axes familyGoal).CapTimeBound graphs axes caps u (ringInst m k hk) t) :
    k ≤ 2 * (partsOf axes familyGoal).capTime graphs axes caps u (ringInst m k hk) + 1 := by
  have hconn : (ringInst m k hk).H.Connected := SimpleGraph.cycleGraph_connected (n := m + 2)
  have hadm := syncRunP_admitted axes familyGoal graphs caps u (ringInst m k hk) hsync
    (hfull _ hconn)
  obtain ⟨r, hr, hdisp⟩ :=
    capTime_spec_parts _ graphs axes caps u (ringInst m k hk) hb _ hadm
  have hdelay :
      execDelay (syncRunP (partsOf axes familyGoal) axes caps u (ringInst m k hk)) = 0 := by
    apply execDelay_of_FSync
    intro t
    rfl
  rw [hdelay, zero_add] at hr
  have := capSync_card_le axes caps u m k hk r hdisp.1
  omega

/-- **`Ω(n)` with `k = n`, one constant (`c = 2`) for every program**, in every synchronous
capability model whose instances include the full rings with every agent on one node, for every
reading of the round graphs that admits the full graph of a connected instance (task 90: the
legacy statement over `assembleCap` is this one at the legacy reading, `RestateCheck`). -/
theorem needsOmegaTimeT_cap (caps : DynCaps) (counted : Bool) (axes : GraphAgentAxes)
    (hsync : axes.timing = .sync) (graphs : GraphReading)
    (hfull : ∀ w : GraphAgentInstance, w.H.Connected → graphs w (fun _ => w.H))
    (hok : ∀ N, (partsOf axes familyGoal).instanceOk axes (ringInst N (N + 3) (by omega)) ∧
      (caps.chiral = true → PortsChiral (ringInst N (N + 3) (by omega))))
    (f : GraphAgentInstance → ℕ) (hf : ∀ N, f (ringInst N (N + 3) (by omega)) = N + 3)
    (P : GraphAgentInstance → Prop) (hP : ∀ N, P (ringInst N (N + 3) (by omega))) :
    NeedsOmegaTimeT (composeCap graphs (partsOf axes familyGoal) caps counted axes familyGoal)
      f P := by
  intro u _
  refine ⟨2, by norm_num, fun N => ⟨ringInst N (N + 3) (by omega), hok N, hP N, ?_, ?_⟩⟩
  · rw [hf]; omega
  · by_cases hb : ∃ t, (partsOf axes familyGoal).CapTimeBound graphs axes caps u
        (ringInst N (N + 3) (by omega)) t
    · right
      have := team_le_capTime axes caps u N (N + 3) (by omega) hsync graphs hfull hb
      change f (ringInst N (N + 3) (by omega)) ≤
        2 * (partsOf axes familyGoal).capTime graphs axes caps u (ringInst N (N + 3) (by omega)) +
          2
      rw [hf]; omega
    · exact Or.inl hb

/-- The ring instances are chiral: leaving by the port `q` an agent enters by the port `1 - q`. -/
theorem ringInst_chiral (m k : ℕ) (hk : 1 ≤ k) : PortsChiral (ringInst m k hk) := by
  intro v q _
  have hq2 : q.val < 2 := q.isLt
  change (if q.val = 0 then (1 : Fin 2) else 0).val + q.val = 1
  split_ifs with h
  · rw [h]; rfl
  · have h1 : q.val = 1 := by omega
    rw [h1]; rfl

/-! ## The rows -/

/-- The `1-interval` reading of the round graphs admits the full graph of a connected instance. -/
theorem oneInterval_full (w : GraphAgentInstance) (hH : w.H.Connected) :
    Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval.reading w (fun _ => w.H) :=
  ⟨fun _ => le_rfl, fun _ => hH⟩

/-- **Row `lb_Kshemkalyani2020Dynamic_dynamic_global_0`** (`Ω(k)` rounds), exactly as generated
over the capability model of `dynamic-global` (global communication, 1-hop visibility, present-edge
sensing).  Not vacuous: the shifting program solves the model
(`DynGlobalRows.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_nonvacuous`). -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0 :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0
      model_dynamic_global model_dynamic_global_assumptions :=
  needsOmegaTimeT_cap _ _ axes_dynamic_global rfl _ oneInterval_full
    (fun N => ⟨ringInst_ok axes_dynamic_global N (N + 3) (by omega) le_rfl rfl rfl rfl
      (Or.inl rfl) (Or.inl rfl) rfl, fun h => by cases h⟩)
    _ (fun _ => rfl) _ (fun _ => trivial)

/-- The rooted starts, every agent on one node: the instance class of the row
`lb_Mondal2025DkDDynamicRing_dynamic_ring_0` ([Mondal2025DkDDynamicRing] Theorem 2, p. 7, "from a
rooted configuration"; hub task 207, ruling of 19 Nov 2026). -/
def DynRingRooted (w : GraphAgentInstance) : Prop := MobilityMatters.Graphs.Rooted w.start

/-- **Row `lb_Mondal2025DkDDynamicRing_dynamic_ring_0`** (`Ω(n)` rounds when `k = n`, over the
algorithms that disperse from the rooted starts), exactly as generated over the capability model of
`dynamic-ring` (full visibility of the ring, present-edge sensing, chirality).  Not vacuous: `VP-1-Interval-Chain` solves the model
(`DynRingRows.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_nonvacuous`). -/
theorem obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0 :
    Claims.dispersion.obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0 model_dynamic_ring
      model_dynamic_ring_assumptions DynRingRooted :=
  needsOmegaTimeT_cap _ _ axes_dynamic_ring rfl _ oneInterval_full
    (fun N => ⟨ringInst_ok axes_dynamic_ring N (N + 3) (by omega) le_rfl rfl rfl rfl
      (Or.inl rfl) (Or.inr rfl) rfl, fun _ => ringInst_chiral N (N + 3) (by omega)⟩)
    _ (fun _ => rfl) _ (fun _ => ⟨rfl, fun _ _ => rfl⟩)

#print axioms obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0
#print axioms obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0

end MobilityMatters.Survey.Dispersion.CapTimeLower
