module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookLate
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a *Look* keeps the pending trajectories disjoint

Source: [Flocchini2017Uniform] (arXiv version), §5.1 (Lemma 5.1.1, Theorem 5.1.2), §5.3
Lemmas 5.3.1-5.3.10 (the "without ever colliding" parts), the trajectory argument of Lemma 5.3.4
p. 59, Lemmas 5.3.5-5.3.6 (Half-disk, Central, Co-radial), Lemma 5.3.2 (matching moves).
Subtask of #962 (collision freedom, `phases_injective` in `AsyncCirclePhaseSafety`).

The **pending trajectory** of a robot (`trajAt`) is the segment from its position to the end of
its current *Move*: its position if it waits, the end of the *Move* computed from its snapshot if
it holds one, its target if it moves.  `AsyncCirclePhaseSafety` proves that *Compute*, progress
and arrival only shrink trajectories, so collision freedom reduces to `look_safe`: the trajectory
that a *Look* creates misses the pending trajectories of the other robots.  Since the adversary
may stop two robots at any common point of their trajectories (progress events go to any point of
the segment), `look_safe` is equivalent to collision freedom over all event runs; it is not a
strengthening.

| Source | Lean name | Status |
| --- | --- | --- |
| model: the destination of a *Look* is in `genDest` of the configuration | `look_dest` | PROVED |
| model: path laws for pending trajectories over event runs | `look_traj_laws` | PROVED |
| Lemma 5.1.1, Thm 5.1.2, Lemmas 5.3.1-5.3.10 (collision parts), Lemma 5.3.4 p. 59 | `look_safe` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The states of the event runs of `localAlgo n tg`. -/
abbrev UState (n : ℕ) (tg : View .none → P) :=
  MobilityMatters.Assemble.PlaneEvents.EState (PlaneAlgo.system axes_async (localAlgo n tg))
    (planeState axes_async.memory)

/-- The end of the pending trajectory of robot `i` in a state: its position if it waits, the end
of the *Move* computed from its snapshot if it holds one, its target if it moves. -/
def pendDestS {n : ℕ} {tg : View .none → P} (s : UState n tg) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf =>
      (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute (s.conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2
  | .moving y => y

/-- The pending trajectory of robot `i` after `t` events. -/
def trajAt {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) (i : Fin n) : Set P :=
  segment ℝ (r.posAt t i) (pendDestS (r.state t) i)

/-- The pending trajectories after `t` events are pairwise disjoint. -/
def TrajDisjoint {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (trajAt r t i) (trajAt r t j)

/-- **The destination of a *Look*** (model fact): a waiting robot that looks keeps its position,
and the end of the *Move* it will make lies on the segment from its position to a destination
that Algorithm UCF gives it in the current configuration (non-rigid moves stop early). -/
theorem look_dest {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    r.posAt (t + 1) i = r.posAt t i ∧
      ∃ D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i),
        pendDestS (r.state (t + 1)) i ∈ segment ℝ (r.posAt t i) D := by
  have hs : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
      (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv t) (r.state t).seen)⟩ := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hp : ∀ v, Function.update (r.state t).phase i v i = v := fun v => Function.update_self _ _ _
  refine ⟨by simp only [PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.pos, hs]; rfl, ?_⟩
  set F := (r.adv t).frames i
  refine ⟨F.toGlobal (target ⟨F.toLocal (r.posAt t i), (cfgAt r t).image F.toLocal⟩), ?_, ?_⟩
  · exact hT F _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · rw [hs]
    simp only [pendDestS, hp]
    have := stopPoint_mem_segment (r.posAt t i) (F.toGlobal (target ⟨F.toLocal (r.posAt t i),
      (cfgAt r t).image F.toLocal⟩)) ((r.adv t).travel i) 1
    have e : ∀ {a b : P} {A : Set P}, a = b → b ∈ A → a ∈ A := fun h hb => h ▸ hb
    refine e ?_ this
    show stopPoint _ (((r.adv t).frames i).toGlobal (target ⟨_, (visiblePositions .unlimited
      ((r.adv t).frames i) (fun j => ((r.state t).seen j).1) i).toFinset⟩)) _ _ = _
    erw [ucf_visible_all]
    rfl

/-- An event other than a successful Look can only shrink the robot's pending path. -/
theorem look_path_shrinks {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (k : Fin n)
    (hk : ¬ (r.ev t = .look k ∧ (r.state t).phase k = .idle)) :
    trajAt r (t + 1) k ⊆ trajAt r t k := by
  let s := r.state t
  let path (z : UState n tg) := segment (E := P) ℝ (z.conf k).1.1 (pendDestS z k)
  change path (s.run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
    (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
    (r.adv t) (r.ev t)) ⊆ path s
  have conf_self (v : _) : Function.update s.conf k v k = v := Function.update_self _ _ _
  have conf_other (i : Fin n) (hki : k ≠ i) (v : _) :
      Function.update s.conf i v k = s.conf k := Function.update_of_ne hki _ _
  cases hev : r.ev t with
  | idle => exact subset_rfl
  | look i =>
    by_cases hki : k = i
    · subst i
      cases hphase : s.phase k with
      | idle => exact (hk ⟨hev, hphase⟩).elim
      | looked a cf => simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]; exact subset_rfl
      | moving y => simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]; exact subset_rfl
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [path, pendDestS, Function.update_of_ne hki]
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf ha
      by_cases hki : k = i
      · subst i
        simp [path, pendDestS, ha, conf_self]
      · simp [path, pendDestS, conf_other i hki, Function.update_of_ne hki]
    · exact subset_rfl
  | progress i q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      split
      · rename_i hq
        by_cases hki : k = i
        · subst i
          change (q : P) ∈ segment (E := P) ℝ (s.conf k).1.1 y at hq
          simpa only [path, pendDestS, hm, conf_self] using
            (convex_segment _ _).segment_subset hq (right_mem_segment (E := P) ℝ (s.conf k).1.1 y)
        · simp [path, pendDestS, conf_other i hki]
      · exact subset_rfl
    · exact subset_rfl
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      by_cases hki : k = i
      · subst i
        have hy := right_mem_segment (E := P) ℝ (s.conf k).1.1 y
        simpa only [path, pendDestS, hm, conf_self, Function.update_self] using
          (convex_segment _ _).segment_subset hy hy
      · simp [path, pendDestS, conf_other i hki, Function.update_of_ne hki]
    · exact subset_rfl

theorem look_segment_eq_point (a b : P) : segment ℝ a b = {a} ↔ b = a := by
  constructor
  · intro h
    have hb := right_mem_segment ℝ a b
    rwa [h, Set.mem_singleton_iff] at hb
  · rintro rfl
    exact segment_same ℝ _

/-- The event engine instantiates the path laws used in the phase arguments. -/
theorem look_traj_laws {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) :
    LookPathLaws r W Fs Cr (trajAt r) := by
  constructor
  · intro u i
    exact left_mem_segment ℝ _ _
  · intro u i hi
    rw [trajAt, look_segment_eq_point]
    simp only [pendDestS, hi]
    rfl
  · intro u
    unfold FrozenAt
    apply forall_congr'
    intro i
    rw [trajAt, look_segment_eq_point]
    unfold pendDestS
    cases (r.state u).phase i
    · exact iff_of_true trivial rfl
    · rfl
    · rfl
  · exact look_path_shrinks r
  · intro u i hi hev
    obtain ⟨hx, d, hd, hp⟩ := look_dest hT r u i hi hev
    refine ⟨hx, d, hd, ?_⟩
    rw [trajAt, hx]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp
  · intro u i d hd
    simp only [trajAt, pendDestS, hd]
  · intro u i a cf ha
    simp only [trajAt, pendDestS, ha]

/-- **A *Look* keeps the trajectories disjoint** (Lemma 5.1.1, Theorem 5.1.2 and the collision
parts of Lemmas 5.3.1-5.3.10, including Lemma 5.3.4 p. 59): if the pending trajectories were
pairwise disjoint after every prefix up to `t`, the trajectory that the *Look* of a waiting robot
creates at time `t` misses the pending trajectories of all other robots. -/
theorem look_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (t : ℕ) (hD : ∀ s ≤ t, TrajDisjoint r s) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    ∀ j, j ≠ i → Disjoint (trajAt r (t + 1) i) (trajAt r t j) := by
  have hp := look_traj_laws hT r
  rcases early_look_or_entry hn r (trajAt r) hp t hD with h | ⟨u, hu, h | h⟩
  · exact h i hi hev
  · rcases inner_disk_look_or_matching hn hR hC hT r (trajAt r) hp t hD u hu h with
      hsafe | ⟨v, _, hv, hm⟩
    · exact hsafe i hi hev
    · exact matching_look_from_frozen hn r (trajAt r) hp t hD v hv hm i hi hev
  · exact matching_look_from_frozen hn r (trajAt r) hp t hD u hu h i hi hev

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
