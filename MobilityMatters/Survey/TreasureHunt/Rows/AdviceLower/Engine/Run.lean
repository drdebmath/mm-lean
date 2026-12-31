module

public import MobilityMatters.Survey.TreasureHunt.AdviceModel
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Tree
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgentsFacts

@[expose] public section

/-!
# The hunter's walk on `T x` in the fully synchronous run (hub #3085 piece)

`millerWalk` is the hunter's walk in the fully synchronous run of the program on `T x`. For a
silent program every admitted run of the labelled model is that run (`sync_exec_eq_run_silent`),
the run itself is admitted (`syncExecution_admitted`), and the walk starts at the root and moves
through a valid port of `T x` or stays each round (`MillerTreeWalk`).
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- The walk of the hunter (agent `0`) in the fully synchronous run of `A` on `T x`. -/
noncomputable def millerWalk {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) (h : A.program.agents = m) : ℕ → Fin (D * k + 1) :=
  fun t => (graphAgentRun (millerTree D k m hm x) A.program
    (parts_labelled_firstHit.initialConf (millerTree D k m hm x) A.program h) t
      ⟨0, A.program.hagents⟩).1.1

/-- For a silent program `A`, the hunter walk `hunterWalk e` of any admitted run `e` of the labelled model on `T x` equals the fully synchronous walk `millerWalk`. It follows from `sync_exec_eq_run_silent`, and lets later files replace an arbitrary admitted run by `millerWalk`. -/
theorem millerWalk_admitted {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) (h : A.program.agents = m) (hs : A.program.Silent)
    (e : GraphAgentExecution A (millerTree D k m hm x))
    (he : AdmittedRun A (millerTree D k m hm x) h e) :
    hunterWalk e = millerWalk A m hm x h := by
  funext t
  have := sync_exec_eq_run_silent axes_labelled familyGoal h rfl rfl rfl hs e he.1 he.2.1 he.2.2 t
  show (e.conf t _).1.1 = _
  rw [this]
  rfl

/-- An admitted run of `A` on `T x` exists, namely the fully synchronous run (`syncExecution_admitted`). It shows that the statement about admitted runs in `millerWalk_admitted` is not vacuous. -/
theorem millerWalk_exists_admitted {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) (h : A.program.agents = m) :
    ∃ e : GraphAgentExecution A (millerTree D k m hm x),
      AdmittedRun A (millerTree D k m hm x) h e :=
  ⟨_, syncExecution_admitted axes_labelled familyGoal h rfl rfl (by decide)⟩

/-- A round moves an agent through a port of the instance, or keeps it in place. -/
theorem round_pos (w : GraphAgentInstance) (p : GraphAgentProgram) (c : GraphAgentConf w p)
    (i : Fin p.agents) :
    (graphAgentRound w p c i).1.1 = (c i).1.1 ∨
      ∃ q : Fin w.D, (graphAgentRound w p c i).1.1 = w.G.nbr (c i).1.1 q := by
  have hpos : (graphAgentRound w p c i).1.1 = (graphAgentSystem w p).move ⟨fun _ => 0, ()⟩
      (fun j => (c j).1) i ((p.toAlgorithm w).compute (c i).2
        ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.2 :=
    MobilityMatters.Common.step_active_position _ _ _ _ _ (Set.mem_univ i)
  rw [hpos]
  generalize ((p.toAlgorithm w).compute _ _).2.2 = a
  cases a with
  | stay => exact Or.inl rfl
  | leave q =>
    by_cases hq : q.val < w.G.degree (c i).1.1
    · exact Or.inr ⟨q, ite_eq_left hq⟩
    · exact Or.inl (ite_eq_right hq)
  | terminate => exact Or.inl rfl

/-- An invalid port leads back to the node. -/
theorem mNbr_invalid {D k : ℕ} (x : Fin D → Fin k) (v : Fin (D * k + 1)) (p : Fin (k + 1))
    (hp : ¬ p.val < mDeg x v.val) : mNbr x v p = v := by
  have hN : mNbrN x v.val p.val = v.val := by
    by_cases hv0 : v.val = 0
    · rw [hv0] at hp; simp only [mNbrN, hv0, ite_true]; rw [ite_eq_right_iff.mpr (fun h' => absurd h' hp)]
    · have hd := deg_pos x hv0
      rw [deg_ne x hv0] at hp
      have hp0 : p.val ≠ 0 := by intro h0; rw [h0] at hp; split at hp <;> omega
      unfold mNbrN
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' hv0), ite_eq_right_iff.mpr (fun h' => absurd h' hp0), ite_eq_right_iff.mpr]
      rintro ⟨hi, hk⟩
      rw [ite_eq_left hi] at hp; omega
  unfold mNbr
  rw [dite_eq_left (show mNbrN x v.val p.val < D * k + 1 by rw [hN]; exact v.isLt)]
  exact Fin.ext hN

/-- `millerWalk` is a `MillerTreeWalk` on `T x`: it starts at the root and each round either stays or moves through a valid port. It combines `round_pos` with `mNbr_invalid`, since an invalid port returns to the same node. -/
theorem millerWalk_treeWalk {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) (h : A.program.agents = m) :
    MillerTreeWalk x (millerWalk A m hm x h) := by
  refine ⟨rfl, fun t => ?_⟩
  rcases round_pos (millerTree D k m hm x) A.program _ ⟨0, A.program.hagents⟩ with h1 | ⟨q, h1⟩
  · exact Or.inl h1
  · by_cases hq : q.val < mDeg x (millerWalk A m hm x h t).val
    · exact Or.inr ⟨q, hq, h1.symm⟩
    · left
      exact h1.trans (mNbr_invalid x _ q hq)

end MobilityMatters.Survey.TreasureHunt.AdviceLower
