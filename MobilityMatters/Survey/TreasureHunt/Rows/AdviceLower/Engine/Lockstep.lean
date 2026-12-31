module

public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Run

@[expose] public section

/-!
# Lockstep: the runs on `T x` and `T y` agree while the hunter stays on common ground (hub #3085 piece)

The lemmas assume `hs : P.Silent` (the program never writes a whiteboard or beeps).  This costs
nothing: the algorithms of `model_advice_cost` are silent by the `Compose` algorithm subtype
(coordinator ruling 8 Dec 2026, #3094 restub).
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- If `c` is a `millerSafe` node of `T x` and `T y`, then `c` is an internal spine node in `T x` iff it is one in `T y` (`mInternal` agrees). The proof splits on whether `c` is the root or a safe non-root node; at a safe non-root node where `x` and `y` differ at `mLvl k c`, `mPrt k c` is neither forward slot, so `mInternal` is false in both trees. Used to match degrees and neighbour lists at safe nodes. -/
theorem safe_internal {D k : ℕ} {x y : Fin D → Fin k} {c : ℕ} (hc : millerSafe x y c) :
    mInternal x c = mInternal y c := by
  rcases hc with rfl | ⟨_, hne⟩
  · simp [mInternal]
  · unfold mInternal
    by_cases h : xAt x (mLvl k c) = xAt y (mLvl k c)
    · rw [h]
    · have := hne h
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨_, h2, _⟩; exact absurd h2 this.1
      · rintro ⟨_, h2, _⟩; exact absurd h2 this.2

/-- At a `millerSafe` node `c`, the degrees `mDeg x c` and `mDeg y c` agree: the root degree depends only on `D` and `k`, and a non-root node has degree `k + 1` iff it is internal, which is the same in both trees by `safe_internal`. Feeds the neighbour agreement `safe_nbrN` and the matching local view of `round_xy`. -/
theorem safe_deg {D k : ℕ} {x y : Fin D → Fin k} {c : ℕ} (hc : millerSafe x y c) :
    mDeg x c = mDeg y c := by
  simp only [mDeg, safe_internal hc]

/-- At a `millerSafe` node `c`, the neighbour through port `p` in `T x` equals the neighbour through `p` in `T y` for every `p` (`mNbrN x c p = mNbrN y c p`). At the root both use the same degree (`safe_deg`); at a non-root node port `0` goes to the parent spine node `mSpine x (mLvl k c)`, equal in both trees because `x` and `y` agree below `mLvl k c`, the forward ports `1 ≤ p ≤ k` depend only on `mInternal` (equal by `safe_internal`), and invalid ports loop at `c`. -/
theorem safe_nbrN {D k : ℕ} {x y : Fin D → Fin k} {c : ℕ} (hc : millerSafe x y c) (p : ℕ) :
    mNbrN x c p = mNbrN y c p := by
  have h0 : mDeg x 0 = mDeg y 0 := safe_deg (Or.inl rfl)
  have hsp : c ≠ 0 → mSpine x (mLvl k c) = mSpine y (mLvl k c) := by
    intro hc0
    rcases hc with h | ⟨hlt, _⟩
    · exact absurd h hc0
    · unfold mSpine
      split_ifs with hl
      · rfl
      · rw [hlt _ (by omega)]
  by_cases hc0 : c = 0
  · subst hc0; simp only [mNbrN, h0, ite_true]
  · simp only [mNbrN, hc0, ite_false, hsp hc0, safe_internal hc]

/-- Port-level form of `safe_nbrN`: for a `millerSafe` node `v` and port `p`, `mNbr x v p = mNbr y v p`, including the fallback to `v` when the neighbour index is out of range. Used by `round_xy` so the engine's `leave` transition agrees in `T x` and `T y`. -/
theorem safe_nbr {D k : ℕ} {x y : Fin D → Fin k} (v : Fin (D * k + 1))
    (hc : millerSafe x y v.val) (p : Fin (k + 1)) : mNbr x v p = mNbr y v p := by
  simp only [mNbr, safe_nbrN hc]

/-- For a silent program `P` (`hs : P.Silent`), the fixed computation at degree bound `D`, state `s` and view `v` is unchanged when the memories of the co-located agents are forgotten: `P.computeFixed D s v = P.computeFixed D s (forgetOthers v)`. Silence means the computation reads only the view with `others` cleared, so `computeFixed_silent` transfers the defining property of `Silent` to `computeFixed`. -/
theorem computeFixed_silent (P : GraphAgentProgram) (hs : P.Silent) (D : ℕ) (s : Fin P.states)
    (v : MobilityMatters.Graphs.AgentsRound.AgentSnap (Fin P.agents) (P.Mem D) (Fin D) ℕ ℕ) :
    P.computeFixed D s v = P.computeFixed D s (forgetOthers v) := by
  simp only [GraphAgentProgram.computeFixed]
  rw [hs D s v]
  rfl


/-- The view of agent `i` in a round of the engine. -/
noncomputable def lk (w : GraphAgentInstance) (P : GraphAgentProgram) (c : GraphAgentConf w P)
    (i : Fin P.agents) : (graphAgentSystem w P).Snap :=
  (graphAgentSystem w P).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i

/-- Unfolds one engine round `graphAgentRound w P c i` from the configuration `c`: the new position is obtained by applying the system `move` to the action extracted from `P.computeFixed w.D (c i).2 (lk w P c i)`, and the remaining components of the new configuration are the other components of that same `computeFixed` output. The view used is `lk w P c i`, the Look of agent `i` in configuration `c`. -/
theorem round_form (w : GraphAgentInstance) (P : GraphAgentProgram) (c : GraphAgentConf w P)
    (i : Fin P.agents) :
    graphAgentRound w P c i =
      (((graphAgentSystem w P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
          (P.computeFixed w.D (c i).2 (lk w P c i)).2.2,
        (P.computeFixed w.D (c i).2 (lk w P c i)).2.1),
        (P.computeFixed w.D (c i).2 (lk w P c i)).1) := by
  unfold graphAgentRound MobilityMatters.Common.step
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_univ i))]
  rfl

/-- If every agent in the configuration `c` has the same configuration as agent `⟨0, P.hagents⟩` (`hc`), then a silent program `P` (`hs`) gives agent `i` the same next configuration as agent `0` in one round. The views of `i` and `0` agree after `forgetOthers`, so silence makes their `computeFixed` outputs equal, and their positions agree, so the `move` results agree. -/
theorem round_sym (w : GraphAgentInstance) (P : GraphAgentProgram) (hs : P.Silent)
    (c : GraphAgentConf w P) (hc : ∀ i, c i = c ⟨0, P.hagents⟩) (i : Fin P.agents) :
    graphAgentRound w P c i = graphAgentRound w P c ⟨0, P.hagents⟩ := by
  have hl : forgetOthers (lk w P c i) = forgetOthers (lk w P c ⟨0, P.hagents⟩) := by
    simp only [lk, graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem,
      forgetOthers]
    rw [hc i]
  have hcomp : P.computeFixed w.D (c i).2 (lk w P c i) =
      P.computeFixed w.D (c ⟨0, P.hagents⟩).2 (lk w P c ⟨0, P.hagents⟩) := by
    refine (computeFixed_silent P hs w.D (c i).2 (lk w P c i)).trans (Eq.trans ?_
      (computeFixed_silent P hs w.D (c ⟨0, P.hagents⟩).2 (lk w P c ⟨0, P.hagents⟩)).symm)
    exact congrArg₂ (P.computeFixed w.D) (congrArg Prod.snd (hc i)) hl
  have hmove : ∀ a, (graphAgentSystem w P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i a =
      (graphAgentSystem w P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) ⟨0, P.hagents⟩ a := by
    intro a
    simp only [graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem]
    rw [hc i]
  rw [round_form, round_form, hcomp]
  exact Prod.ext (Prod.ext (hmove _) rfl) rfl

/-- One round agrees on the two Miller trees `T x` and `T y` for a silent program `P` (`hs`), with `hm : 1 ≤ m`, when every agent in `c` has the configuration of agent `0` (`hc`) and that agent is at a node that is `millerSafe x y` (`hsafe`). For each agent `i`, the `forgetOthers` views agree because the degree at the safe node is the same in both trees, so the `computeFixed` outputs agree by silence; the `move` agrees because `stay` and `terminate` do not depend on the tree and `leave` uses `safe_nbr` at the safe node. Hence `graphAgentRound` on `T x` and on `T y` are the same function of the configuration. -/
theorem round_xy {D k : ℕ} (P : GraphAgentProgram) (hs : P.Silent) (m : ℕ) (hm : 1 ≤ m)
    (x y : Fin D → Fin k)
    (c : GraphAgentConf (millerTree D k m hm x) P) (hc : ∀ i, c i = c ⟨0, P.hagents⟩)
    (hsafe : millerSafe x y (c ⟨0, P.hagents⟩).1.1.val) :
    graphAgentRound (millerTree D k m hm x) P c = graphAgentRound (millerTree D k m hm y) P c := by
  funext i
  have hl : forgetOthers (lk (millerTree D k m hm x) P c i) =
      forgetOthers (lk (millerTree D k m hm y) P c i) := by
    simp only [lk, graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem,
      forgetOthers, millerTree, millerPortGraph]
    rw [hc i, safe_deg hsafe]
  have hcomp : P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm x) P c i) =
      P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm y) P c i) := by
    exact (computeFixed_silent P hs (k + 1) (c i).2 (lk (millerTree D k m hm x) P c i)).trans
      ((congrArg (P.computeFixed (k + 1) (c i).2) hl).trans
      (computeFixed_silent P hs (k + 1) (c i).2 (lk (millerTree D k m hm y) P c i)).symm)
  have hmove : ∀ a, (graphAgentSystem (millerTree D k m hm x) P).move ⟨fun _ => 0, ()⟩
        (fun j => (c j).1) i a =
      (graphAgentSystem (millerTree D k m hm y) P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i a := by
    intro a
    simp only [graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem,
      millerTree, millerPortGraph]
    rw [hc i]
    cases a with
    | stay => rfl
    | leave q => exact if_congr (by rw [safe_deg hsafe]) (safe_nbr _ hsafe q) rfl
    | terminate => rfl
  refine (round_form _ _ _ i).trans (Eq.trans ?_ (round_form (millerTree D k m hm y) P c i).symm)
  show (((graphAgentSystem (millerTree D k m hm x) P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
          (P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm x) P c i)).2.2,
        (P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm x) P c i)).2.1),
        (P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm x) P c i)).1) =
      (((graphAgentSystem (millerTree D k m hm y) P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i
          (P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm y) P c i)).2.2,
        (P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm y) P c i)).2.1),
        (P.computeFixed (k + 1) (c i).2 (lk (millerTree D k m hm y) P c i)).1)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact (hmove _).trans (congrArg (fun o =>
      (graphAgentSystem (millerTree D k m hm y) P).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i o.2.2)
      hcomp)
  · exact congrArg (fun o => o.2.1) hcomp
  · exact congrArg (fun o => o.1) hcomp

/-- Lockstep of the fully synchronous runs on `T x` and `T y`, by induction on `t`. With `h : A.program.agents = m`, silence `hs`, and `hsafe` saying that the hunter position `millerWalk A m hm x h s` is `millerSafe x y` for every `s < t`, both hold at time `t` from the `parts_labelled_firstHit.initialConf` starts: first, in the `T x` run every agent has the configuration of agent `0`; second, the whole configuration at time `t` on `T x` equals the whole configuration at time `t` on `T y`. -/
theorem run_lockstep {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x y : Fin D → Fin k) (h : A.program.agents = m) (hs : A.program.Silent) (t : ℕ)
    (hsafe : ∀ s < t, millerSafe x y (millerWalk A m hm x h s).val) :
    (∀ i, graphAgentRun (millerTree D k m hm x) A.program
        (parts_labelled_firstHit.initialConf (millerTree D k m hm x) A.program h) t i =
      graphAgentRun (millerTree D k m hm x) A.program
        (parts_labelled_firstHit.initialConf (millerTree D k m hm x) A.program h) t
          ⟨0, A.program.hagents⟩) ∧
    graphAgentRun (millerTree D k m hm x) A.program
        (parts_labelled_firstHit.initialConf (millerTree D k m hm x) A.program h) t =
      graphAgentRun (millerTree D k m hm y) A.program
        (parts_labelled_firstHit.initialConf (millerTree D k m hm y) A.program h) t := by
  induction t with
  | zero => exact ⟨fun _ => rfl, funext fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨hsym, heq⟩ := ih (fun s hst => hsafe s (Nat.lt_succ_of_lt hst))
    refine ⟨round_sym _ _ hs _ hsym, ?_⟩
    show graphAgentRound (millerTree D k m hm x) A.program _ =
      graphAgentRound (millerTree D k m hm y) A.program _
    rw [round_xy A.program hs m hm x y _ hsym (hsafe t (Nat.lt_succ_self t))]
    exact congrArg (graphAgentRound (millerTree D k m hm y) A.program) heq

/-- The hunter walk agrees on the two trees at time `t`: under `h : A.program.agents = m`, silence `hs`, and `hsafe` (the `T x` walk is at a `millerSafe x y` node for every `s < t`), `millerWalk A m hm x h t = millerWalk A m hm y h t`. This is the position component of the second part of `run_lockstep`. -/
theorem millerWalk_lockstep_silent {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x y : Fin D → Fin k) (h : A.program.agents = m) (hs : A.program.Silent) (t : ℕ)
    (hsafe : ∀ s < t, millerSafe x y (millerWalk A m hm x h s).val) :
    millerWalk A m hm x h t = millerWalk A m hm y h t := by
  have := (run_lockstep A m hm x y h hs t hsafe).2
  unfold millerWalk
  rw [this]

/-- The same walk agreement as `millerWalk_lockstep_silent`: with `h : A.program.agents = m`, silence `hs`, and `hsafe` (the `T x` walk is at a `millerSafe x y` node for every `s < t`), `millerWalk A m hm x h t = millerWalk A m hm y h t`. It delegates to `millerWalk_lockstep_silent`. -/
theorem millerWalk_lockstep {D k : ℕ} (A : GraphAgentAlgorithm) (m : ℕ) (hm : 1 ≤ m)
    (x y : Fin D → Fin k) (h : A.program.agents = m) (hs : A.program.Silent) (t : ℕ)
    (hsafe : ∀ s < t, millerSafe x y (millerWalk A m hm x h s).val) :
    millerWalk A m hm x h t = millerWalk A m hm y h t := by
  exact millerWalk_lockstep_silent A m hm x y h hs t hsafe

end MobilityMatters.Survey.TreasureHunt.AdviceLower
