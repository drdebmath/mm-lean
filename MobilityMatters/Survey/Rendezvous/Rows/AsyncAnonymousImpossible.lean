module

public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Survey.Rendezvous.Goal
public import MobilityMatters.Survey.Rendezvous.Shared.UnivFair

@[expose] public section

/-!
# Asynchronous anonymous rendezvous: infeasible starts are unsolvable ([Guilbault2011Asynchronous], Thm 1 necessity)

Hub task #2389 (piece of #910, row `obligation_Guilbault2011Asynchronous_async_anonymous_0_at_model`).
In `model_async_anonymous` (D1 goal `GoalAsync`: node meeting or swap in one round; fair atomic
moves, wake-up delays, anonymous silent agents, anonymous nodes), any two-agent instance whose
starts have equal views and are not joined by a palindrome (`¬ StartsFeasible w`) is unsolvable.

Proof outline:
1. **Port-graph lemmas.** `SameView` preserves degrees, valid `rev` ports, and `SameView` along
   valid ports (`sameView_degree`, `sameView_step`). Valid port paths compose (`portPath_append`)
   and reverse (`portPath_reverse`, using `portGraph_rev_rev` from `PortGraph.nbr_inj`). If two
   same-view nodes `x, y` are reached from `u, v` by the same port sequence `ps` with the same
   trace `tr`, then either `x = y` (`palindrome_of_eq`) or a swap through a valid port `q`
   (`palindrome_of_swap`, where `G.rev x q = q` by `PortGraph.nbr_inj`) yields `PalindromePath G u v`.
2. **Synchronous execution.** Under the fully synchronous schedule (`syncExec`, every agent active
   in every round, empty whiteboards), by induction on the round `t` (`inv_all`), both agents keep
   equal states and lights and sit at same-view nodes reached by a common port sequence with the
   same trace from `u` and `v`. Snapshot agreement after `forgetOthers` (`look_eq`) uses
   `SameView` (together with valid-port masking of `arrival` in `Graphs/AgentsRound.lean`),
   `w.labelsVisible = false`, and the 2-agent cardinality equality.
3. **Contradiction.** `syncExec` is fair, starts at `initialConf`, and satisfies `execOk`. Any
   meeting or swap in `GoalAsync` yields `PalindromePath w.G u v`, contradicting `¬ StartsFeasible w`.

| Source | Lean name | Status |
|---|---|---|
| [Guilbault2011Asynchronous] §3 pp.427–431, Thm 1 (necessity): infeasible two-agent starts are unsolvable | `infeasible_unsolvable` | PROVED |
| Equal views preserve degree, valid `rev`, and `SameView` along valid ports | `sameView_degree`, `sameView_step` | PROVED |
| Port paths compose and reverse; meeting or swap gives a palindrome | `portPath_append`, `portPath_reverse`, `palindrome_of_eq`, `palindrome_of_swap` | PROVED |
| Synchronous run invariant under `Silent` and `labelsVisible = false` | `look_eq`, `inv_step`, `inv_all` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncAnonymousImpossible

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-! ## Pure port-graph lemmas -/

open MobilityMatters.Graphs.AgentsRound in
/-- Equal views imply equal degrees. -/
private theorem sameView_degree {W : Type*} {D : ℕ} {G : PortGraph W D} {x y : W}
    (h : SameView G x y) : G.degree x = G.degree y := by
  have h0 := h []
  simp [viewTrace] at h0
  exact h0

open MobilityMatters.Graphs.AgentsRound in
/-- Stepping along a valid port `p` from two same-view nodes gives the same entry port and
same-view neighbours. -/
private theorem sameView_step {W : Type*} {D : ℕ} {G : PortGraph W D} {x y : W}
    (h : SameView G x y) {p : Fin D} (hp : p.val < G.degree x) :
    p.val < G.degree y ∧ G.rev x p = G.rev y p ∧ SameView G (G.nbr x p) (G.nbr y p) := by
  have hdeg : G.degree x = G.degree y := sameView_degree h
  have hpy : p.val < G.degree y := hdeg ▸ hp
  have hstep : ∀ ps, (G.rev x p).val = (G.rev y p).val ∧
      viewTrace G (G.nbr x p) ps = viewTrace G (G.nbr y p) ps := by
    intro ps
    have h1 := h (p :: ps)
    simp only [viewTrace, hp, hpy, ↓reduceIte, List.cons.injEq] at h1
    exact h1.2
  refine ⟨hpy, Fin.ext (hstep []).1, fun ps => (hstep ps).2⟩

open MobilityMatters.Graphs.AgentsRound in
/-- Involution property of `PortGraph.rev` on valid ports. -/
private theorem portGraph_rev_rev {W : Type*} {D : ℕ} (G : PortGraph W D) (x : W) (p : Fin D)
    (hp : p.val < G.degree x) : G.rev (G.nbr x p) (G.rev x p) = p := by
  have hrv : (G.rev x p).val < G.degree (G.nbr x p) := G.rev_valid x p hp
  have hspec1 : G.nbr (G.nbr x p) (G.rev x p) = x := G.rev_spec x p hp
  have hrv2 : (G.rev (G.nbr x p) (G.rev x p)).val < G.degree x := by
    have := G.rev_valid (G.nbr x p) (G.rev x p) hrv
    rwa [hspec1] at this
  have hspec2 : G.nbr x (G.rev (G.nbr x p) (G.rev x p)) = G.nbr x p := by
    have := G.rev_spec (G.nbr x p) (G.rev x p) hrv
    rwa [hspec1] at this
  by_contra hne
  exact G.nbr_inj x _ p hrv2 hp hne hspec2

open MobilityMatters.Graphs.AgentsRound in
/-- Concatenating two valid port paths concatenates their port traces. -/
private theorem portPath_append {W : Type*} {D : ℕ} (G : PortGraph W D) :
    ∀ (ps qs : List (Fin D)) (x y z : W) (tr1 tr2 : List ℕ),
      portPath G x ps = some (y, tr1) →
      portPath G y qs = some (z, tr2) →
      portPath G x (ps ++ qs) = some (z, tr1 ++ tr2)
  | [], qs, x, y, z, tr1, tr2, h1, h2 => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | p :: ps, qs, x, y, z, tr1, tr2, h1, h2 => by
    simp only [portPath] at h1
    split_ifs at h1 with hp
    cases hps : portPath G (G.nbr x p) ps with
    | none => simp [hps] at h1
    | some r =>
      simp only [hps, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      have ih := portPath_append G ps qs (G.nbr x p) r.1 z r.2 tr2 hps h2
      simp [portPath, hp, ih]

open MobilityMatters.Graphs.AgentsRound in
/-- Reversing a valid port path gives a valid port path with the reversed port trace. -/
private theorem portPath_reverse {W : Type*} {D : ℕ} (G : PortGraph W D) :
    ∀ (ps : List (Fin D)) (x y : W) (tr : List ℕ),
      portPath G x ps = some (y, tr) →
      ∃ qs : List (Fin D), portPath G y qs = some (x, tr.reverse)
  | [], x, y, tr, h => by
    simp only [portPath, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl⟩
  | p :: ps, x, y, tr, h => by
    simp only [portPath] at h
    split_ifs at h with hp
    cases hps : portPath G (G.nbr x p) ps with
    | none => simp [hps] at h
    | some r =>
      simp only [hps, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨qs, hqs⟩ := portPath_reverse G ps (G.nbr x p) r.1 r.2 hps
      have hrv : (G.rev x p).val < G.degree (G.nbr x p) := G.rev_valid x p hp
      have hback : portPath G (G.nbr x p) [G.rev x p] = some (x, [(G.rev x p).val, p.val]) := by
        simp [portPath, hrv, G.rev_spec x p hp, portGraph_rev_rev G x p hp]
      refine ⟨qs ++ [G.rev x p], ?_⟩
      have happ := portPath_append G qs [G.rev x p] r.1 (G.nbr x p) x r.2.reverse
        [(G.rev x p).val, p.val] hqs hback
      simpa [List.reverse_cons, List.append_assoc] using happ

open MobilityMatters.Graphs.AgentsRound in
/-- If the same port sequence with the same trace leads from `u` and `v` to the same node, then
`u` and `v` are joined by a palindrome. -/
private theorem palindrome_of_eq {W : Type*} {D : ℕ} {G : PortGraph W D} {u v x : W}
    {ps : List (Fin D)} {tr : List ℕ}
    (hu : portPath G u ps = some (x, tr)) (hv : portPath G v ps = some (x, tr)) :
    PalindromePath G u v := by
  obtain ⟨qs, hqs⟩ := portPath_reverse G ps v x tr hv
  refine ⟨ps ++ qs, tr ++ tr.reverse, portPath_append G ps qs u x v tr tr.reverse hu hqs, ?_⟩
  simp

open MobilityMatters.Graphs.AgentsRound in
/-- If the same port sequence with the same trace leads from `u` and `v` to same-view nodes `x`
and `y`, and a valid port `q` swaps `x` and `y`, then `u` and `v` are joined by a palindrome. -/
private theorem palindrome_of_swap {W : Type*} {D : ℕ} {G : PortGraph W D} {u v x y : W}
    {ps : List (Fin D)} {tr : List ℕ} {q : Fin D}
    (hu : portPath G u ps = some (x, tr)) (hv : portPath G v ps = some (y, tr))
    (hSV : SameView G x y) (hq : q.val < G.degree x)
    (hxy : G.nbr x q = y) (hyx : G.nbr y q = x) :
    PalindromePath G u v := by
  have hqy : q.val < G.degree y := (sameView_step hSV hq).1
  have hrev_eq : G.rev x q = q := by
    have hrv : (G.rev x q).val < G.degree y := hxy ▸ G.rev_valid x q hq
    have hspec : G.nbr y (G.rev x q) = x := hxy ▸ G.rev_spec x q hq
    by_contra hne
    exact G.nbr_inj y (G.rev x q) q hrv hqy hne (hspec.trans hyx.symm)
  have hmid : portPath G x [q] = some (y, [q.val, q.val]) := by
    simp [portPath, hq, hxy, hrev_eq]
  obtain ⟨qs, hqs⟩ := portPath_reverse G ps v y tr hv
  have h1 := portPath_append G ps [q] u x y tr [q.val, q.val] hu hmid
  have h2 := portPath_append G (ps ++ [q]) qs u y v (tr ++ [q.val, q.val]) tr.reverse h1 hqs
  refine ⟨(ps ++ [q]) ++ qs, (tr ++ [q.val, q.val]) ++ tr.reverse, h2, ?_⟩
  simp [List.append_assoc]

/-! ## Synchronous execution and symmetry invariant -/

/-- The round environment with empty whiteboards. -/
def env0 (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (graphAgentSystem w p).Adv :=
  ⟨fun _ => 0, ()⟩

/-- Configurations of the fully synchronous run (every agent active in every round, empty
whiteboards). -/
noncomputable def syncConf (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : p.agents = w.team) :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType
  | 0 => parts_async_anonymous.initialConf w p h
  | t + 1 => MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) (syncConf w p h t)

/-- The fully synchronous execution on `w`. -/
noncomputable def syncExec (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : p.agents = w.team) :
    MobilityMatters.Common.Execution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := syncConf w p h
  sched := fun _ => Set.univ
  adv := fun _ => env0 w p
  step_eq := fun _ => rfl

/-- The two-agent invariant: equal states, equal lights, same-view positions, and a common port
sequence with the same trace reaching both positions from the starts `u` and `v`. -/
def Inv (w : GraphAgentInstance) (p : GraphAgentProgram) (h2 : p.agents = 2)
    (u v : Fin w.n)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType) : Prop :=
  (c ⟨0, by omega⟩).2 = (c ⟨1, by omega⟩).2 ∧
    (c ⟨0, by omega⟩).1.2 = (c ⟨1, by omega⟩).1.2 ∧
    SameView w.G (c ⟨0, by omega⟩).1.1 (c ⟨1, by omega⟩).1.1 ∧
    ∃ ps tr, portPath w.G u ps = some ((c ⟨0, by omega⟩).1.1, tr) ∧
      portPath w.G v ps = some ((c ⟨1, by omega⟩).1.1, tr)

/-- On a 2-element `Fin`, the count of agents at `0`'s node equals the count at `1`'s node. -/
private theorem filter_card_eq_two {α : Type*} [DecidableEq α] {m : ℕ} (hm : m = 2)
    (f : Fin m → α) :
    (Finset.univ.filter fun a : Fin m => f a = f ⟨0, by omega⟩).card =
      (Finset.univ.filter fun a : Fin m => f a = f ⟨1, by omega⟩).card := by
  subst hm
  by_cases h : f 0 = f 1
  · change (Finset.univ.filter fun a : Fin 2 => f a = f 0).card =
      (Finset.univ.filter fun a : Fin 2 => f a = f 1).card
    rw [h]
  · have h0 : (Finset.univ.filter fun a : Fin 2 => f a = f 0) = {0} := by
      ext a
      fin_cases a
      · simp
      · simp [Ne.symm h]
    have h1 : (Finset.univ.filter fun a : Fin 2 => f a = f 1) = {1} := by
      ext a
      fin_cases a
      · simp [h]
      · simp
    change (Finset.univ.filter fun a : Fin 2 => f a = f 0).card =
      (Finset.univ.filter fun a : Fin 2 => f a = f 1).card
    rw [h0, h1]
    simp

/-- Under `Inv` and `w.labelsVisible = false`, the two agents see identical snapshots after
`forgetOthers` in the empty-whiteboard environment. -/
private theorem look_eq (w : GraphAgentInstance) (p : GraphAgentProgram) (h2 : p.agents = 2)
    (hvis : w.labelsVisible = false) (u v : Fin w.n)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType)
    (hc : Inv w p h2 u v c) :
    forgetOthers ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩) =
      forgetOthers ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩) := by
  rcases hc with ⟨_, hlight, hSV, _⟩
  have hentry : (c ⟨0, by omega⟩).1.2.mem.entry = (c ⟨1, by omega⟩).1.2.mem.entry :=
    congrArg (fun l => l.mem.entry) hlight
  have hdeg : w.G.degree (c ⟨0, by omega⟩).1.1 = w.G.degree (c ⟨1, by omega⟩).1.1 :=
    sameView_degree hSV
  have hnode : (if w.labelsVisible then some (w.nodeLabel (c ⟨0, by omega⟩).1.1) else none) =
      (if w.labelsVisible then some (w.nodeLabel (c ⟨1, by omega⟩).1.1) else none) := by
    simp [hvis]
  dsimp only [forgetOthers, graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem,
    env0]
  congr 1
  · funext q
    by_cases hq : q.val < w.G.degree (c ⟨0, by omega⟩).1.1
    · have hst := sameView_step hSV hq
      rw [ite_eq_left hq, ite_eq_left hst.1, hst.2.1]
    · have hq' : ¬ q.val < w.G.degree (c ⟨1, by omega⟩).1.1 := hdeg ▸ hq
      rw [ite_eq_right hq, ite_eq_right hq']
  · exact @filter_card_eq_two (Fin w.n) _ p.agents h2 (fun a => (c a).1.1)

/-- Under `Inv`, `Silent`, and `w.labelsVisible = false`, the two agents compute the exact same
`(nextState, nextLight, action)` triple. -/
private theorem compute_eq (w : GraphAgentInstance) (p : GraphAgentProgram) (hp : p.Silent)
    (h2 : p.agents = 2) (hvis : w.labelsVisible = false) (u v : Fin w.n)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType)
    (hc : Inv w p h2 u v c) :
    (p.toAlgorithm w).compute (c ⟨0, by omega⟩).2
        ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩) =
      (p.toAlgorithm w).compute (c ⟨1, by omega⟩).2
        ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩) := by
  have hlook := look_eq w p h2 hvis u v c hc
  have hst : (c ⟨0, by omega⟩).2 = (c ⟨1, by omega⟩).2 := hc.1
  have hlight : (c ⟨0, by omega⟩).1.2 = (c ⟨1, by omega⟩).1.2 := hc.2.1
  have hcomp : p.compute w.D (c ⟨0, by omega⟩).2
        ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩) =
      p.compute w.D (c ⟨1, by omega⟩).2
        ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩) := by
    calc p.compute w.D (c ⟨0, by omega⟩).2
          ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩)
        = p.compute w.D (c ⟨0, by omega⟩).2
            (forgetOthers ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩)) :=
          hp w.D _ _
      _ = p.compute w.D (c ⟨1, by omega⟩).2
            (forgetOthers ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩)) := by
          rw [hst, hlook]
      _ = p.compute w.D (c ⟨1, by omega⟩).2
            ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩) :=
          (hp w.D _ _).symm
  change p.computeFixed w.D (c ⟨0, by omega⟩).2 _ = p.computeFixed w.D (c ⟨1, by omega⟩).2 _
  simp only [GraphAgentProgram.computeFixed, hcomp]
  have hlab : ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩).own.label =
      ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩).own.label :=
    congrArg (fun l => l.label) hlight
  rw [hlab]

/-- The invariant holds at round `0`. -/
private theorem inv_init (w : GraphAgentInstance) (p : GraphAgentProgram)
    (h : p.agents = w.team) (h2 : w.team = 2)
    (hSV : SameView w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩)) :
    Inv w p (h.trans h2) (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩)
      (parts_async_anonymous.initialConf w p h) :=
  ⟨rfl, rfl, hSV, [], [], rfl, rfl⟩

/-- Moving via a valid port in `graphAgentSystem` reaches `w.G.nbr`. -/
private theorem move_leave_valid (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (q : Fin w.D) (hq : q.val < w.G.degree (c i).1) :
    (graphAgentSystem w p).move (env0 w p) c i (.leave q) = w.G.nbr (c i).1 q := by
  dsimp only [graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem]
  exact ite_eq_left hq

/-- Moving via an invalid port in `graphAgentSystem` stays at the current node. -/
private theorem move_leave_inv (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (q : Fin w.D) (hq : ¬ q.val < w.G.degree (c i).1) :
    (graphAgentSystem w p).move (env0 w p) c i (.leave q) = (c i).1 := by
  dsimp only [graphAgentSystem, MobilityMatters.Graphs.AgentsRound.labelledAgentSystem]
  exact ite_eq_right hq

/-- One fully synchronous round preserves `Inv`. -/
private theorem inv_step (w : GraphAgentInstance) (p : GraphAgentProgram) (hp : p.Silent)
    (h2 : p.agents = 2) (hvis : w.labelsVisible = false) (u v : Fin w.n)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem w p) p.stateType)
    (hc : Inv w p h2 u v c) :
    Inv w p h2 u v (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c) := by
  have hcomp := compute_eq w p hp h2 hvis u v c hc
  set out := (p.toAlgorithm w).compute (c ⟨0, by omega⟩).2
    ((graphAgentSystem w p).look (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩) with hout
  have h0s : (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c
      ⟨0, by omega⟩).2 = out.1 := by
    simp [MobilityMatters.Common.step, hout]
  have h1s : (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c
      ⟨1, by omega⟩).2 = out.1 := by
    simp [MobilityMatters.Common.step, ← hcomp, hout]
  have h0l : (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c
      ⟨0, by omega⟩).1.2 = out.2.1 := by
    simp [MobilityMatters.Common.step, hout]
  have h1l : (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c
      ⟨1, by omega⟩).1.2 = out.2.1 := by
    simp [MobilityMatters.Common.step, ← hcomp, hout]
  have h0p : (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c
      ⟨0, by omega⟩).1.1 =
      (graphAgentSystem w p).move (env0 w p) (fun a => (c a).1) ⟨0, by omega⟩ out.2.2 := by
    simp [MobilityMatters.Common.step, hout]
  have h1p : (MobilityMatters.Common.step _ (p.toAlgorithm w) Set.univ (env0 w p) c
      ⟨1, by omega⟩).1.1 =
      (graphAgentSystem w p).move (env0 w p) (fun a => (c a).1) ⟨1, by omega⟩ out.2.2 := by
    simp [MobilityMatters.Common.step, ← hcomp, hout]
  rcases hc with ⟨_, _, hSV, ps, tr, hu, hv⟩
  refine ⟨h0s.trans h1s.symm, h0l.trans h1l.symm, ?_⟩
  rw [h0p, h1p]
  cases hact : out.2.2 with
  | stay =>
    exact ⟨hSV, ps, tr, hu, hv⟩
  | terminate =>
    exact ⟨hSV, ps, tr, hu, hv⟩
  | leave q =>
    by_cases hq : q.val < w.G.degree (c ⟨0, by omega⟩).1.1
    · have hst := sameView_step hSV hq
      rw [move_leave_valid w p _ ⟨0, by omega⟩ q hq,
        move_leave_valid w p _ ⟨1, by omega⟩ q hst.1]
      refine ⟨hst.2.2, ps ++ [q], tr ++ [q.val, (w.G.rev (c ⟨0, by omega⟩).1.1 q).val], ?_, ?_⟩
      · exact portPath_append w.G ps [q] u (c ⟨0, by omega⟩).1.1 (w.G.nbr (c ⟨0, by omega⟩).1.1 q)
          tr [q.val, (w.G.rev (c ⟨0, by omega⟩).1.1 q).val] hu (by simp [portPath, hq])
      · rw [hst.2.1]
        exact portPath_append w.G ps [q] v (c ⟨1, by omega⟩).1.1 (w.G.nbr (c ⟨1, by omega⟩).1.1 q)
          tr [q.val, (w.G.rev (c ⟨1, by omega⟩).1.1 q).val] hv (by simp [portPath, hst.1])
    · have hq' : ¬ q.val < w.G.degree (c ⟨1, by omega⟩).1.1 := sameView_degree hSV ▸ hq
      rw [move_leave_inv w p _ ⟨0, by omega⟩ q hq,
        move_leave_inv w p _ ⟨1, by omega⟩ q hq']
      exact ⟨hSV, ps, tr, hu, hv⟩

/-- `Inv` holds in every round of `syncConf`. -/
private theorem inv_all (w : GraphAgentInstance) (p : GraphAgentProgram) (hp : p.Silent)
    (h : p.agents = w.team) (h2 : w.team = 2) (hvis : w.labelsVisible = false)
    (hSV : SameView w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩)) (t : ℕ) :
    Inv w p (h.trans h2) (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩) (syncConf w p h t) := by
  induction t with
  | zero => exact inv_init w p h h2 hSV
  | succ t ih => exact inv_step w p hp (h.trans h2) hvis _ _ _ ih

/-- The fully synchronous schedule is fair. -/
private theorem univ_fair {A : Type} :
    MobilityMatters.Schedule.RoundSchedule.Fair (A := A) (fun _ => Set.univ) :=
  MobilityMatters.Survey.Rendezvous.Shared.UnivFair.univ_fair

/-- A swap between round `t` and `t + 1` in `syncConf` yields `PalindromePath w.G u v`. -/
private theorem palindrome_of_sync_swap (w : GraphAgentInstance) (p : GraphAgentProgram)
    (hp : p.Silent) (h : p.agents = w.team) (h2 : w.team = 2) (hvis : w.labelsVisible = false)
    (u v : Fin w.n) (t : ℕ)
    (hc : Inv w p (h.trans h2) u v (syncConf w p h t))
    (h01 : (syncConf w p h t ⟨0, by omega⟩).1.1 = (syncConf w p h (t + 1) ⟨1, by omega⟩).1.1)
    (h10 : (syncConf w p h t ⟨1, by omega⟩).1.1 = (syncConf w p h (t + 1) ⟨0, by omega⟩).1.1) :
    PalindromePath w.G u v := by
  have hcomp := compute_eq w p hp (h.trans h2) hvis u v (syncConf w p h t) hc
  set out := (p.toAlgorithm w).compute (syncConf w p h t ⟨0, by omega⟩).2
    ((graphAgentSystem w p).look (env0 w p) (fun a => (syncConf w p h t a).1) ⟨0, by omega⟩) with hout
  have h0p : (syncConf w p h (t + 1) ⟨0, by omega⟩).1.1 =
      (graphAgentSystem w p).move (env0 w p) (fun a => (syncConf w p h t a).1) ⟨0, by omega⟩ out.2.2 := by
    simp [syncConf, MobilityMatters.Common.step, hout]
  have h1p : (syncConf w p h (t + 1) ⟨1, by omega⟩).1.1 =
      (graphAgentSystem w p).move (env0 w p) (fun a => (syncConf w p h t a).1) ⟨1, by omega⟩ out.2.2 := by
    simp [syncConf, MobilityMatters.Common.step, ← hcomp, hout]
  rcases hc with ⟨_, _, hSV, ps, tr, hu, hv⟩
  rw [h0p] at h10
  rw [h1p] at h01
  cases hact : out.2.2 with
  | stay =>
    rw [hact] at h01
    exact palindrome_of_eq hu (h01 ▸ hv)
  | terminate =>
    rw [hact] at h01
    exact palindrome_of_eq hu (h01 ▸ hv)
  | leave q =>
    by_cases hq : q.val < w.G.degree (syncConf w p h t ⟨0, by omega⟩).1.1
    · have hst := sameView_step hSV hq
      rw [hact, move_leave_valid w p _ ⟨0, by omega⟩ q hq] at h10
      rw [hact, move_leave_valid w p _ ⟨1, by omega⟩ q hst.1] at h01
      exact palindrome_of_swap hu hv hSV hq h10.symm h01.symm
    · have hq' : ¬ q.val < w.G.degree (syncConf w p h t ⟨1, by omega⟩).1.1 := sameView_degree hSV ▸ hq
      rw [hact, move_leave_inv w p _ ⟨1, by omega⟩ q hq'] at h01
      exact palindrome_of_eq hu (h01 ▸ hv)

theorem infeasible_unsolvable (a : model_async_anonymous.Algo) (w : GraphAgentInstance)
    (ha : model_async_anonymous.admits a w) (h2 : w.team = 2) (hf : ¬ StartsFeasible w) :
    ¬ model_async_anonymous.Solves a w := by
  intro hs
  have h2le : 2 ≤ w.team := le_of_eq h2.symm
  have hnotF : ¬ AsyncAnonFeasible w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h2le⟩) :=
    fun hF => hf ⟨h2le, hF⟩
  have hSV : SameView w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h2le⟩) :=
    Classical.byContradiction fun hnsv => hnotF (Or.inl hnsv)
  have hNoPal : ¬ PalindromePath w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h2le⟩) :=
    fun hpal => hnotF (Or.inr hpal)
  have hvis : w.labelsVisible = false := ha.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hagents, hsil, -, -, hread⟩ :=
    (show RendezvousAsyncMemory.task axes_async_anonymous parts_async_anonymous a.1 w from hs)
  have hp : a.1.program.Silent := hsil rfl
  obtain ⟨t, i, j, hij, hmeet⟩ := hread hagents (syncExec w a.1.program hagents).toRelaxed
    univ_fair rfl
    ⟨MobilityMatters.Common.Execution.noFaults _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  have hinv := inv_all w a.1.program hp hagents h2 hvis hSV t
  have hpa : a.1.program.agents = 2 := hagents.trans h2
  let i0 : Fin a.1.program.agents := ⟨0, by omega⟩
  let i1 : Fin a.1.program.agents := ⟨1, by omega⟩
  have hij_cases : (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) := by
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · exfalso; exact hij (Fin.ext (hi0.trans hj0.symm))
    · exact Or.inl ⟨Fin.ext hi0, Fin.ext hj1⟩
    · exact Or.inr ⟨Fin.ext hi1, Fin.ext hj0⟩
    · exfalso; exact hij (Fin.ext (hi1.trans hj1.symm))
  have hpal : PalindromePath w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h2le⟩) := by
    rcases hmeet with heq | ⟨hswap1, hswap2⟩
    · rcases hinv with ⟨_, _, _, ps, tr, hu, hv⟩
      have heq01 : (syncConf w a.1.program hagents t i0).1.1 =
          (syncConf w a.1.program hagents t i1).1.1 := by
        rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq
        · exact heq.symm
      exact palindrome_of_eq hu (heq01 ▸ hv)
    · rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact palindrome_of_sync_swap w a.1.program hp hagents h2 hvis _ _ t hinv hswap1 hswap2
      · exact palindrome_of_sync_swap w a.1.program hp hagents h2 hvis _ _ t hinv hswap2 hswap1
  exact hNoPal hpal

end MobilityMatters.Survey.Rendezvous.AsyncAnonymousImpossible
