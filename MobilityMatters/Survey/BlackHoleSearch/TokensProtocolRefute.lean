module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRegression
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolReplay
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFairRun
public import MobilityMatters.Survey.BlackHoleSearch.Shared.CrouteSound

@[expose] public section

/-!
# Theorem 1 of Dobrev et al. (2013) fails for the accepted token protocol (hub #3353, #17 Route F-1)

`dobrevProtocol` as accepted (with the #3112 repair of Alg. 3 l. 14-15) does not satisfy
`SolvesNative`. On the six-node, 2-connected graph `cInst` (Δ = 3, so Δ + 1 = 4 agents; homebase 0,
Sr1 = 1, Sr2 = 2, black hole 5) the 222-event schedule `sched` (found by
ownscratch/lane1/t3320/cex2.py, the #3320 counterexample) reaches a configuration in which no agent
is enabled or in transit while agent 0 is still `here` (a deadlock). The finite run, followed by
delays of an idle agent forever, is a native `Execution` satisfying `Scheduler`: an agent enabled
(latched `awake`) or in transit stays so under every event of another agent, and it is not so at
the end, so it is selected later while still enabled or in transit. A dead or terminated agent
keeps its status, and agent 0 is `here` at the end, so no configuration of the execution is
`Solved`.
Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), Theorem 1 (p. 44), with the model
of §2 (pp. 30-31) as formalised in `TokenPlaces`; the protocol is
`TokensProtocolImplementation.dobrevProtocol` (hub #16, #3112).

| source | Lean name | status |
|---|---|---|
| Theorem 1 (p. 44), for the accepted protocol | `dobrevProtocol_not_solvesNative` | REFUTED (PROVED negation) |
| (run) the #3320 schedule reaches a quiet configuration with agent 0 `here` | `stuck_config` | PROVED (by `cbv` replay) |
| (semantics) a reachable configuration ends a finite run | `reachable_run` | PROVED |
| (semantics) a quiet reachable configuration extends to an idle execution | `exists_exec_of_quiet` | PROVED |
| (semantics) an eventually quiet execution satisfies `Scheduler` | `scheduler_of_quiet` | PROVED |
| (semantics) a dead or terminated agent keeps its status | `step_status_fixed` | PROVED |

The idle extension is built directly (configuration constant after the prefix); it is the content
of `TokensProtocolSafety.config_const_of_idle`, not imported because that file rests on open
subtasks. The replay machinery (`Snap`, `tick2`, `replay2`, `replay2_reach`) and the graph are
moved from ownscratch/lane1/t3320/StoreClaimCex3320.lean (after ownscratch/lane8/HomeHolderCex3272.lean).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRefute

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolRegression TokensProtocolReplay

section Replay

variable {w : GraphInst} {k : ℕ}

/-- `start2` describes the initial configuration of `dobrevProtocol`. -/
theorem matches2_initial : Matches2 (start2 w k) (initial w k (dobrevProtocol w)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by funext j; simp [start2, initial],
    fun j => by simp [start2, initial, List.getD_eq_getElem?_getD]⟩

/-- The core rule of agent `i` run on its decoded memory (arrival bookkeeping, R4 trigger, at most
256 frames), as `TokensProtocolRegression.instruction` but keeping the wait set; `none` unless the
reply is `wait` or a move through a port below the degree of the view (a move records `pending`). -/
def instruction2 (Δ : ℕ) (s : Snap w k) (i : Fin k) : Option Atom2 :=
  let u := forget (view s.base i)
  match exec w.n Δ u 256 (r4auto u (arrive u (s.base.mem i))) with
  | .act o .wait wf m => some ⟨o, .wait, wf, m⟩
  | .act o (.go p) wf m =>
    if p < u.degree then some ⟨o, .go p, wf, {m with pending := some p}⟩ else none
  | _ => none

/-- An atom returned by `instruction2` is the reply of `coreRule` on the snapshot's memory and view. -/
theorem instruction2_core {Δ : ℕ} {s : Snap w k} {i : Fin k} {a : Atom2}
    (h : instruction2 Δ s i = some a) :
    coreRule w.n Δ (Encodable.encode (s.base.mem i)) (forget (view s.base i)) =
      a.raw (Encodable.encode a.next) := by
  unfold instruction2 at h
  unfold coreRule
  rw [Encodable.encodek]
  dsimp only at h
  split at h
  · cases h
    simp_all [Atom2.raw]
  · split at h
    · cases h
      simp_all [Atom2.raw]
    · simp at h
  · simp at h

/-- A node step of agent `i`: the atom of `instruction2` if its token operation passes the legality
guard `opOK`, else `none` (a guard firing is not replayed). -/
def atomic2 (Δ : ℕ) (s : Snap w k) (i : Fin k) : Option (Snap w k) := do
  let a ← instruction2 Δ s i
  if opOK (view s.base i) (decorate w.D (a.raw 0)).operation then some (applyAtom2 s i a)
  else none

/-- A replayed node step is the local computation of the native step: the resources are a `Chosen`
token change of the protocol's operation, and the result matches `compute`. -/
theorem atomic2_sound {Δ : ℕ} (hΔ : delta w = Δ) {s t : Snap w k} {c : Configuration w k}
    (i : Fin k) (hm : Matches2 s c) (h : atomic2 Δ s i = some t) :
    ∃ r, let a := (dobrevProtocol w).rule (c.agents.state i) (localView c i)
      Chosen c.resources r i (c.agents.pos i) a.operation ∧
      TokenChange i (c.agents.pos i) c.resources r ∧ Matches2 t (compute c i r a) := by
  unfold atomic2 at h
  cases hi : instruction2 Δ s i with
  | none => simp [hi] at h
  | some a =>
    simp only [hi, Option.bind_eq_bind, Option.bind] at h
    let raw := decorate w.D (a.raw 0)
    have hok : opOK (view s.base i) raw.operation = true := by
      by_contra hn
      simp [raw, hn] at h
    have ht : applyAtom2 s i a = t := by simpa [raw, hok] using h
    subst t
    let reply : Reply w := ⟨raw.operation, Encodable.encode a.next, raw.action, raw.waitFor, none⟩
    have hrule : (dobrevProtocol w).rule (c.agents.state i) (localView c i) = reply := by
      have hv : localView c i = view s.base i := by
        unfold localView view
        rw [hm.pos, hm.entry, hm.resources]
      rw [hm.state, hv, dobrevProtocol_uniform]
      dsimp only
      rw [hΔ, instruction2_core hi, guard_passes]
      · rfl
      · exact hok
    obtain ⟨hc, ht⟩ := resources_legal s.base i raw.operation hok
    refine ⟨updateResources s.base i raw.operation, ?_⟩
    dsimp only
    rw [hrule]
    refine ⟨by simpa only [reply, hm.resources, hm.pos] using hc,
      by simpa only [hm.resources, hm.pos] using ht, ?_⟩
    have hmem : Function.update (fun j => Encodable.encode (s.base.mem j)) i
        (Encodable.encode a.next)
        = fun j => Encodable.encode (Function.update s.base.mem i a.next j) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
    have hwait : Function.update (fun j => (s.wait j).toFinset) i
        ((a.wf.filterMap (convPlace w.D)).toFinset)
        = fun j => (Function.update s.wait i (a.wf.filterMap (convPlace w.D)) j).toFinset := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (rw [compute_waitFor, hm.waitFor]; exact hwait)
      | (intro j
         rw [compute_awake]
         simp only [applyAtom2, getD_map_finRange]
         by_cases hji : j = i
         · subst hji; simp
         · rw [Function.update_of_ne hji]
           simp only [hji, ite_false, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
           rw [enabled_iff hm j, hm.waitFor, hm.pos]
           simp [List.mem_toFinset, raw])
      | (cases he : (decorate w.D (a.raw 0)).action <;>
          simp [compute, applyAtom2, reply, raw, he, actStep, hm.pos, hm.entry, hm.status,
            hm.state, hm.queue, hmem, net]
         all_goals (split <;> rfl))

/-- Death of agent `i` on the link from port `p` into the black hole (`vanish`). -/
def vanish2 (s : Snap w k) (i : Fin k) (p : Fin w.D) : Snap w k :=
  { s with base := vanish s.base i p }

/-- `vanish2` matches `destroy` when the link from port `p` leads to the black hole `b`. -/
theorem vanish2_matches {b : Fin w.n} {s : Snap w k} {c : Configuration w k} (hm : Matches2 s c)
    (i : Fin k) (p : Fin w.D) (h : w.G.nbr (s.base.pos i) p = b) :
    Matches2 (vanish2 s i p) (destroy c b i p) := by
  constructor <;> simp [vanish2, vanish, destroy, delivered, arriveStep, hm.pos, hm.entry,
    hm.status, hm.state, hm.queue, hm.waitFor, hm.resources, hm.awake, net, h]

/-- One event; a death is replayed by `vanish2`. -/
def tick2 (Δ : ℕ) (b : Fin w.n) (s : Snap w k) (i : Fin k) : Option (Snap w k) :=
  match s.base.status i with
  | .here => if enabledB s i then atomic2 Δ s i else none
  | .transit p =>
    match s.base.queue (s.base.pos i, p) with
    | [] => none
    | j :: _ =>
      if j = i then
        if w.G.nbr (s.base.pos i) p = b then some (vanish2 s i p) else atomic2 Δ (land2 s i p) i
      else none
  | _ => none

/-- A replay event is a native step of the selected agent (a node step, an arrival followed by its
node step, or a death), with some death flag. -/
theorem tick2_sound {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} {s t : Snap w k}
    {c : Configuration w k} {i : Fin k} (hm : Matches2 s c) (h : tick2 Δ b s i = some t) :
    ∃ d fatal, Step b (dobrevProtocol w) c d i fatal ∧ Matches2 t d := by
  unfold tick2 at h
  cases hs : s.base.status i with
  | here =>
    by_cases he : enabledB s i = true
    · have hu : atomic2 Δ s i = some t := by simpa [hs, he] using h
      have enabled : Enabled c i := (enabled_iff hm i).2 he
      obtain ⟨r, hc, ht, hh⟩ := atomic2_sound hΔ i hm hu
      exact ⟨_, false, Step.node c i r enabled hc ht, hh⟩
    · simp [hs, he] at h
  | transit p =>
    have ht : c.agents.status i = .transit p := (congrFun hm.status i).trans hs
    cases hq : s.base.queue (s.base.pos i, p) with
    | nil => simp [hs, hq] at h
    | cons j rest =>
      by_cases hj : j = i
      · subst j
        have hqueue : c.queue (c.agents.pos i, p) = i :: rest := by
          simpa only [hm.queue, hm.pos] using hq
        by_cases hb : w.G.nbr (s.base.pos i) p = b
        · have ht' : t = vanish2 s i p := by simpa [hs, hq, hb] using h.symm
          subst ht'
          have hqueue : c.queue (c.agents.pos i, p) = i :: rest := by
            simpa only [hm.queue, hm.pos] using hq
          exact ⟨_, true, Step.death c i p rest ht hqueue (by rw [hm.pos]; exact hb),
            vanish2_matches hm i p hb⟩
        · have safe : w.G.nbr (c.agents.pos i) p ≠ b := by
            rw [hm.pos]
            exact hb
          have hu : atomic2 Δ (land2 s i p) i = some t := by simpa [hs, hq, hb] using h
          obtain ⟨r, hc, hchange, hh⟩ := atomic2_sound hΔ i (land2_matches hm i p hb) hu
          have hp := delivered_pos c b i p safe
          rw [hp] at hc hchange
          exact ⟨_, false, Step.arrival c i p rest ht hqueue safe r hc hchange, hh⟩
      · simp [hs, hq, hj] at h
  | done _ => simp [hs] at h
  | dead => simp [hs] at h

/-- Replay a list of selections with `tick2`; `none` as soon as an event is not replayable. -/
def replay2 (Δ : ℕ) (b : Fin w.n) : List (Fin k) → Snap w k → Option (Snap w k)
  | [], s => some s
  | i :: rest, s =>
    match tick2 Δ b s i with
    | none => none
    | some t => replay2 Δ b rest t

/-- Soundness of the replay: if the replay of `sel` succeeds from a snapshot matching a reachable
configuration, its result matches a reachable configuration. -/
theorem replay2_reach {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} :
    ∀ (sel : List (Fin k)) {s s' : Snap w k} {c : Configuration w k},
      Matches2 s c → Reachable b (dobrevProtocol w) c → replay2 Δ b sel s = some s' →
      ∃ d, Reachable b (dobrevProtocol w) d ∧ Matches2 s' d
  | [], s, s', c, hm, hr, h => by
    simp only [replay2, Option.some.injEq] at h
    subst h
    exact ⟨c, hr, hm⟩
  | i :: rest, s, s', c, hm, hr, h => by
    simp only [replay2] at h
    cases htk : tick2 Δ b s i with
    | none => simp [htk] at h
    | some t =>
      rw [htk] at h
      obtain ⟨d, _, hstep, hd⟩ := tick2_sound hΔ hm htk
      exact replay2_reach hΔ rest hd (Reachable.next hr hstep) h

end Replay

/-! ## The graph: H = 0, Sr1 = 1, Sr2 = 2, nodes 3, 4, black hole 5 -/

/-- The degrees of the six nodes: node 3 and node 4 have degree 3 (Δ = 3), the others 2. -/
def cDegrees : Fin 6 → ℕ := ![2, 2, 2, 3, 3, 2]
/-- The neighbour through each port (entries at ports ≥ degree are padding). Edges: 0–1, 0–2, 1–3,
2–4, 3–4, 3–5, 4–5; the homebase 0 reaches `Sr1` = 1 by port 0 and `Sr2` = 2 by port 1. -/
def cNbr : Fin 6 → Fin 3 → Fin 6 :=
  ![![1, 2, 1], ![0, 3, 0], ![0, 4, 0], ![1, 4, 5], ![2, 3, 5], ![3, 4, 3]]
/-- The port of the reverse link (entries at ports ≥ degree are padding). -/
def cRev : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![2, 2, 0]]

/-- The six-node port graph of the counterexample. -/
def cGraph : PortGraph (Fin 6) 3 where
  degree := cDegrees
  degree_le := by decide
  nbr := cNbr
  nbr_inj := by decide
  rev := cRev
  rev_valid := by decide
  rev_spec := by decide

/-- For each deleted node `z` and start node `x`, a port path from `x` to `root z` avoiding `z`
(checked by `cRouteOK`, used for two-connectivity). -/
def cRoutes : Fin 6 → Fin 6 → List (Fin 3) :=
  ![![[], [], [1, 1, 0], [0], [1, 0], [0, 0]], ![[], [], [0], [1, 0, 0], [0, 0], [1, 0, 0]],
    ![[], [0], [], [0, 0], [1, 0, 0], [0, 0, 0]], ![[], [0], [0], [], [0, 0], [1, 0, 0]],
    ![[], [0], [0], [0, 0], [], [0, 0, 0]], ![[], [0], [0], [0, 0], [0, 0], []]]

/-- Boolean check that a port path from `x` stays off `z`, uses valid ports and ends at `root z`. -/
def cRouteOK (z : Fin 6) (x : Fin 6) : List (Fin 3) → Bool
  | [] => decide (x = root z)
  | p :: ps =>
    let y := cNbr x p
    decide (x ≠ z ∧ y ≠ z ∧ p.val < cDegrees x) && cRouteOK z y ps

/-- A checked route is a walk from `x` to `root z` in the graph with node `z` deleted. -/
theorem cRoute_sound (z x : Fin 6) (ps : List (Fin 3)) (h : cRouteOK z x ps = true) :
    Relation.ReflTransGen (fun a b => a ≠ z ∧ b ≠ z ∧ Adj cGraph a b) x (root z) :=
  Shared.CrouteSound.checkedRoute_sound cGraph z (root z) (cRouteOK z) (fun _ => rfl)
    (fun _ _ _ => rfl) x ps h

/-- The instance of the counterexample: `cGraph` with homebase 0, no loops, two-connected (every
node but `z` reaches `root z` without `z`, by `cRoutes`). -/
abbrev cInst : GraphInst where
  n := 6
  D := 3
  G := cGraph
  h := 0
  noLoops := by unfold NoLoops; decide
  twoConnected := by
    refine ⟨by decide, ?_⟩
    intro z x y hx hy
    have h : ∀ z x, x ≠ z → cRouteOK z x (cRoutes z x) = true := by decide
    apply (cRoute_sound z x _ (h z x hx)).trans
    refine Relation.ReflTransGen.mono ?_ (root z) y (cRoute_sound z y _ (h z y hy)).swap
    intro a b he
    obtain ⟨ha, hb, p, hp, e⟩ := he
    exact ⟨hb, ha, cGraph.rev b p, e ▸ cGraph.rev_valid b p hp,
      e ▸ cGraph.rev_spec b p hp⟩

/-- The maximum degree of `cInst` is 3, so `dobrevProtocol` uses Δ + 1 = 4 agents. -/
theorem delta_c : delta cInst = 3 := by
  unfold delta
  exact le_antisymm (Finset.sup_le fun x _ => cGraph.degree_le x)
    (Finset.le_sup (f := cInst.G.degree) (Finset.mem_univ (3 : Fin 6)))

/-- The black hole of the counterexample: node 5 (neighbours 3 and 4). -/
abbrev cHole : Fin 6 := 5

/-- The schedule (agents S = 0, W = 1, X = 2, V = 3), from ownscratch/lane1/t3320/cex2.py. -/
def sched : List (Fin 4) := [2, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 0, 0, 2, 3, 3, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 3, 2, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

/-- The end test of the replay: no agent is enabled or in transit, and agent 0 is `here`. -/
def good (s : Snap cInst 4) : Bool :=
  (List.finRange 4).all (fun i => !enabledB s i && !isTransit (s.base.status i)) &&
  isHere (s.base.status 0)

set_option cbv.maxSteps 20000000 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
/-- The replay of `sched` on `cInst` with black hole 5 succeeds from `start2` and ends in a `good`
snapshot (checked by `cbv` evaluation). -/
theorem finalOk_true : (replay2 3 cHole sched (start2 cInst 4)).any good = true := by cbv

/-- The replayed #3320 run reaches a quiet configuration with agent 0 `here`. -/
theorem stuck_config : ∃ c : Configuration cInst 4, Reachable cHole (dobrevProtocol cInst) c ∧
    (∀ i, ¬ Enabled c i ∧ ∀ p, c.agents.status i ≠ .transit p) ∧
    c.agents.status 0 = .here := by
  obtain ⟨s, hr, hok⟩ := (Option.any_eq_true _ _).mp finalOk_true
  obtain ⟨c, hreach, hm⟩ := replay2_reach delta_c sched matches2_initial Reachable.initial hr
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at hok
  obtain ⟨hq, h0⟩ := hok
  refine ⟨c, hreach, ?_, ?_⟩
  · intro i
    have hi := hq i
    simp only [Bool.not_eq_true'] at hi
    refine ⟨fun he => ?_, fun p hp => ?_⟩
    · rw [(enabled_iff hm i).1 he] at hi
      exact absurd hi.1 (by decide)
    · rw [hm.status] at hp
      rw [hp] at hi
      exact absurd hi.2 (by simp [isTransit])
  · rw [hm.status]
    revert h0
    cases s.base.status 0 <;> simp [isHere]

/-! ## From a quiet reachable configuration to a `Scheduler` execution -/

section Generic

variable {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}

/-- A reachable configuration is the end of a finite run from the initial configuration. -/
theorem reachable_run (i0 : Fin k) {c : Configuration w k} (h : Reachable b P c) :
    ∃ (T : ℕ) (f : ℕ → Configuration w k) (s : ℕ → Fin k) (dth : ℕ → Bool),
      f 0 = initial w k P ∧ f T = c ∧ ∀ t < T, Step b P (f t) (f (t + 1)) (s t) (dth t) := by
  induction h with
  | initial => exact ⟨0, fun _ => initial w k P, fun _ => i0, fun _ => false, rfl, rfl,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | @next c d i death _ hstep ih =>
    obtain ⟨T, f, s, dth, h0, hT, hs⟩ := ih
    refine ⟨T + 1, fun t => if t ≤ T then f t else d, fun t => if t < T then s t else i,
      fun t => if t < T then dth t else death, ?_, ?_, ?_⟩
    · show (if 0 ≤ T then f 0 else d) = initial w k P
      simp only [Nat.zero_le, ↓reduceIte, h0]
    · show (if T + 1 ≤ T then f (T + 1) else d) = d
      have h1 : ¬ T + 1 ≤ T := by omega
      simp only [h1, ↓reduceIte]
    · intro t ht
      show Step b P (if t ≤ T then f t else d) (if t + 1 ≤ T then f (t + 1) else d)
        (if t < T then s t else i) (if t < T then dth t else death)
      by_cases htT : t < T
      · have h1 : t + 1 ≤ T := htT
        simp only [htT.le, h1, htT, ↓reduceIte]
        exact hs t htT
      · have htE : t = T := by omega
        subst htE
        have h1 : ¬ t + 1 ≤ t := by omega
        simp only [Nat.le_refl, h1, htT, ↓reduceIte]
        rw [hT]
        exact hstep

/-- The latched enabled condition and transit survive every event of another agent. -/
theorem keep_live {c d : Configuration w k} {j i : Fin k} {death : Bool}
    (hs : Step b P c d j death) (hij : j ≠ i)
    (h : Enabled c i ∨ ∃ q, c.agents.status i = .transit q) :
    Enabled d i ∨ ∃ q, d.agents.status i = .transit q := by
  rcases h with h | ⟨q, hq⟩
  · exact Or.inl (TokensProtocolFairRun.step_enabled hs hij h)
  · exact Or.inr ⟨q, (TokensProtocolFairRun.step_other hs hij).1.trans hq⟩

/-- An execution that is quiet from some time on satisfies `Scheduler`. -/
theorem scheduler_of_quiet (e : Execution w k b P) (T : ℕ)
    (hT : ∀ t, T ≤ t → ∀ i, ¬ Enabled (e.config t) i ∧
      ∀ p, (e.config t).agents.status i ≠ .transit p) :
    Scheduler e := by
  classical
  have key : ∀ t i, (Enabled (e.config t) i ∨ ∃ q, (e.config t).agents.status i = .transit q) →
      ∃ u, t ≤ u ∧ e.selected u = i ∧
        (Enabled (e.config u) i ∨ ∃ q, (e.config u).agents.status i = .transit q) := by
    intro t i h
    have hex : ∃ m, e.selected (t + m) = i := by
      by_contra hno
      have hno' : ∀ m, e.selected (t + m) ≠ i := fun m hm => hno ⟨m, hm⟩
      have hall : ∀ m, Enabled (e.config (t + m)) i ∨
          ∃ q, (e.config (t + m)).agents.status i = .transit q := by
        intro m
        induction m with
        | zero => exact h
        | succ m ih => exact keep_live (e.next (t + m)) (hno' m) ih
      rcases hall T with h' | ⟨q, hq⟩
      · exact (hT (t + T) (Nat.le_add_left T t) i).1 h'
      · exact (hT (t + T) (Nat.le_add_left T t) i).2 q hq
    have hup : ∀ m, m ≤ Nat.find hex → (Enabled (e.config (t + m)) i ∨
        ∃ q, (e.config (t + m)).agents.status i = .transit q) := by
      intro m
      induction m with
      | zero => intro _; exact h
      | succ m ih =>
        intro hm
        exact keep_live (e.next (t + m)) (Nat.find_min hex (by omega)) (ih (by omega))
    exact ⟨t + Nat.find hex, Nat.le_add_right _ _, Nat.find_spec hex, hup _ (Nat.le_refl _)⟩
  exact ⟨fun t i p hp => key t i (Or.inr ⟨p, hp⟩), fun t i hE => key t i (Or.inl hE)⟩

/-- The selected agent of a step is a delay, enabled, or in transit. -/
theorem step_cases {c d : Configuration w k} {j : Fin k} {death : Bool}
    (hs : Step b P c d j death) :
    d = c ∨ Enabled c j ∨ ∃ p, c.agents.status j = .transit p := by
  cases hs with
  | delay => exact Or.inl rfl
  | node _ _ hen _ _ => exact Or.inr (Or.inl hen)
  | arrival _ p _ htr _ _ _ _ _ => exact Or.inr (Or.inr ⟨p, htr⟩)
  | death _ p _ htr _ _ => exact Or.inr (Or.inr ⟨p, htr⟩)

/-- A dead or terminated agent (neither `here` nor in transit) keeps its status. -/
theorem step_status_fixed {c d : Configuration w k} {j : Fin k} {death : Bool}
    (hs : Step b P c d j death) (i : Fin k)
    (h1 : c.agents.status i ≠ .here) (h2 : ∀ p, c.agents.status i ≠ .transit p) :
    d.agents.status i = c.agents.status i := by
  by_cases hij : j = i
  · subst hij
    rcases step_cases hs with rfl | hE | ⟨p, hp⟩
    · rfl
    · exact absurd hE.1 h1
    · exact absurd hp (h2 p)
  · exact (TokensProtocolFairRun.step_other hs hij).1

/-- Along an execution, an agent that is neither `here` nor in transit at time `t` (dead or
terminated) keeps its status at every later time. -/
theorem exec_status_fixed (e : Execution w k b P) (t : ℕ) (i : Fin k)
    (h1 : (e.config t).agents.status i ≠ .here)
    (h2 : ∀ p, (e.config t).agents.status i ≠ .transit p) :
    ∀ m, (e.config (t + m)).agents.status i = (e.config t).agents.status i := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1' : (e.config (t + m)).agents.status i ≠ .here := by rw [ih]; exact h1
    have h2' : ∀ p, (e.config (t + m)).agents.status i ≠ .transit p := by rw [ih]; exact h2
    exact (step_status_fixed (e.next (t + m)) i h1' h2').trans ih

/-- A quiet reachable configuration extends, by delays, to a `Scheduler` execution that reaches
it from every time on. -/
theorem exists_exec_of_quiet (i0 : Fin k) {c : Configuration w k} (hr : Reachable b P c)
    (quiet : ∀ i, ¬ Enabled c i ∧ ∀ p, c.agents.status i ≠ .transit p) :
    ∃ e : Execution w k b P, Scheduler e ∧ ∀ t, ∃ m, e.config (t + m) = c := by
  obtain ⟨T, f, s, dth, h0, hT, hs⟩ := reachable_run i0 hr
  have hidle : ∀ t, T ≤ t → f (min t T) = c := fun t ht => by rw [Nat.min_eq_right ht, hT]
  let e : Execution w k b P :=
    { config := fun t => f (min t T)
      selected := fun t => if t < T then s t else i0
      death := fun t => if t < T then dth t else false
      starts := by
        show f (min 0 T) = initial w k P
        rw [Nat.min_eq_left (Nat.zero_le T), h0]
      next := fun t => by
        show Step b P (f (min t T)) (f (min (t + 1) T)) (if t < T then s t else i0)
          (if t < T then dth t else false)
        by_cases ht : t < T
        · simp only [ht, ↓reduceIte]
          rw [Nat.min_eq_left ht.le, Nat.min_eq_left ht]
          exact hs t ht
        · simp only [ht, ↓reduceIte]
          rw [hidle t (by omega), hidle (t + 1) (by omega)]
          exact Step.delay c i0 (quiet i0).1 (quiet i0).2 }
  refine ⟨e, scheduler_of_quiet e T ?_, ?_⟩
  · intro t ht i
    show ¬ Enabled (f (min t T)) i ∧ ∀ p, (f (min t T)).agents.status i ≠ .transit p
    rw [hidle t ht]
    exact quiet i
  · intro t
    exact ⟨T, hidle (t + T) (Nat.le_add_left T t)⟩

end Generic

/-- **Theorem 1 of Dobrev et al. (2013, p. 44) fails for the accepted protocol.** On `cInst` with
the black hole at node 5, the #3320 run followed by delays is a `Scheduler` execution in which agent
0 is never terminated, so no configuration is `Solved`. -/
theorem dobrevProtocol_not_solvesNative : ¬ ∀ w, SolvesNative w (dobrevProtocol w) := by
  intro H
  have Hterm := (H cInst).2 cHole (by decide)
  generalize hd : delta cInst = d at Hterm
  rw [delta_c] at hd
  subst hd
  obtain ⟨c, hreach, quiet, hst0⟩ := stuck_config
  obtain ⟨e, hsch, hc⟩ := exists_exec_of_quiet (0 : Fin 4) hreach quiet
  obtain ⟨T', hsol⟩ := Hterm e hsch
  obtain ⟨m, hm⟩ := hc T'
  by_cases hdead : (e.config T').agents.status 0 = .dead
  · have hfix := exec_status_fixed e T' 0 (by rw [hdead]; simp) (by rw [hdead]; simp) m
    rw [hm, hst0, hdead] at hfix
    simp at hfix
  · obtain ⟨_, out, hdone, -, -⟩ := hsol.2 0 hdead
    have hfix := exec_status_fixed e T' 0 (by rw [hdone]; simp) (by rw [hdone]; simp) m
    rw [hm, hst0, hdone] at hfix
    simp at hfix

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRefute
