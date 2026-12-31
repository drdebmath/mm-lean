module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21
public import MobilityMatters.Survey.BfsAgents.Shared.DupDbaPorts

@[expose] public section

/-!
# bfs-agents / dispersed: assembly: LevelBfsExists from the pieces (subtask of hub task 3008)

Proves `LevelBfsExists` (Phases.lean) for the rule `lvStep` and output `lvOut` from `LvShape`, `LvSound`, `LvLive` and `LvRec`, with `T = lvEnd`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Alg. 7, Lemmas 5.1-5.2: BFS tree by ports from round `lvEnd = (4L+4)(2m+2) = O(m log n)` on, records of `O(log n)` bits | `levelBfs_of_pieces` | PROVED (the implication from the pieces `LvShape`, `LvSound`, `LvLive`, `LvRec`, which are proved in their own files) |
| the run is frozen from `lvEnd` on | `lw_step_end`, `lw_next_end`, `lw_frozen`, `lw_frz` | PROVED |
| the parent pointers form a BFS tree (Lemma 5.1 + Lemma 5.2 + triangle inequality) | `lw_par`, `lwParent`, `lw_bfs` | PROVED |
| the agents know the tree by ports (`BfsPortsAt`) | `lw_ports` | PROVED |
| time bound `lvEnd ≤ 200 (m log₂ n) + 200` (`m = 0` forces `n = 1`) | `lw_time` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A walk between two distinct nodes starts with an edge. -/
theorem lw_adj_of_walk {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : u ≠ v) :
    ∃ x, G.Adj u x := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha _ => exact ⟨_, ha⟩

/-- A connected graph with at least two nodes has an edge. -/
theorem lw_edges_pos (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n) :
    0 < instanceEdges w := by
  have h01 : (⟨0, by omega⟩ : Fin w.n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨p⟩ := hc.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  obtain ⟨x, hx⟩ := lw_adj_of_walk p h01
  let _ := w.hAdj
  unfold instanceEdges
  exact Finset.card_pos.2 ⟨s(⟨0, by omega⟩, x),
    SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet _).2 hx)⟩

/-- A graph with an edge has at least two nodes. -/
theorem lw_two_le (w : GraphAgentInstance) (hm : 0 < instanceEdges w) : 2 ≤ w.n := by
  by_contra hn
  let _ := w.hAdj
  unfold instanceEdges at hm
  obtain ⟨e, he⟩ := Finset.card_pos.1 hm
  induction e using Sym2.ind with
  | h u v =>
    have hadj : w.H.Adj u v := (SimpleGraph.mem_edgeSet _).1 (SimpleGraph.mem_edgeFinset.1 he)
    have hu := u.isLt
    have hv := v.isLt
    exact hadj.ne (Fin.ext (by omega))

/-- All agents stop at the same round. -/
theorem lw_end_eq {w : GraphAgentInstance} {info : Fin w.team → LeaderInfo}
    (hP : LeaderPost w info) (i j : Fin w.team) :
    lvEnd (encInfo (info i)) = lvEnd (encInfo (info j)) := by
  obtain ⟨-, -, he, -, ⟨L, hL, -, -⟩⟩ := hP
  simp only [lvEnd, lvPer, infoLen_encInfo, infoEdges_encInfo, he, hL]

/-- The first branch of `lvStep`: after `lvEnd` the record is kept and the agent stays. -/
theorem lw_step_end (r : ℕ) (h : lvEnd (lvView r).info ≤ (lvView r).clk) :
    ∀ d arr l obs, lvStep d arr l r obs = (r, none) := by
  intro d arr l obs
  unfold lvStep
  simp only [h, ↓reduceIte]

/-- One round after `lvEnd` changes nothing for the agent. -/
theorem lw_next_end (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × ℕ) (i : Fin w.team)
    (h : lvEnd (lvView (c i).2).info ≤ (lvView (c i).2).clk) : absNext lvStep w c i = c i := by
  apply Prod.ext <;> simp only [absNext, lw_step_end _ h]

/-- From `lvEnd` on an agent is home (`LvShape`). -/
theorem lw_home (hS : LvShape) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) (t : ℕ) (i : Fin w.team)
    (ht : lvEnd (encInfo (info i)) ≤ t) : (lvRun w info t i).1 = w.start i := by
  rcases (hS w hw info hP t i).2.2.2 with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · omega

/-- One round from `lvEnd` on leaves the agent's position and record unchanged. -/
theorem lw_frozen1 (hS : LvShape) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) (t : ℕ) (i : Fin w.team)
    (ht : lvEnd (encInfo (info i)) ≤ t) : lvRun w info (t + 1) i = lvRun w info t i := by
  have h := hS w hw info hP t i
  have hc : lvEnd (lvView (lvRun w info t i).2).info ≤ (lvView (lvRun w info t i).2).clk := by
    have h1 : (lvView (lvRun w info t i).2).info = encInfo (info i) := h.1
    have h2 : (lvView (lvRun w info t i).2).clk = min t (lvEnd (encInfo (info i))) := h.2.1
    rw [h1, h2]
    omega
  exact lw_next_end w (lvRun w info t) i hc

/-- The agent's position and record are frozen from `lvEnd` on. -/
theorem lw_frozen (hS : LvShape) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) (i : Fin w.team) (t : ℕ)
    (ht : lvEnd (encInfo (info i)) ≤ t) :
    lvRun w info t i = lvRun w info (lvEnd (encInfo (info i))) i := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [lw_frozen1 hS hw hP t i ht, ih]

/-- The whole configuration is frozen from `lvEnd` on. -/
theorem lw_frz (hS : LvShape) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) {i0 : Fin w.team} (t : ℕ)
    (ht : lvEnd (encInfo (info i0)) ≤ t) :
    lvRun w info t = lvRun w info (lvEnd (encInfo (info i0))) := by
  funext i
  rw [lw_frozen hS hw hP i t (by rw [lw_end_eq hP i i0]; exact ht), lw_end_eq hP i i0]

/-- From `lvEnd` on every agent is on its start node. -/
theorem lw_pos (hS : LvShape) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) {i0 : Fin w.team} (t : ℕ)
    (ht : lvEnd (encInfo (info i0)) ≤ t) (i : Fin w.team) : (lvRun w info t i).1 = w.start i :=
  lw_home hS hw hP t i (by rw [lw_end_eq hP i i0]; exact ht)

/-- From `lvEnd` on every level is the distance plus one (`LvLive`, since `2mP ≤ lvEnd`). -/
theorem lw_lev (hL : LvLive) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) {i0 : Fin w.team}
    (hi0 : (info i0).leader = true) (t : ℕ) (ht : lvEnd (encInfo (info i0)) ≤ t) (i : Fin w.team) :
    (lvSt w info t i).lev = w.H.dist (w.start i0) (w.start i) + 1 := by
  refine hL w hw info hP i0 hi0 t i (le_trans ?_ ht)
  unfold lvEnd
  rw [infoEdges_encInfo]
  exact Nat.mul_le_mul le_rfl (by omega)

/-- From `lvEnd` on only the leader has level `0`. -/
theorem lw_lev1 (hD : LvSound) (hL : LvLive) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) {i0 : Fin w.team}
    (hi0 : (info i0).leader = true) (t : ℕ) (ht : lvEnd (encInfo (info i0)) ≤ t) (i : Fin w.team) :
    (lvSt w info t i).lev = 1 ↔ i = i0 := by
  obtain ⟨hconn, hinj, -⟩ := admitted_parts hw
  constructor
  · intro h
    rw [lw_lev hL hw hP hi0 t ht i] at h
    have h0 : w.H.dist (w.start i0) (w.start i) = 0 := by omega
    exact (hinj (hconn.dist_eq_zero_iff.1 h0)).symm
  · intro h
    rw [h]
    exact (hD w hw info hP i0 hi0 t i0).1 rfl

/-- At `lvEnd` the parent port of a non-leader leads to a neighbour one step closer to the root. -/
theorem lw_par (hD : LvSound) (hL : LvLive) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) {i0 : Fin w.team}
    (hi0 : (info i0).leader = true) (i : Fin w.team) (hi : i ≠ i0) :
    ∃ p : Fin w.D, p.val = (lvSt w info (lvEnd (encInfo (info i0))) i).par ∧
      p.val < w.G.degree (w.start i) ∧ ∃ j, w.G.nbr (w.start i) p = w.start j ∧
        w.H.dist (w.start i0) (w.start j) + 1 = w.H.dist (w.start i0) (w.start i) := by
  obtain ⟨hconn, -, -⟩ := admitted_parts hw
  have hli := lw_lev hL hw hP hi0 _ le_rfl i
  obtain ⟨hp, j, hdeg, hnbr, -, hlj⟩ :=
    (hD w hw info hP i0 hi0 (lvEnd (encInfo (info i0))) i).2.2.2.2.1 hi
      (by rw [hli]; exact Nat.succ_ne_zero _)
  have hlj' := lw_lev hL hw hP hi0 _ le_rfl j
  rw [hli, hlj'] at hlj
  have h3 : w.H.dist (w.start i0) (w.start j) + 1 ≤ w.H.dist (w.start i0) (w.start i) :=
    Nat.le_of_succ_le_succ hlj
  generalize (lvSt w info (lvEnd (encInfo (info i0))) i).par = q at hp hdeg hnbr ⊢
  refine ⟨⟨q, hp⟩, rfl, hdeg, j, hnbr, ?_⟩
  have hadj : w.H.Adj (w.start i) (w.start j) := (w.compat _ _).2 ⟨⟨q, hp⟩, hdeg, hnbr⟩
  have h1 : w.H.dist (w.start j) (w.start i) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
  have h2 : w.H.dist (w.start i0) (w.start i) ≤
      w.H.dist (w.start i0) (w.start j) + w.H.dist (w.start j) (w.start i) := hconn.dist_triangle
  rw [h1] at h2
  exact le_antisymm h3 h2

/-- The port `q` as a port of `Fin D`, when it is one. -/
def lwPort (D q : ℕ) : Option (Fin D) := if h : q < D then some ⟨q, h⟩ else none

/-- `lwPort` recovers a port of `Fin D` from its value: `lwPort D p.val = some p`. It is used by `lwParent_ne` to turn a valid parent port into the parent node. -/
theorem lwPort_val {D : ℕ} (p : Fin D) : lwPort D p.val = some p := by
  simp [lwPort]

/-- The parent map of the tree: the root has none; every other node `v` has the node behind the
parent port of the agent `ag v` on it in round `T`. -/
def lwParent (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (T : ℕ) (r : Fin w.n)
    (ag : Fin w.n → Fin w.team) (v : Fin w.n) : Option (Fin w.n) :=
  if v = r then none else (lwPort w.D (lvSt w info T (ag v)).par).map (w.G.nbr v)

/-- The root has no parent in `lwParent`. Used in `lw_bfs` for the root condition of the BFS tree and for `BfsPortsAt` (`lw_ports`). -/
theorem lwParent_r (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (T : ℕ)
    (r : Fin w.n) (ag : Fin w.n → Fin w.team) : lwParent w info T r ag r = none := by
  simp [lwParent]

/-- For a node `v` other than the root whose agent has a valid parent port `p` (value equal to the recorded `par`), `lwParent` gives the neighbour of `v` behind `p`. Used in `lw_bfs` to connect the parent map to the ports found by `lw_par`. -/
theorem lwParent_ne (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (T : ℕ)
    (r : Fin w.n) (ag : Fin w.n → Fin w.team) {v : Fin w.n} (hvr : v ≠ r) (p : Fin w.D)
    (hp : p.val = (lvSt w info T (ag v)).par) : lwParent w info T r ag v = some (w.G.nbr v p) := by
  unfold lwParent
  rw [← hp, lwPort_val]
  simp [hvr]

alias lw_ports := dup_bfs_ports

/-- **The BFS tree from `lvEnd` on.** -/
theorem lw_bfs (hS : LvShape) (hD : LvSound) (hL : LvLive) {w : GraphAgentInstance}
    (hw : Admitted w) {info : Fin w.team → LeaderInfo} (hP : LeaderPost w info) {i0 : Fin w.team}
    (hi0 : (info i0).leader = true) :
    BfsFrom lvStep lvOut w (homeConf w fun i => encInfo (info i)) (lvEnd (encInfo (info i0))) := by
  obtain ⟨hconn, hinj, hteam⟩ := admitted_parts hw
  have hbij : Function.Bijective w.start :=
    (Fintype.bijective_iff_injective_and_card w.start).2 ⟨hinj, by simp [hteam]⟩
  obtain ⟨ag, hag⟩ : ∃ ag : Fin w.n → Fin w.team, ∀ v, w.start (ag v) = v :=
    ⟨_, Function.surjInv_eq hbij.2⟩
  have hag' : ∀ i, ag (w.start i) = i := fun i => hinj (hag _)
  unfold BfsFrom
  refine ⟨w.start i0, lwParent w info (lvEnd (encInfo (info i0))) (w.start i0) ag, ?_, ?_⟩
  · refine And.intro (lwParent_r _ _ _ _ _) (fun v hv => ?_)
    have hiv := hag v
    have hi : ag v ≠ i0 := fun h => hv (by rw [← hiv, h])
    obtain ⟨p, hpv, hdeg, j, hnbr, hdist⟩ := lw_par hD hL hw hP hi0 (ag v) hi
    rw [hiv] at hdeg hnbr hdist
    refine ⟨w.start j, ?_, ((w.compat _ _).2 ⟨p, hdeg, hnbr⟩).symm, hdist⟩
    rw [lwParent_ne _ _ _ _ _ hv p hpv, hnbr]
  · intro t ht
    have hst : ∀ i, lvSt w info t i = lvSt w info (lvEnd (encInfo (info i0))) i := fun i => by
      unfold lvSt
      rw [lw_frz hS hw hP t ht]
    refine lw_ports (fun i => (runFrom lvStep w (homeConf w fun i => encInfo (info i)) t i).1)
      (outOf lvOut w (runFrom lvStep w (homeConf w fun i => encInfo (info i)) t))
      (fun i => (lvSt w info t i).lev) (fun i => (lvSt w info t i).par) i0 (w.start i0)
      (lwParent w info (lvEnd (encInfo (info i0))) (w.start i0) ag) ag
      (fun i => lw_pos hS hw hP t ht i) hinj hag rfl (fun i => rfl)
      (fun i => lw_lev1 hD hL hw hP hi0 t ht i) (fun i hi => ?_) (lwParent_r _ _ _ _ _)
    obtain ⟨p, hpv, hdeg, -⟩ := lw_par hD hL hw hP hi0 i hi
    refine ⟨p, hpv.trans (congrArg LvState.par (hst i)).symm, hdeg, ?_⟩
    have hne : w.start i ≠ w.start i0 := fun h => hi (hinj h)
    exact lwParent_ne _ _ _ _ _ hne p (by rw [hag' i]; exact hpv)

/-- **The time bound**: `lvEnd = (4L+4)(2m+2) ≤ 200 (m log₂ n) + 200`. -/
theorem lw_time {w : GraphAgentInstance} (hw : Admitted w) {info : Fin w.team → LeaderInfo}
    (hP : LeaderPost w info) (i0 : Fin w.team) :
    lvEnd (encInfo (info i0)) ≤ 200 * (instanceEdges w * Nat.log2 (instanceSize w)) + 200 := by
  obtain ⟨-, -, he, -, ⟨L, hLen, -, hLb⟩⟩ := hP
  have hn : 1 ≤ w.n := by
    have := i0.isLt
    have := (admitted_parts hw).2.2
    omega
  have hsz : instanceSize w = w.n := rfl
  rw [hsz] at hLb ⊢
  simp only [lvEnd, lvPer, infoLen_encInfo, infoEdges_encInfo, he, hLen]
  rcases Nat.eq_zero_or_pos (instanceEdges w) with hm | hm
  · have hn1 : w.n < 2 := by
      by_contra h
      have := lw_edges_pos w (admitted_parts hw).1 (by omega)
      omega
    have hlog : Nat.log2 w.n = 0 := by
      by_contra h0
      have h2 : 2 ^ 1 ≤ 2 ^ Nat.log2 w.n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ Nat.log2 w.n ≤ w.n := Nat.log2_self_le (by omega)
      rw [pow_one] at h2
      omega
    rw [hlog] at hLb
    rw [hm]
    linarith
  · have hn2 : 2 ≤ w.n := lw_two_le w hm
    have hlog : 1 ≤ Nat.log2 w.n := by
      by_contra h0
      have h1 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self (n := w.n)
      have h0' : Nat.log2 w.n = 0 := by omega
      rw [h0'] at h1
      norm_num at h1
      omega
    have hm1 : 1 ≤ instanceEdges w := hm
    have hA : (4 * L + 4) * (2 * instanceEdges w + 2) ≤
        (16 * Nat.log2 w.n + 20) * (2 * instanceEdges w + 2) := Nat.mul_le_mul (by omega) le_rfl
    have hB : 1 * Nat.log2 w.n ≤ instanceEdges w * Nat.log2 w.n := Nat.mul_le_mul hm1 le_rfl
    have hC : instanceEdges w * 1 ≤ instanceEdges w * Nat.log2 w.n := Nat.mul_le_mul le_rfl hlog
    linarith

/-- [Chand2025Trees] Lemmas 5.1-5.2: Alg. 7 builds a BFS tree in `O(m log n)` rounds with `O(log n)`-bit records, from the pieces. -/
theorem levelBfs_of_pieces (hS : LvShape) (hD : LvSound) (hL : LvLive) (hR : LvRec) : LevelBfsExists := by
  obtain ⟨C0, hC0⟩ := hR
  unfold LevelBfsExists
  refine ⟨lvStep, lvOut, C0 + 200, fun w hw info hP => ?_⟩
  obtain ⟨i0, hi0, -⟩ := hP.1
  refine ⟨lvEnd (encInfo (info i0)), ?_, lw_bfs hS hD hL hw hP hi0, ?_⟩
  · exact le_trans (lw_time hw hP i0)
      (Nat.add_le_add (Nat.mul_le_mul (by omega) le_rfl) (by omega))
  · intro t i
    exact le_trans (hC0 w hw info hP t i)
      (Nat.add_le_add (Nat.mul_le_mul (by omega) le_rfl) (by omega))

end MobilityMatters.Survey.BfsAgents.DispersedAbs
