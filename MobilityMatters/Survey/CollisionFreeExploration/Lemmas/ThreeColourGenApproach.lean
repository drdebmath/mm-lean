module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourAlgo

@[expose] public section

/-!
# Three-colour protocol, general case: the run context and Y's approach by `E(y)`

Hub task 654 (split of the general-case run of the three-colour protocol, hub task 494),
lemma file of the family `collision-free-exploration` ([Das2025Collisionfree] §2.2,
Theorem 2.2, p. 28; time: remark of §2.3, p. 29). The context `GenContext` and the phase predicates of the general-case run; the approach of Y when `y` is not next to `x`.

| source | Lean name | status |
|---|---|---|
| the run context and its basic facts | `GenContext.two, presence, awakeStep, memoryStep, ...` | PROVED |
| Y's plan, X waiting, Y parked | `YPlan, XWaitM, Approached` | DEFINED |
| approach by `E(y)` (hub task 662; level of the first hit `≤ dist < n`: `ga_Lbound`, `ga_level`) | `gen_approach_far` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenApproach

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo

/-- The instance and pebble placement for the general case. -/
structure GenContext where
  w : CFInstance
  hw : WellFormed ax w
  a : Fin w.k
  b : Fin w.k
  hab : a ≠ b
  P : List (Fin w.g.n)
  placement : GenOk w.g (pebbles algo3 w) (w.start a) (w.start b) P

/-- The starting node of the designated agent `C.a` (agent `X`) in `C.w`: `C.w.start C.a`. -/
abbrev GenContext.x (C : GenContext) : Fin C.w.g.n := C.w.start C.a
/-- The starting node of the designated agent `C.b` (agent `Y`) in `C.w`: `C.w.start C.b`. -/
abbrev GenContext.y (C : GenContext) : Fin C.w.g.n := C.w.start C.b
/-- The pebble colour at each node of `C.w.g` under `pebbles algo3 C.w`, the pebble placement of the three-colour algorithm `algo3` on `C.w`. -/
noncomputable abbrev GenContext.peb (C : GenContext) : Fin C.w.g.n → ℕ := pebbles algo3 C.w
/-- The state of the run `run ax algo3 C.w` of `algo3` on `C.w` under the scheduler `ax`; `C.state t i` is the state of agent `i` at time `t`. -/
noncomputable abbrev GenContext.state (C : GenContext) := run ax algo3 C.w
/-- The node occupied by each agent at each time in the run `pos ax algo3 C.w`; `C.node t i` is the position of agent `i` at time `t`. -/
noncomputable abbrev GenContext.node (C : GenContext) := pos ax algo3 C.w

/-- The end `z` of the path `P` (Y's parking node). -/
def GenContext.z (C : GenContext) : Fin C.w.g.n := C.P.getLast?.getD C.y

/-- The memory of agent `i` at time `t`: the first component of `machine C.w.g.n (C.state t i).hist`, obtained by running the memory machine on the agent's history so far. -/
noncomputable def GenContext.memory (C : GenContext) (t : ℕ) (i : Fin C.w.k) : Mem :=
  (machine C.w.g.n (C.state t i).hist).1

/-- The view seen by agent `i` at time `t`: `viewAt ax algo3 C.w (C.node t) i (C.state t i).entry`, using all agents' positions at `t` and `i`'s entry port. -/
noncomputable def GenContext.view (C : GenContext) (t : ℕ) (i : Fin C.w.k) : View :=
  viewAt ax algo3 C.w (C.node t) i (C.state t i).entry

/-- In a team of two, the two distinct designated agents exhaust the team. -/
theorem GenContext.two (C : GenContext) (i : Fin C.w.k) : i = C.a ∨ i = C.b := by
  have hk : C.w.k = 2 := C.hw.2.2.2.1.1
  have hi := i.isLt
  have ha := C.a.isLt
  have hb := C.b.isLt
  have hab : C.a.val ≠ C.b.val := fun h => C.hab (Fin.ext h)
  by_cases h : i.val = C.a.val
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

/-- The starting nodes of the two designated agents are distinct: `C.x ≠ C.y`. This follows from `C.hab : C.a ≠ C.b` and the well-formedness of `C.w`, which makes distinct agents start at distinct nodes. -/
theorem GenContext.x_ne_y (C : GenContext) : C.x ≠ C.y :=
  fun h => C.hab (C.hw.2.2.1 h)

/-- Adjacency in `C.w.g` is symmetric: if `u` and `v` are adjacent (`Adj C.w.g u v`), then `v` and `u` are adjacent. The proof uses the well-formedness of `C.w`, in particular that the back port of an adjacency gives the reverse adjacency. -/
theorem GenContext.adj_symm (C : GenContext) {u v : Fin C.w.g.n} (h : Adj C.w.g u v) :
    Adj C.w.g v u := by
  obtain ⟨p, hp, he⟩ := h
  have hb := C.hw.1.1 u p hp
  exact ⟨C.w.g.back u p, he ▸ hb.1, he ▸ hb.2.1⟩

/-- Before agent `i` wakes, its state is the initial state: if `t ≤ C.w.wake i`, then `C.state t i = ⟨C.w.start i, [], false, none⟩` — on its starting node, with empty history, not stopped, and no entry port. -/
theorem GenContext.beforeWake (C : GenContext) (i : Fin C.w.k) {t : ℕ}
    (h : t ≤ C.w.wake i) : C.state t i = ⟨C.w.start i, [], false, none⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (run_succ_of_asleep ax algo3 C.w t i (by omega)).trans (ih (by omega))

/-- One awake step: if `C.w.wake i ≤ t` and agent `i` is not stopped at time `t` (`(C.state t i).stopped = false`), then the state at `t + 1` is `applyAct` applied at the current position and entry, with the history extended by `C.view t i`, and with the action given by the second component of `tr C.w.g.n (C.memory t i) (C.view t i)`. -/
theorem GenContext.awakeStep (C : GenContext) (t : ℕ) (i : Fin C.w.k)
    (hwake : C.w.wake i ≤ t) (hactive : (C.state t i).stopped = false) :
    C.state (t + 1) i =
      applyAct C.w.g (C.state t i).pos (C.state t i).entry
        ((C.state t i).hist ++ [C.view t i])
        (tr C.w.g.n (C.memory t i) (C.view t i)).2 := by
  refine (run_succ_of_awake ax algo3 C.w t i hwake hactive).trans ?_
  congr 1
  change (machine C.w.g.n ((C.state t i).hist ++ [C.view t i])).2 = _
  simp only [machine_snoc, GenContext.memory]

theorem GenContext.memoryStep (C : GenContext) (t : ℕ) (i : Fin C.w.k)
    (hwake : C.w.wake i ≤ t) (hactive : (C.state t i).stopped = false) :
    C.memory (t + 1) i = (tr C.w.g.n (C.memory t i) (C.view t i)).1 := by
  have hh (action : CFAction) :
      (applyAct C.w.g (C.state t i).pos (C.state t i).entry
        ((C.state t i).hist ++ [C.view t i]) action).hist =
        (C.state t i).hist ++ [C.view t i] := by cases action <;> rfl
  unfold GenContext.memory
  rw [C.awakeStep t i hwake hactive, hh, machine_snoc]

theorem GenContext.presence (C : GenContext) (t : ℕ) (i j : Fin C.w.k) (hij : i ≠ j) :
    (C.view t i).presence = true ↔ Adj C.w.g (C.node t i) (C.node t j) := by
  have hother (l : Fin C.w.k) (hl : l ≠ i) : l = j := by
    rcases C.two l with hl' | hl' <;> rcases C.two i with hi | hi <;>
      rcases C.two j with hj | hj <;> simp_all
  change (decide (∃ p : Fin (C.w.g.deg (C.node t i)),
    occOf (C.node t) i (C.w.g.nbr (C.node t i) p) = true) = true) ↔ _
  simp only [occOf, decide_eq_true_eq]
  constructor
  · rintro ⟨p, l, hl, he⟩
    exact ⟨p, p.isLt, he.symm.trans (congrArg (C.node t) (hother l hl))⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨⟨p, hp⟩, j, hij.symm, he.symm⟩

/-- **Y's plan on its parking node** `bn` (next to `an`, a neighbour of `x`, behind port `ap`):
`bn ∉ N[x]`; `cont = none`: `an`, `bn` are consecutive path nodes (the P-travel continues from
`bn`); `cont = some stk`: the back ports of `stk` lead from `bn` to `y` through nodes outside
`N[x]`, in fewer than `n` moves. -/
def YPlan (C : GenContext) (bn an : Fin C.w.g.n) (ap : ℕ) (cont : Option (List (ℕ × ℕ))) :
    Prop :=
  ¬ Adj C.w.g bn C.x ∧ bn ≠ C.x ∧ Adj C.w.g an C.x ∧ ap < C.w.g.deg bn ∧
    C.w.g.nbr bn ap = an ∧
    match cont with
    | none => ∃ i, C.P[i]? = some an ∧ C.P[i + 1]? = some bn
    | some stk => backWalk C.w.g bn stk = C.y ∧ stk.length < C.w.g.n ∧
        ∀ i, i ≤ stk.length →
          (i < stk.length →
            ((stk[i]?.map Prod.snd).getD 0) < C.w.g.deg (backWalk C.w.g bn (stk.take i))) ∧
          ¬ Adj C.w.g (backWalk C.w.g bn (stk.take i)) C.x ∧
          backWalk C.w.g bn (stk.take i) ≠ C.x

/-- X on `x`, not stopped, waiting with the presence bits `p2 p1` of its two last rounds
(`init`, read as `false false`, before its first round). -/
def XWaitM (C : GenContext) (t : ℕ) (p2 p1 : Bool) : Prop :=
  (C.state t C.a).stopped = false ∧ C.node t C.a = C.x ∧
    ((t ≤ C.w.wake C.a ∧ C.memory t C.a = .init ∧ p2 = false ∧ p1 = false) ∨
      (C.w.wake C.a < t ∧ C.memory t C.a = .xWait p2 p1))

/-- **Y has parked**: at the start of round `t1` Y is on `bn` with its oscillation counter `1`
(it was on `an` two rounds before), X has stayed on `x` so far and is still waiting (with
`p2 = true` if it was awake in those two rounds), Y was never on `x`, and with `cont = none` Y
has visited the path up to `an`. -/
def Approached (C : GenContext) (t1 : ℕ) (bn an : Fin C.w.g.n) (ap : ℕ)
    (cont : Option (List (ℕ × ℕ))) : Prop :=
  C.w.wake C.b < t1 ∧ YPlan C bn an ap cont ∧
    (∀ t, t ≤ t1 → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧
    C.node t1 C.b = bn ∧ (C.state t1 C.b).stopped = false ∧ C.memory t1 C.b = .osc 1 ap cont ∧
    (∃ p2, XWaitM C t1 p2 false ∧ (C.w.wake C.a + 2 ≤ t1 → p2 = true)) ∧
    (cont = none → ∀ i j u, C.P[i + 1]? = some bn → C.P[j]? = some u → j ≤ i →
      ∃ t, C.node t C.b = u)

/-! ## Helpers for `gen_approach_far` (hub task 662) -/

theorem ga_bool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem ga_adj_ne (C : GenContext) {u : Fin C.w.g.n} (h : Adj C.w.g u C.x) : u ≠ C.x := by
  intro hu
  obtain ⟨p, hp, he⟩ := h
  rw [hu] at hp he
  exact C.hw.1.2.1 _ p hp he

theorem ga_move (g : CFGraph) (v : Fin g.n) (e : Option ℕ) (h : List View) (p : ℕ)
    (hp : p < g.deg v) :
    applyAct g v e h (.move p) = ⟨g.nbr v p, h, false, some (g.back v p)⟩ := by
  simp [applyAct, CFGraph.after, hp]

/-- The entry port of `E(v)` after a move is a real port of its node. -/
theorem ga_entry_lt (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v)
    (k : ℕ) : ((eWalk g v k).2.1.getD 0) < g.deg (eNode g v k) := by
  cases k with
  | zero => exact (hp.1 v 0 hv).1
  | succ k =>
    have hpt := (tcStep g hp v hv k (tcInv g hp v hv k)).1
    have eN : eNode g v (k + 1) = g.nbr (eNode g v k) (tcA g v k).2 :=
      congrArg Prod.fst (tcSucc g v k)
    rw [eN, tcSucc]
    exact (hp.1 _ _ hpt).1

/-- The level of `E(v)` stays, or goes up by one at a restart from `v`. -/
theorem ga_lstep (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) (k : ℕ) :
    (eDfs g v (k + 1)).L = (eDfs g v k).L ∨
      ((eDfs g v (k + 1)).L = (eDfs g v k).L + 1 ∧
        eWalk g v (k + 1) =
          (g.nbr v 0, some (g.back v 0), ⟨(eDfs g v k).L + 1, [], 0, true⟩)) := by
  have hS := tcSucc g v k
  have eD : eDfs g v (k + 1) = (tcA g v k).1 := congrArg (fun w => w.2.2) hS
  have hA : tcA g v k = dfsNext (eDfs g v k).L (tcCst (eDfs g v k) (eWalk g v k).2.1)
      (if (eDfs g v k).out = true then 0 else (eDfs g v k).p + 1) (g.deg (eNode g v k)) :=
    tcArrive _ _ _
  have hI := tcInv g hp v hv k
  rcases tcNext (eDfs g v k).L (tcCst (eDfs g v k) (eWalk g v k).2.1)
      (if (eDfs g v k).out = true then 0 else (eDfs g v k).p + 1) (g.deg (eNode g v k)) with
    ⟨_, _, h3⟩ | ⟨h2, h3⟩ | ⟨q, b, rest, _, h3⟩
  · left; rw [eD, hA, h3]
  · right
    rw [h2] at hI
    simp only [tcCh] at hI
    refine ⟨by rw [eD, hA, h3], ?_⟩
    rw [hS, hA, h3, hI]
  · left; rw [eD, hA, h3]

/-- After a move out, the DFS stack is shorter than the level. -/
theorem ga_stk_lt (g : CFGraph) (v : Fin g.n) (k : ℕ) (hout : (eDfs g v k).out = true) :
    (eDfs g v k).stk.length < (eDfs g v k).L := by
  cases k with
  | zero => show ([] : List (ℕ × ℕ)).length < 1; simp
  | succ k =>
    have eD : eDfs g v (k + 1) = (tcA g v k).1 := congrArg (fun w => w.2.2) (tcSucc g v k)
    have hA : tcA g v k = dfsNext (eDfs g v k).L (tcCst (eDfs g v k) (eWalk g v k).2.1)
        (if (eDfs g v k).out = true then 0 else (eDfs g v k).p + 1) (g.deg (eNode g v k)) :=
      tcArrive _ _ _
    rcases tcNext (eDfs g v k).L (tcCst (eDfs g v k) (eWalk g v k).2.1)
        (if (eDfs g v k).out = true then 0 else (eDfs g v k).p + 1) (g.deg (eNode g v k)) with
      ⟨hl, _, h3⟩ | ⟨_, h3⟩ | ⟨q, b, rest, _, h3⟩
    · rw [eD, hA, h3]; exact hl
    · rw [eD, hA, h3]; simp
    · rw [eD, hA, h3] at hout; simp at hout

theorem ga_mono (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) (k : ℕ) :
    ∀ j, (eDfs g v k).L ≤ (eDfs g v (k + j)).L
  | 0 => le_rfl
  | j + 1 => by
    have ih := ga_mono g hp v hv k j
    show _ ≤ (eDfs g v (k + j + 1)).L
    rcases ga_lstep g hp v hv (k + j) with h | ⟨h, -⟩ <;> omega

theorem ga_period (g : CFGraph) (v : Fin g.n) {k1 k2 : ℕ} (h : eWalk g v k1 = eWalk g v k2) :
    ∀ j, eWalk g v (k1 + j) = eWalk g v (k2 + j)
  | 0 => h
  | j + 1 => by
    have ih := ga_period g v h j
    show eWalk g v (k1 + j + 1) = eWalk g v (k2 + j + 1)
    rw [tcSucc, tcSucc]
    unfold tcA eNode eDfs
    rw [ih]

/-- Before the start of level `m + 2`, the level of `E(v)` is at most `m + 1`. -/
theorem ga_Lbound (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) (m k : ℕ)
    (hk : k < tcTau g v (m + 1)) : (eDfs g v k).L ≤ m + 1 := by
  classical
  have hLev : ∀ m', (eDfs g v (tcTau g v m')).L = m' + 1 := by
    intro m'
    have h := (tcLevels g hp v hv m').1
    unfold tcS at h
    unfold eDfs; rw [h]
  by_contra hcon
  have hex : ∃ k', m + 2 ≤ (eDfs g v k').L := ⟨k, by omega⟩
  have hle : Nat.find hex ≤ k := Nat.find_min' hex (by omega)
  have hspec := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    rcases h0 : Nat.find hex with _ | j
    · rw [h0] at hspec
      have : (eDfs g v 0).L = 1 := rfl
      omega
    · exact ⟨j, rfl⟩
  have hjL : (eDfs g v j).L ≤ m + 1 := by
    have := Nat.find_min hex (show j < Nat.find hex by omega)
    omega
  rw [hj] at hspec
  have hW : eWalk g v (j + 1) = eWalk g v (tcTau g v (m + 1)) := by
    rcases ga_lstep g hp v hv j with h | ⟨h, hw⟩
    · omega
    · have hL : (eDfs g v j).L = m + 1 := by omega
      have h2 := (tcLevels g hp v hv (m + 1)).1
      unfold tcS at h2
      rw [hw, h2, hL]
  have hjT : j + 1 < tcTau g v (m + 1) := by omega
  have key : ∀ t, j + 1 ≤ t → (eDfs g v t).L ≤ m + 2 := by
    intro t
    refine Nat.strong_induction_on t ?_
    intro t ih ht
    by_cases htT : t ≤ tcTau g v (m + 1)
    · have := ga_mono g hp v hv t (tcTau g v (m + 1) - t)
      rw [Nat.add_sub_cancel' htT, hLev] at this
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, t = tcTau g v (m + 1) + i := ⟨t - tcTau g v (m + 1), by omega⟩
      have hp' := ga_period g v hW i
      have he : eDfs g v (tcTau g v (m + 1) + i) = eDfs g v (j + 1 + i) := by
        unfold eDfs; rw [hp']
      rw [he]
      exact ih _ (by omega) (by omega)
  have h3 := key (tcTau g v (m + 2))
    (by have := tcTau_mono g v (show m + 1 ≤ m + 2 by omega); omega)
  rw [hLev] at h3
  omega

/-- The first neighbour of `x` that `E(v)` enters is entered before level `m + 2`, with
`m + 1 < n` (a shortest path from `v` to a neighbour of `x`). -/
theorem ga_level (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (v x : Fin g.n) (hna : ¬ Adj g v x) (K : ℕ)
    (hK : ∀ j, j < K → ¬ Adj g (eNode g v j) x) :
    ∃ m, K < tcTau g v (m + 1) ∧ m + 1 < g.n := by
  classical
  have hv := tcDeg_pos g hc hn v
  have hx := tcDeg_pos g hc hn x
  have hb := hp.1 x 0 hx
  have hux : Adj g (g.nbr x 0) x := ⟨g.back x 0, hb.1, hb.2.1⟩
  have huv : g.nbr x 0 ≠ v := fun h => hna (h ▸ hux)
  have hG := tcConnected g hp hc hn
  obtain ⟨m, hm⟩ : ∃ m, g.toSimpleGraph.dist v (g.nbr x 0) = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (fun h => huv ((hG.dist_eq_zero_iff.mp h).symm))
  obtain ⟨w, e', hl, hw⟩ := tcReach_dist g hp hc hn v (g.nbr x 0)
  rw [hm] at hl
  cases w with
  | nil => simp at hl
  | cons p ps =>
    obtain ⟨-, -, hV⟩ := tcLevel g hp v hv m _ (tcLevels g hp v hv m).1
    obtain ⟨t, -, ht2, ht3⟩ := hV p ps _ e' (by simp only [List.length_cons] at hl; omega) hw
    have hKt : K ≤ t := by
      by_contra hlt
      exact hK t (by omega) (by rw [ht3]; exact hux)
    refine ⟨m, by rw [tcTau_succ]; omega, ?_⟩
    obtain ⟨P, hP, hPl⟩ := (hG.preconnected v (g.nbr x 0)).exists_path_of_dist
    have := hP.length_lt
    simp only [Fintype.card_fin] at this
    omega

/-- X during Y's approach: on `x`, its presence bits true only after Y's round on `an`. -/
abbrev GaX (C : GenContext) (K t : ℕ) : Prop :=
  C.node t C.a = C.x ∧ (C.state t C.a).stopped = false ∧
    ((t ≤ C.w.wake C.a ∧ C.memory t C.a = .init) ∨
     (C.w.wake C.a < t ∧ C.memory t C.a =
        .xWait (decide (t = C.w.wake C.b + 3 + K ∧ C.w.wake C.a + 2 ≤ t))
          (decide (t = C.w.wake C.b + 2 + K))))

/-- Y during its approach: asleep on `y`, running `E(y)`, or back on `eParent`. -/
abbrev GaY (C : GenContext) (K t : ℕ) : Prop :=
  (t ≤ C.w.wake C.b ∧ C.state t C.b = ⟨C.y, [], false, none⟩) ∨
  (∃ k, k ≤ K ∧ t = C.w.wake C.b + 1 + k ∧ C.node t C.b = eNode C.w.g C.y k ∧
    (C.state t C.b).stopped = false ∧ (C.state t C.b).entry = (eWalk C.w.g C.y k).2.1 ∧
    C.memory t C.b = .yE (eDfs C.w.g C.y k)) ∨
  (C.w.wake C.b + 2 + K ≤ t ∧ C.node t C.b = eParent C.w.g C.y K ∧
    (C.state t C.b).stopped = false ∧
    C.memory t C.b = .osc (t - (C.w.wake C.b + 2 + K)) (eDfs C.w.g C.y K).p
      (some (eDfs C.w.g C.y K).stk))

theorem ga_yadj (C : GenContext) (hna : ¬ Adj C.w.g C.y C.x) {K t : ℕ}
    (hK : ∀ j, j < K → ¬ Adj C.w.g (eNode C.w.g C.y j) C.x ∧ eNode C.w.g C.y j ≠ C.x)
    (hKa : Adj C.w.g (eNode C.w.g C.y K) C.x) (hbn : ¬ Adj C.w.g (eParent C.w.g C.y K) C.x)
    (hbx : eParent C.w.g C.y K ≠ C.x) (hY : GaY C K t) :
    (Adj C.w.g (C.node t C.b) C.x ↔ t = C.w.wake C.b + 1 + K) ∧ C.node t C.b ≠ C.x := by
  rcases hY with ⟨h1, h2⟩ | ⟨k, hk, ht, hn, -⟩ | ⟨h1, hn, -⟩
  · have hy : C.node t C.b = C.y := congrArg AState.pos h2
    rw [hy]
    exact ⟨⟨fun h => absurd h hna, fun h => by omega⟩, C.x_ne_y.symm⟩
  · rw [hn]
    rcases Nat.lt_or_ge k K with hlt | hge
    · exact ⟨⟨fun h => absurd h (hK k hlt).1, fun h => by omega⟩, (hK k hlt).2⟩
    · have hkK : k = K := by omega
      rw [hkK]
      exact ⟨⟨fun _ => by omega, fun _ => hKa⟩, ga_adj_ne C hKa⟩
  · rw [hn]
    exact ⟨⟨fun h => absurd h hbn, fun h => by omega⟩, hbx⟩

/-- X waiting (or on its first view) on `x`, no trigger: it stays and shifts its bits. -/
theorem ga_xstep (C : GenContext) {t : ℕ} {p1 : Bool} (hw : C.w.wake C.a ≤ t)
    (hs : (C.state t C.a).stopped = false) (hx : C.node t C.a = C.x)
    (hm : (C.memory t C.a = .init ∧ p1 = false) ∨ C.memory t C.a = .xWait false p1) :
    C.node (t + 1) C.a = C.x ∧ (C.state (t + 1) C.a).stopped = false ∧
      C.memory (t + 1) C.a = .xWait p1 (C.view t C.a).presence := by
  have hxP : C.x ∉ C.P := C.placement.x_notin
  have hpeb : ¬ ((C.view t C.a).pebble = 1 ∨ (C.view t C.a).pebble = 2) := by
    change ¬ (C.peb (C.node t C.a) = 1 ∨ C.peb (C.node t C.a) = 2)
    rw [hx]; exact fun h => hxP ((C.placement.col C.x).mp h)
  have hdeg : ¬ ((C.view t C.a).deg + 1 = C.w.g.n) := by
    change ¬ (C.w.g.deg (C.node t C.a) + 1 = C.w.g.n)
    rw [hx]; exact C.placement.degx
  have htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) =
      (.xWait p1 (C.view t C.a).presence, .stay) := by
    rcases hm with ⟨hm, rfl⟩ | hm
    · rw [hm]
      show (if _ then _ else _) = _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpeb), ite_eq_right_of_eq_false _ _ (eq_false hdeg)]
      simp [xWaitStep]
    · rw [hm]
      show xWaitStep false p1 _ = _
      simp [xWaitStep]
  have hst := C.awakeStep t C.a hw hs
  have hmem := C.memoryStep t C.a hw hs
  rw [htr] at hst hmem
  exact ⟨(congrArg AState.pos hst).trans hx, congrArg AState.stopped hst, hmem⟩

theorem ga_ystart (C : GenContext) (hna : ¬ Adj C.w.g C.y C.x) {t : ℕ}
    (hw : C.w.wake C.b ≤ t) (hs : C.state t C.b = ⟨C.y, [], false, none⟩)
    (hx : C.node t C.a = C.x) :
    C.node (t + 1) C.b = eNode C.w.g C.y 0 ∧ (C.state (t + 1) C.b).stopped = false ∧
      (C.state (t + 1) C.b).entry = (eWalk C.w.g C.y 0).2.1 ∧
      C.memory (t + 1) C.b = .yE (eDfs C.w.g C.y 0) := by
  have hy : C.node t C.b = C.y := congrArg AState.pos hs
  have hm : C.memory t C.b = .init := by unfold GenContext.memory; rw [hs]; rfl
  have hyP : C.y ∈ C.P := List.mem_of_mem_head? C.placement.head
  have hpeb : (C.view t C.b).pebble = 1 ∨ (C.view t C.b).pebble = 2 := by
    change C.peb (C.node t C.b) = 1 ∨ C.peb (C.node t C.b) = 2
    rw [hy]; exact (C.placement.col C.y).mpr hyP
  have hdeg : ¬ ((C.view t C.b).deg + 1 = C.w.g.n) := by
    change ¬ (C.w.g.deg (C.node t C.b) + 1 = C.w.g.n)
    rw [hy]; exact C.placement.degy
  have hpr : ¬ ((C.view t C.b).presence = true) := by
    rw [C.presence t C.b C.a C.hab.symm, hy, hx]; exact hna
  have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) =
      (.yE ⟨1, [], 0, true⟩, .move 0) := by
    rw [hm]
    show (if _ then _ else _) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpeb), ite_eq_right_of_eq_false _ _ (eq_false hdeg), ite_eq_right_of_eq_false _ _ (eq_false hpr)]
  have hs0 : (C.state t C.b).stopped = false := by rw [hs]
  have hst := C.awakeStep t C.b hw hs0
  have hmem := C.memoryStep t C.b hw hs0
  rw [htr] at hst hmem
  have hv0 : 0 < C.w.g.deg C.y := tcDeg_pos C.w.g C.hw.2.1 C.hw.2.2.2.1.2 C.y
  have hpos : (C.state t C.b).pos = C.y := congrArg AState.pos hs
  rw [hpos, ga_move _ _ _ _ _ hv0] at hst
  exact ⟨congrArg AState.pos hst, congrArg AState.stopped hst, congrArg AState.entry hst, hmem⟩

theorem ga_ywalk (C : GenContext) {t k : ℕ} (hw : C.w.wake C.b ≤ t)
    (hn : C.node t C.b = eNode C.w.g C.y k) (hs : (C.state t C.b).stopped = false)
    (he : (C.state t C.b).entry = (eWalk C.w.g C.y k).2.1)
    (hm : C.memory t C.b = .yE (eDfs C.w.g C.y k))
    (hx : C.node t C.a = C.x) (hadj : ¬ Adj C.w.g (eNode C.w.g C.y k) C.x) :
    C.node (t + 1) C.b = eNode C.w.g C.y (k + 1) ∧ (C.state (t + 1) C.b).stopped = false ∧
      (C.state (t + 1) C.b).entry = (eWalk C.w.g C.y (k + 1)).2.1 ∧
      C.memory (t + 1) C.b = .yE (eDfs C.w.g C.y (k + 1)) := by
  have hpr : ¬ (C.view t C.b).presence = true := by
    rw [C.presence t C.b C.a C.hab.symm, hn, hx]; exact hadj
  have hc : ¬ ((eDfs C.w.g C.y k).out = true ∧ (C.view t C.b).presence = true) :=
    fun h => hpr h.2
  have hdeg : (C.view t C.b).deg = C.w.g.deg (eNode C.w.g C.y k) := by
    change C.w.g.deg (C.node t C.b) = _; rw [hn]
  have hent : (C.view t C.b).entry = (eWalk C.w.g C.y k).2.1 := he
  have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) =
      (.yE (tcA C.w.g C.y k).1, .move (tcA C.w.g C.y k).2) := by
    rw [hm]
    show (if (eDfs C.w.g C.y k).out = true ∧ (C.view t C.b).presence = true then _ else _) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    unfold tcA
    rw [hdeg, hent]
  have hv := tcDeg_pos C.w.g C.hw.2.1 C.hw.2.2.2.1.2 C.y
  have hpt : (tcA C.w.g C.y k).2 < C.w.g.deg (eNode C.w.g C.y k) :=
    (tcStep C.w.g C.hw.1 C.y hv k (tcInv C.w.g C.hw.1 C.y hv k)).1
  have hpos : (C.state t C.b).pos = eNode C.w.g C.y k := hn
  have hst := C.awakeStep t C.b hw hs
  have hmem := C.memoryStep t C.b hw hs
  rw [htr] at hst hmem
  rw [hpos, ga_move _ _ _ _ _ hpt] at hst
  have hS := tcSucc C.w.g C.y k
  refine ⟨?_, congrArg AState.stopped hst, ?_, ?_⟩
  · exact (congrArg AState.pos hst).trans (congrArg Prod.fst hS).symm
  · exact (congrArg AState.entry hst).trans (congrArg (fun w => w.2.1) hS).symm
  · rw [hmem]; exact congrArg Mem.yE (congrArg (fun w => w.2.2) hS).symm

theorem ga_yhit (C : GenContext) {t K : ℕ} (hw : C.w.wake C.b ≤ t)
    (hn : C.node t C.b = eNode C.w.g C.y K) (hs : (C.state t C.b).stopped = false)
    (he : (C.state t C.b).entry = (eWalk C.w.g C.y K).2.1)
    (hm : C.memory t C.b = .yE (eDfs C.w.g C.y K))
    (hx : C.node t C.a = C.x) (hadj : Adj C.w.g (eNode C.w.g C.y K) C.x)
    (hout : (eDfs C.w.g C.y K).out = true) :
    C.node (t + 1) C.b = eParent C.w.g C.y K ∧ (C.state (t + 1) C.b).stopped = false ∧
      C.memory (t + 1) C.b = .osc 0 (eDfs C.w.g C.y K).p (some (eDfs C.w.g C.y K).stk) := by
  have hpr : (C.view t C.b).presence = true := by
    rw [C.presence t C.b C.a C.hab.symm, hn, hx]; exact hadj
  have hc : (eDfs C.w.g C.y K).out = true ∧ (C.view t C.b).presence = true := ⟨hout, hpr⟩
  have hent : (C.view t C.b).entry = (eWalk C.w.g C.y K).2.1 := he
  have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) =
      (.osc 0 (eDfs C.w.g C.y K).p (some (eDfs C.w.g C.y K).stk),
        .move ((eWalk C.w.g C.y K).2.1.getD 0)) := by
    rw [hm]
    show (if (eDfs C.w.g C.y K).out = true ∧ (C.view t C.b).presence = true then _ else _) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hent]
  have hv := tcDeg_pos C.w.g C.hw.2.1 C.hw.2.2.2.1.2 C.y
  have hlt := ga_entry_lt C.w.g C.hw.1 C.y hv K
  have hpos : (C.state t C.b).pos = eNode C.w.g C.y K := hn
  have hst := C.awakeStep t C.b hw hs
  have hmem := C.memoryStep t C.b hw hs
  rw [htr] at hst hmem
  rw [hpos, ga_move _ _ _ _ _ hlt] at hst
  exact ⟨congrArg AState.pos hst, congrArg AState.stopped hst, hmem⟩

theorem ga_yosc (C : GenContext) {t c ap : ℕ} {cont : Option (List (ℕ × ℕ))}
    {bn : Fin C.w.g.n} (hw : C.w.wake C.b ≤ t) (hn : C.node t C.b = bn)
    (hs : (C.state t C.b).stopped = false) (hm : C.memory t C.b = .osc c ap cont)
    (hx : C.node t C.a = C.x) (hadj : ¬ Adj C.w.g bn C.x) (hc : c + 1 < 4 * C.w.g.n) :
    C.node (t + 1) C.b = bn ∧ (C.state (t + 1) C.b).stopped = false ∧
      C.memory (t + 1) C.b = .osc (c + 1) ap cont := by
  have hpr : ¬ (C.view t C.b).presence = true := by
    rw [C.presence t C.b C.a C.hab.symm, hn, hx]; exact hadj
  have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) = (.osc (c + 1) ap cont, .stay) := by
    rw [hm]
    show oscStep C.w.g.n c ap cont (C.view t C.b) = _
    unfold oscStep
    rw [ite_eq_right_of_eq_false _ _ (eq_false hpr), ite_eq_left_of_eq_true _ _ (eq_true hc)]
  have hst := C.awakeStep t C.b hw hs
  have hmem := C.memoryStep t C.b hw hs
  rw [htr] at hst hmem
  exact ⟨(congrArg AState.pos hst).trans hn, congrArg AState.stopped hst, hmem⟩

/-- The run up to Y's parking round `wake b + 3 + K`. -/
theorem ga_run (C : GenContext) (hna : ¬ Adj C.w.g C.y C.x) {K : ℕ}
    (hK : ∀ j, j < K → ¬ Adj C.w.g (eNode C.w.g C.y j) C.x ∧ eNode C.w.g C.y j ≠ C.x)
    (hKa : Adj C.w.g (eNode C.w.g C.y K) C.x) (hKo : (eDfs C.w.g C.y K).out = true)
    (hbn : ¬ Adj C.w.g (eParent C.w.g C.y K) C.x) (hbx : eParent C.w.g C.y K ≠ C.x) :
    ∀ t, t ≤ C.w.wake C.b + 3 + K → GaX C K t ∧ GaY C K t := by
  intro t
  induction t with
  | zero =>
    intro _
    have hsa := C.beforeWake C.a (Nat.zero_le _)
    have hsb := C.beforeWake C.b (Nat.zero_le _)
    refine ⟨⟨congrArg AState.pos hsa, congrArg AState.stopped hsa,
      Or.inl ⟨Nat.zero_le _, ?_⟩⟩, Or.inl ⟨Nat.zero_le _, hsb⟩⟩
    unfold GenContext.memory; rw [hsa]; rfl
  | succ t ih =>
    intro hT
    obtain ⟨hX, hY⟩ := ih (by omega)
    obtain ⟨hYa, -⟩ := ga_yadj C hna hK hKa hbn hbx hY
    obtain ⟨hxn, hxs, hxm⟩ := hX
    have hpx : (C.view t C.a).presence = true ↔ t = C.w.wake C.b + 1 + K := by
      rw [C.presence t C.a C.b C.hab, hxn]
      exact ⟨fun h => hYa.mp (C.adj_symm h), fun h => C.adj_symm (hYa.mpr h)⟩
    constructor
    · by_cases hwa : t < C.w.wake C.a
      · have hsa := C.beforeWake C.a (show t + 1 ≤ C.w.wake C.a by omega)
        refine ⟨congrArg AState.pos hsa, congrArg AState.stopped hsa, Or.inl ⟨by omega, ?_⟩⟩
        unfold GenContext.memory; rw [hsa]; rfl
      · have hw : C.w.wake C.a ≤ t := by omega
        rcases hxm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨r1, r2, r3⟩ := ga_xstep C (p1 := false) hw hxs hxn (Or.inl ⟨h2, rfl⟩)
          refine ⟨r1, r2, Or.inr ⟨by omega, ?_⟩⟩
          rw [r3]
          congr 1
          · exact (decide_eq_false (by omega)).symm
          · exact ga_bool (by
              rw [hpx]; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega)
        · have h0 : decide (t = C.w.wake C.b + 3 + K ∧ C.w.wake C.a + 2 ≤ t) = false :=
            decide_eq_false (by omega)
          rw [h0] at h2
          obtain ⟨r1, r2, r3⟩ := ga_xstep C hw hxs hxn (Or.inr h2)
          refine ⟨r1, r2, Or.inr ⟨by omega, ?_⟩⟩
          rw [r3]
          congr 1
          · exact ga_bool (by simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega)
          · exact ga_bool (by
              rw [hpx]; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega)
    · rcases hY with ⟨h1, h2⟩ | ⟨k, hk, ht, hn, hs, he, hm⟩ | ⟨h1, hn, hs, hm⟩
      · by_cases hts : t < C.w.wake C.b
        · exact Or.inl ⟨by omega, C.beforeWake C.b (by omega)⟩
        · obtain ⟨r1, r2, r3, r4⟩ := ga_ystart C hna (by omega) h2 hxn
          exact Or.inr (Or.inl ⟨0, Nat.zero_le _, by omega, r1, r2, r3, r4⟩)
      · rcases Nat.lt_or_ge k K with hlt | hge
        · obtain ⟨r1, r2, r3, r4⟩ := ga_ywalk C (by omega) hn hs he hm hxn (hK k hlt).1
          exact Or.inr (Or.inl ⟨k + 1, by omega, by omega, r1, r2, r3, r4⟩)
        · have hkK : k = K := by omega
          rw [hkK] at hn he hm
          obtain ⟨r1, r2, r3⟩ := ga_yhit C (by omega) hn hs he hm hxn hKa hKo
          refine Or.inr (Or.inr ⟨by omega, r1, r2, ?_⟩)
          rw [r3, show t + 1 - (C.w.wake C.b + 2 + K) = 0 by omega]
      · have hc : t - (C.w.wake C.b + 2 + K) = 0 := by omega
        rw [hc] at hm
        obtain ⟨r1, r2, r3⟩ := ga_yosc C (by omega) hn hs hm hxn hbn
          (by have := C.hw.2.2.2.1.2; omega)
        refine Or.inr (Or.inr ⟨by omega, r1, r2, ?_⟩)
        rw [r3, show t + 1 - (C.w.wake C.b + 2 + K) = 0 + 1 by omega]

/-- **Approach, `y` not next to `x`**: Y runs `E(y)` (`eWalk_hit`) to the first node `an` next
to `x`, goes back to `bn = eParent` and parks; its plan retraces the DFS stack
(`eWalk_stack`). -/
theorem gen_approach_far (C : GenContext) (hna : ¬ Adj C.w.g C.y C.x) :
    ∃ t1 bn an ap cont, t1 ≤ C.w.wake C.b + 16 * dd C.w.g + 4 ∧
      Approached C t1 bn an ap cont := by
  have hp := C.hw.1
  have hc := C.hw.2.1
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hv := tcDeg_pos C.w.g hc hn C.y
  have hyx : C.y ≠ C.x := C.x_ne_y.symm
  obtain ⟨K, hKle, hKo, hKa, hK⟩ := eWalk_hit C.w.g hp hc hn C.y C.x hyx hna
  obtain ⟨hpd, hnb, hbw, hst⟩ := eWalk_stack C.w.g hp hc hn C.y K hKo
  have hall : ∀ i, i ≤ (eDfs C.w.g C.y K).stk.length →
      (i < (eDfs C.w.g C.y K).stk.length →
        (((eDfs C.w.g C.y K).stk[i]?.map Prod.snd).getD 0) < C.w.g.deg
          (backWalk C.w.g (eParent C.w.g C.y K) ((eDfs C.w.g C.y K).stk.take i))) ∧
      ¬ Adj C.w.g (backWalk C.w.g (eParent C.w.g C.y K) ((eDfs C.w.g C.y K).stk.take i)) C.x ∧
      backWalk C.w.g (eParent C.w.g C.y K) ((eDfs C.w.g C.y K).stk.take i) ≠ C.x := by
    intro i hi
    by_cases hlt : i < (eDfs C.w.g C.y K).stk.length
    · obtain ⟨h1, h2⟩ := hst i hlt
      refine ⟨fun _ => h1, ?_⟩
      rcases h2 with h | ⟨j, hj, hje⟩
      · rw [h]; exact ⟨hna, hyx⟩
      · rw [← hje]; exact hK j hj
    · have htk : (eDfs C.w.g C.y K).stk.take i = (eDfs C.w.g C.y K).stk :=
        List.take_of_length_le (by omega)
      rw [htk, hbw]
      exact ⟨fun h => absurd h hlt, hna, hyx⟩
  have hbnA : ¬ Adj C.w.g (eParent C.w.g C.y K) C.x := (hall 0 (Nat.zero_le _)).2.1
  have hbnX : eParent C.w.g C.y K ≠ C.x := (hall 0 (Nat.zero_le _)).2.2
  obtain ⟨m, hmK, hmn⟩ := ga_level C.w.g hp hc hn C.y C.x hna K (fun j hj => (hK j hj).1)
  have hlen : (eDfs C.w.g C.y K).stk.length < C.w.g.n := by
    have h1 := ga_stk_lt C.w.g C.y K hKo
    have h2 := ga_Lbound C.w.g hp C.y hv m K hmK
    omega
  have hrun := ga_run C hna hK hKa hKo hbnA hbnX
  obtain ⟨⟨hxn, hxs, hxm⟩, hY⟩ := hrun (C.w.wake C.b + 3 + K) le_rfl
  have hYT : C.node (C.w.wake C.b + 3 + K) C.b = eParent C.w.g C.y K ∧
      (C.state (C.w.wake C.b + 3 + K) C.b).stopped = false ∧
      C.memory (C.w.wake C.b + 3 + K) C.b =
        .osc 1 (eDfs C.w.g C.y K).p (some (eDfs C.w.g C.y K).stk) := by
    rcases hY with ⟨h1, -⟩ | ⟨k, hk, ht, -⟩ | ⟨-, h2, h3, h4⟩
    · omega
    · omega
    · refine ⟨h2, h3, ?_⟩
      rw [h4, show C.w.wake C.b + 3 + K - (C.w.wake C.b + 2 + K) = 1 by omega]
  have hplan : YPlan C (eParent C.w.g C.y K) (eNode C.w.g C.y K) (eDfs C.w.g C.y K).p
      (some (eDfs C.w.g C.y K).stk) :=
    ⟨hbnA, hbnX, hKa, hpd, hnb, hbw, hlen, hall⟩
  refine ⟨C.w.wake C.b + 3 + K, eParent C.w.g C.y K, eNode C.w.g C.y K, (eDfs C.w.g C.y K).p,
    some (eDfs C.w.g C.y K).stk, by omega, by omega, hplan, ?_, hYT.1, hYT.2.1, hYT.2.2, ?_, ?_⟩
  · intro t ht
    obtain ⟨hX, hY'⟩ := hrun t ht
    exact ⟨hX.1, (ga_yadj C hna hK hKa hbnA hbnX hY').2⟩
  · rcases hxm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, ⟨hxs, hxn, Or.inl ⟨h1, h2, rfl, rfl⟩⟩, fun h => absurd h (by omega)⟩
    · refine ⟨decide (C.w.wake C.b + 3 + K = C.w.wake C.b + 3 + K ∧
        C.w.wake C.a + 2 ≤ C.w.wake C.b + 3 + K), ⟨hxs, hxn, Or.inr ⟨h1, ?_⟩⟩,
        fun h => decide_eq_true ⟨rfl, h⟩⟩
      rw [h2, show decide (C.w.wake C.b + 3 + K = C.w.wake C.b + 2 + K) = false from
        decide_eq_false (by omega)]
  · intro h; cases h

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenApproach
