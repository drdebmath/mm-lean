module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourAlgo

@[expose] public section

/-!
# The three-colour star scan

Das2025Collisionfree §2.2, Theorem 2.2 (p. 28). The scan adapts the full-degree
case to the machine `tr`: probe and return, skipping the start node of X.

| source | Lean name | status |
|---|---|---|
| Star scan in the protocol of #494 | `star_scan` | PROVED (hub task 658; lemma of the run of `algo3`, star case, arbitrary wake rounds) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarScan

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo

/-- The instance and pebble placement for the star case. -/
structure StarContext where
  w : CFInstance
  hw : WellFormed ax w
  a : Fin w.k
  b : Fin w.k
  hab : a ≠ b
  iq : ℕ
  placement : StarOk w.g (pebbles algo3 w) (w.start a) (w.start b) iq

/-- The start node of the first designated agent `C.a` in `C.w`, i.e. `C.w.start C.a`. -/
abbrev StarContext.x (C : StarContext) : Fin C.w.g.n := C.w.start C.a
/-- The start node of the second designated agent `C.b` in `C.w`, i.e. `C.w.start C.b`. -/
abbrev StarContext.y (C : StarContext) : Fin C.w.g.n := C.w.start C.b
/-- The pebble assignment for the context: `pebbles algo3 C.w`, sending each node of `C.w.g` to its pebble value. -/
noncomputable abbrev StarContext.peb (C : StarContext) : Fin C.w.g.n → ℕ := pebbles algo3 C.w
/-- The run of `algo3` under the schedule `ax` on `C.w`: `C.state t i` is the state of agent `i` in round `t`. -/
noncomputable abbrev StarContext.state (C : StarContext) := run ax algo3 C.w
/-- The node occupied by an agent in the run: `C.node t i` is the position of agent `i` in round `t` of `algo3` under `ax` on `C.w`. -/
noncomputable abbrev StarContext.node (C : StarContext) := pos ax algo3 C.w
/-- The port at `C.y` for scan index `i`: `scanPort (C.peb C.y) (C.w.g.deg C.y) i`, which reverses the index order when `C.peb C.y = 2`. The definition itself carries no bound on `i`; see `StarContext.port_lt` for indices below `C.w.g.deg C.y`. -/
noncomputable abbrev StarContext.port (C : StarContext) (i : ℕ) : ℕ :=
  scanPort (C.peb C.y) (C.w.g.deg C.y) i
/-- The neighbour of `C.y` reached through `C.port i`, i.e. `C.w.g.nbr C.y (C.port i)` for scan index `i`. -/
noncomputable abbrev StarContext.neighbour (C : StarContext) (i : ℕ) : Fin C.w.g.n :=
  C.w.g.nbr C.y (C.port i)

/-- The memory of agent `i` in round `t`: the first component of `machine C.w.g.n` applied to the history `(C.state t i).hist` of that agent's state. -/
noncomputable def StarContext.memory (C : StarContext) (t : ℕ) (i : Fin C.w.k) : Mem :=
  (machine C.w.g.n (C.state t i).hist).1

/-- The view of agent `i` in round `t`: `viewAt ax algo3 C.w (C.node t) i (C.state t i).entry`, using the positions `C.node t`, the agent `i` and its entry port `(C.state t i).entry`. -/
noncomputable def StarContext.view (C : StarContext) (t : ℕ) (i : Fin C.w.k) : View :=
  viewAt ax algo3 C.w (C.node t) i (C.state t i).entry

/-- In a team of two, the two distinct designated agents exhaust the team. -/
theorem StarContext.two (C : StarContext) (i : Fin C.w.k) : i = C.a ∨ i = C.b := by
  have hk : C.w.k = 2 := C.hw.2.2.2.1.1
  have hi := i.isLt
  have ha := C.a.isLt
  have hb := C.b.isLt
  have hab : C.a.val ≠ C.b.val := fun h => C.hab (Fin.ext h)
  by_cases h : i.val = C.a.val
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

/-- The two start nodes are distinct: `C.x ≠ C.y`. This uses `C.hab : C.a ≠ C.b` together with the well-formedness hypothesis `C.hw`, which identifies the starts of distinct agents. -/
theorem StarContext.x_ne_y (C : StarContext) : C.x ≠ C.y :=
  fun h => C.hab (C.hw.2.2.1 h)

/-- A scan index below the degree of `C.y` gives a port below that degree. Under the hypothesis `hi : i < C.w.g.deg C.y`, the conclusion is `C.port i < C.w.g.deg C.y`, where `C.port i` is `scanPort (C.peb C.y) (C.w.g.deg C.y) i`. -/
theorem StarContext.port_lt (C : StarContext) {i : ℕ} (hi : i < C.w.g.deg C.y) :
    C.port i < C.w.g.deg C.y := by
  change scanPort (C.peb C.y) (C.w.g.deg C.y) i < C.w.g.deg C.y
  unfold scanPort
  split <;> omega

/-- Scan indices below the degree of `C.y` are recovered from their ports. Under `hi : i < C.w.g.deg C.y`, `hj : j < C.w.g.deg C.y` and `he : C.port i = C.port j`, the conclusion is `i = j`; the bound hypotheses are needed because `C.port` is only used for indices in this range. -/
theorem StarContext.port_injective (C : StarContext) {i j : ℕ}
    (hi : i < C.w.g.deg C.y) (hj : j < C.w.g.deg C.y) (he : C.port i = C.port j) :
    i = j := by
  change scanPort (C.peb C.y) (C.w.g.deg C.y) i =
    scanPort (C.peb C.y) (C.w.g.deg C.y) j at he
  by_cases hc : C.peb C.y = 2 <;> simp only [scanPort, hc, ite_true, ite_false] at he <;> omega

/-- A scan index below the degree of `C.y` whose index is not the skipped index `C.iq` reaches a neighbour other than `C.x`: under `hi : i < C.w.g.deg C.y` and `hskip : i ≠ C.iq`, the conclusion is `C.neighbour i ≠ C.x`. The skipped index `C.iq` is the scan index of `C.x` by `C.placement.iq_x`, and `C.port` is injective on indices below the degree of `C.y`. -/
theorem StarContext.scan_ne_x (C : StarContext) {i : ℕ} (hi : i < C.w.g.deg C.y)
    (hskip : i ≠ C.iq) : C.neighbour i ≠ C.x := by
  intro h
  have he := C.hw.1.2.2 C.y (C.port i) (C.port C.iq) (C.port_lt hi)
    (C.port_lt C.placement.iq_lt) (h.trans C.placement.iq_x.symm)
  exact hskip (C.port_injective hi C.placement.iq_lt he)

/-- Before agent `i` wakes, its state is the initial state. Under `h : t ≤ C.w.wake i`, the state in round `t` is `⟨C.w.start i, [], false, none⟩`: the agent is at its start node, with empty history, not stopped, and no entry port. -/
theorem StarContext.beforeWake (C : StarContext) (i : Fin C.w.k) {t : ℕ}
    (h : t ≤ C.w.wake i) : C.state t i = ⟨C.w.start i, [], false, none⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (run_succ_of_asleep ax algo3 C.w t i (by omega)).trans (ih (by omega))

/-- One step of an awake, unstopped agent. Under `hwake : C.w.wake i ≤ t` and `hactive : (C.state t i).stopped = false`, the state in round `t + 1` is obtained by `applyAct` at the current position and entry port, appending the current view `C.view t i` to the history, and taking the action, the second component of `tr C.w.g.n (C.memory t i) (C.view t i)`. -/
theorem StarContext.awakeStep (C : StarContext) (t : ℕ) (i : Fin C.w.k)
    (hwake : C.w.wake i ≤ t) (hactive : (C.state t i).stopped = false) :
    C.state (t + 1) i =
      applyAct C.w.g (C.state t i).pos (C.state t i).entry
        ((C.state t i).hist ++ [C.view t i])
        (tr C.w.g.n (C.memory t i) (C.view t i)).2 := by
  refine (run_succ_of_awake ax algo3 C.w t i hwake hactive).trans ?_
  congr 1
  change (machine C.w.g.n ((C.state t i).hist ++ [C.view t i])).2 = _
  simp only [machine_snoc, StarContext.memory]

/-- The memory update for an awake, unstopped agent. Under `hwake : C.w.wake i ≤ t` and `hactive : (C.state t i).stopped = false`, the memory in round `t + 1` is the first component of `tr C.w.g.n (C.memory t i) (C.view t i)`, i.e. the transition of the current memory `C.memory t i` on the current view `C.view t i`. -/
theorem StarContext.memoryStep (C : StarContext) (t : ℕ) (i : Fin C.w.k)
    (hwake : C.w.wake i ≤ t) (hactive : (C.state t i).stopped = false) :
    C.memory (t + 1) i = (tr C.w.g.n (C.memory t i) (C.view t i)).1 := by
  have hh (action : CFAction) :
      (applyAct C.w.g (C.state t i).pos (C.state t i).entry
        ((C.state t i).hist ++ [C.view t i]) action).hist =
        (C.state t i).hist ++ [C.view t i] := by cases action <;> rfl
  unfold StarContext.memory
  rw [C.awakeStep t i hwake hactive, hh, machine_snoc]

/-- The presence flag in agent `i`'s view in round `t` records adjacency to the other agent. Under `hij : i ≠ j`, `(C.view t i).presence = true` if and only if `C.node t i` and `C.node t j` are adjacent in `C.w.g`; in the two-agent team this is the only other agent. -/
theorem StarContext.presence (C : StarContext) (t : ℕ) (i j : Fin C.w.k) (hij : i ≠ j) :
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

/-- Start of the round after Y's last scan action, which stops or moves to the marked node. -/
def StarContext.scanEnd (C : StarContext) : ℕ :=
  C.w.wake C.b + 2 * (C.w.g.deg C.y - 1) + 1

/-- The waiting invariant when Y has just left its start node for the marked node. -/
def StarWaiting (C : StarContext) (t : ℕ) : Prop :=
  (C.state t C.a).stopped = false ∧
    ((t ≤ C.w.wake C.a ∧ C.memory t C.a = .init) ∨
      (C.w.wake C.a < t ∧ ∃ older, C.memory t C.a = .xWait older true))

/-- Y on the marked node behind port `q`, with its return port and wait counter. -/
def StarParked (C : StarContext) (q c t : ℕ) : Prop :=
  C.node t C.b = C.w.g.nbr C.y q ∧
    (C.state t C.b).stopped = false ∧
    (C.state t C.b).entry = some (C.w.g.back C.y q) ∧
    C.memory t C.b = .stOsc c q ∧ C.w.wake C.b ≤ t

/-! ## Proof of `star_scan` (hub task 658) -/

/-- The scan index of the `k`-th probe of Y (the index `iq` of `x` is skipped). -/
def sIdx (iq k : ℕ) : ℕ := if k < iq then k else k + 1

/-- The scan index `sIdx iq k` of the `k`-th probe never equals the skipped index `iq`, for any `iq` and `k`: `sIdx iq k = k` when `k < iq` and `sIdx iq k = k + 1` otherwise. -/
theorem sIdx_ne (iq k : ℕ) : sIdx iq k ≠ iq := by
  unfold sIdx; split <;> omega

/-- A probe index stays below the degree of `C.y` while there is a next probe index to scan. Under `hk : k + 1 < C.w.g.deg C.y`, the `k`-th probe index `sIdx C.iq k` is below `C.w.g.deg C.y`, since it is either `k` or `k + 1`. -/
theorem sIdx_lt (C : StarContext) {k : ℕ} (hk : k + 1 < C.w.g.deg C.y) :
    sIdx C.iq k < C.w.g.deg C.y := by
  unfold sIdx; split <;> omega

/-- The remembered marker after the scan indices below `j`. -/
noncomputable def bAt (C : StarContext) (mark : Option ℕ) (j : ℕ) : Option ℕ :=
  match mark with
  | none => none
  | some i => if i < j then some (C.port i) else none

/-- The hypotheses of `star_scan` on the marker. -/
def MarkOk (C : StarContext) (mark : Option ℕ) : Prop :=
  (∀ i, i < C.w.g.deg C.y → i ≠ C.iq →
      ((C.peb (C.neighbour i) = 2 ∨ C.peb (C.neighbour i) = 3) ↔ mark = some i)) ∧
    (∀ i, mark = some i → i < C.w.g.deg C.y ∧ i ≠ C.iq)

/-- Y on `y` before its `k`-th probe. -/
def HomeInv (C : StarContext) (mark : Option ℕ) (k t : ℕ) : Prop :=
  C.node t C.b = C.y ∧ (C.state t C.b).stopped = false ∧ C.w.wake C.b ≤ t ∧
    tr C.w.g.n (C.memory t C.b) (C.view t C.b) =
      starNext (sIdx C.iq k) (bAt C mark (sIdx C.iq k)) (C.view t C.b)

/-- Y on the neighbour of its `k`-th probe. -/
def OutInv (C : StarContext) (mark : Option ℕ) (k t : ℕ) : Prop :=
  C.node t C.b = C.neighbour (sIdx C.iq k) ∧ (C.state t C.b).stopped = false ∧
    C.w.wake C.b ≤ t ∧
    (C.state t C.b).entry = some (C.w.g.back C.y (C.port (sIdx C.iq k))) ∧
    C.memory t C.b = .stOut (sIdx C.iq k) (C.port (sIdx C.iq k)) (bAt C mark (sIdx C.iq k))

/-- The degree recorded in agent `i`'s view in round `t` is the degree of the node the agent occupies: `(C.view t i).deg = C.w.g.deg (C.node t i)`, by the definition of `C.view`. -/
theorem view_deg (C : StarContext) (t : ℕ) (i : Fin C.w.k) :
    (C.view t i).deg = C.w.g.deg (C.node t i) := rfl

/-- The pebble recorded in agent `i`'s view in round `t` is the pebble of the node the agent occupies: `(C.view t i).pebble = C.peb (C.node t i)`, where `C.peb` is `pebbles algo3 C.w`, by the definition of `C.view`. -/
theorem view_peb (C : StarContext) (t : ℕ) (i : Fin C.w.k) :
    (C.view t i).pebble = C.peb (C.node t i) := rfl

/-- From the initial memory, an agent at a full-degree node with pebble `1` or `2` begins the star scan. Under `hc : v.pebble = 1 ∨ v.pebble = 2` and `hf : v.deg + 1 = n`, the transition is `starNext 0 none v`: scan index `0` with no marked neighbour. -/
theorem tr_init_y (n : ℕ) (v : View) (hc : v.pebble = 1 ∨ v.pebble = 2) (hf : v.deg + 1 = n) :
    tr n .init v = starNext 0 none v := by
  show (if v.pebble = 1 ∨ v.pebble = 2 then _ else _) = _
  rw [ite_eq_left hc, ite_eq_left hf]

/-- From the initial memory, an agent at a non-full-degree node whose pebble is neither `1` nor `2` enters the waiting behaviour. Under `hc : ¬ (v.pebble = 1 ∨ v.pebble = 2)` and `hf : v.deg + 1 ≠ n`, the transition is `xWaitStep false false v`. -/
theorem tr_init_x (n : ℕ) (v : View) (hc : ¬ (v.pebble = 1 ∨ v.pebble = 2))
    (hf : v.deg + 1 ≠ n) : tr n .init v = xWaitStep false false v := by
  show (if v.pebble = 1 ∨ v.pebble = 2 then _ else _) = _
  rw [ite_eq_right hc, ite_eq_right hf]

/-- From the initial memory, an agent at a full-degree node whose pebble is neither `1` nor `2` halts. Under `hc : ¬ (v.pebble = 1 ∨ v.pebble = 2)` and `hf : v.deg + 1 = n`, the transition is `(.halt, .stop)`: halted memory and the stop action. -/
theorem tr_init_x_full (n : ℕ) (v : View) (hc : ¬ (v.pebble = 1 ∨ v.pebble = 2))
    (hf : v.deg + 1 = n) : tr n .init v = (.halt, .stop) := by
  show (if v.pebble = 1 ∨ v.pebble = 2 then _ else _) = _
  rw [ite_eq_right hc, ite_eq_left hf]

theorem tr_stOut (n j q : ℕ) (b : Option ℕ) (v : View) :
    tr n (.stOut j q b) v = (.stBack j (decide (v.pebble = 1 ∨ v.pebble = 3))
      (if v.pebble = 2 ∨ v.pebble = 3 then some q else b), .move (v.entry.getD 0)) := rfl

theorem tr_stBack (n j : ℕ) (sk : Bool) (b : Option ℕ) (v : View) :
    tr n (.stBack j sk b) v = starNext (if sk = true then j + 2 else j + 1) b v := rfl

theorem starNext_lt {j : ℕ} {b : Option ℕ} {v : View} (h : j < v.deg) :
    starNext j b v = (.stOut j (portAt v j) b, .move (portAt v j)) := by
  unfold starNext; simp only [ite_eq_left h]

theorem starNext_none {j : ℕ} {v : View} (h : ¬ j < v.deg) :
    starNext j none v = (.halt, .stop) := by
  unfold starNext; simp only [ite_eq_right h]

theorem starNext_some {j bp : ℕ} {v : View} (h : ¬ j < v.deg) :
    starNext j (some bp) v = (.stOsc 0 bp, .move bp) := by
  unfold starNext; simp only [ite_eq_right h]

/-- The skip rule: the next scan index after the `k`-th probe. -/
theorem skip_eq (C : StarContext) {k : ℕ} (hk : sIdx C.iq k < C.w.g.deg C.y) :
    (if decide (C.peb (C.neighbour (sIdx C.iq k)) = 1 ∨
        C.peb (C.neighbour (sIdx C.iq k)) = 3) = true
      then sIdx C.iq k + 2 else sIdx C.iq k + 1) = sIdx C.iq (k + 1) := by
  have hpos := C.placement.iq_pos
  rcases Nat.lt_trichotomy (k + 1) C.iq with h | h | h
  · have e1 : sIdx C.iq k = k := ite_eq_left (by omega)
    have e2 : sIdx C.iq (k + 1) = k + 1 := ite_eq_left h
    rw [e1] at hk
    have hc : C.peb (C.neighbour k) = 0 ∨ C.peb (C.neighbour k) = 2 :=
      C.placement.rest_col k hk (by omega) (by omega)
    rw [e1, e2]
    rcases hc with hc | hc <;> simp [hc]
  · have e1 : sIdx C.iq k = k := ite_eq_left (by omega)
    have e2 : sIdx C.iq (k + 1) = k + 2 := by unfold sIdx; rw [ite_eq_right (by omega)]
    have hc : C.peb (C.neighbour k) = 1 ∨ C.peb (C.neighbour k) = 3 := by
      have := C.placement.pred_col
      rw [show C.iq - 1 = k by omega] at this
      exact this
    rw [e1, e2]
    rcases hc with hc | hc <;> simp [hc]
  · have e1 : sIdx C.iq k = k + 1 := ite_eq_right (by omega)
    have e2 : sIdx C.iq (k + 1) = k + 2 := by unfold sIdx; rw [ite_eq_right (by omega)]
    rw [e1] at hk
    have hc : C.peb (C.neighbour (k + 1)) = 0 ∨ C.peb (C.neighbour (k + 1)) = 2 :=
      C.placement.rest_col (k + 1) hk (by omega) (by omega)
    rw [e1, e2]
    rcases hc with hc | hc <;> simp [hc]

/-- The remembered marker after the `k`-th probe. -/
theorem bAt_next (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark) {k : ℕ}
    (hk : sIdx C.iq k < C.w.g.deg C.y) :
    (if C.peb (C.neighbour (sIdx C.iq k)) = 2 ∨ C.peb (C.neighbour (sIdx C.iq k)) = 3
      then some (C.port (sIdx C.iq k)) else bAt C mark (sIdx C.iq k)) =
      bAt C mark (sIdx C.iq (k + 1)) := by
  have hne := sIdx_ne C.iq k
  have hsucc : sIdx C.iq (k + 1) = sIdx C.iq k + 1 ∨
      (sIdx C.iq (k + 1) = sIdx C.iq k + 2 ∧ sIdx C.iq k + 1 = C.iq) := by
    unfold sIdx; split_ifs <;> omega
  by_cases hc : C.peb (C.neighbour (sIdx C.iq k)) = 2 ∨ C.peb (C.neighbour (sIdx C.iq k)) = 3
  · rw [ite_eq_left hc, (hM.1 _ hk hne).1 hc]
    have hlt : sIdx C.iq k < sIdx C.iq (k + 1) := by
      rcases hsucc with h | ⟨h, -⟩ <;> omega
    simp only [bAt, ite_eq_left hlt]
  · rw [ite_eq_right hc]
    cases hm : mark with
    | none => rfl
    | some i =>
      have hi : i ≠ sIdx C.iq k := fun e => hc ((hM.1 _ hk hne).2 (by rw [hm, e]))
      have hiq := (hM.2 i hm).2
      have hiff : i < sIdx C.iq k ↔ i < sIdx C.iq (k + 1) := by
        rcases hsucc with h | ⟨h, h'⟩ <;> omega
      simp only [bAt, hiff]

theorem home_zero (C : StarContext) (mark : Option ℕ) : HomeInv C mark 0 (C.w.wake C.b) := by
  have hs := C.beforeWake C.b (le_refl _)
  have hy : C.node (C.w.wake C.b) C.b = C.y := by
    change (C.state _ C.b).pos = _
    rw [hs]
  have hm : C.memory (C.w.wake C.b) C.b = .init := by
    unfold StarContext.memory; rw [hs]; rfl
  have hcol : (C.view (C.w.wake C.b) C.b).pebble = 1 ∨
      (C.view (C.w.wake C.b) C.b).pebble = 2 := by
    rw [view_peb, hy]; exact C.placement.y_col
  have hfull : (C.view (C.w.wake C.b) C.b).deg + 1 = C.w.g.n := by
    rw [view_deg, hy]; exact C.placement.y_full
  have e0 : sIdx C.iq 0 = 0 := ite_eq_left (by have := C.placement.iq_pos; omega)
  have eb : bAt C mark 0 = none := by
    cases mark with
    | none => rfl
    | some i => simp [bAt]
  refine ⟨hy, by rw [hs], le_refl _, ?_⟩
  rw [hm, e0, eb, tr_init_y _ _ hcol hfull]

theorem home_step (C : StarContext) (mark : Option ℕ) {k t : ℕ}
    (hk : sIdx C.iq k < C.w.g.deg C.y) (h : HomeInv C mark k t) : OutInv C mark k (t + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hdeg : (C.view t C.b).deg = C.w.g.deg C.y := by rw [view_deg, h1]
  have hpb : (C.view t C.b).pebble = C.peb C.y := by rw [view_peb, h1]
  have hpa : portAt (C.view t C.b) (sIdx C.iq k) = C.port (sIdx C.iq k) := by
    show portAt (C.view t C.b) (sIdx C.iq k) =
      scanPort (C.peb C.y) (C.w.g.deg C.y) (sIdx C.iq k)
    unfold portAt scanPort
    rw [hdeg, hpb]
  have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) =
      (.stOut (sIdx C.iq k) (C.port (sIdx C.iq k)) (bAt C mark (sIdx C.iq k)),
        .move (C.port (sIdx C.iq k))) := by
    rw [h4, starNext_lt (by rw [hdeg]; exact hk), hpa]
  have hst := C.awakeStep t C.b h3 h2
  have hmem := C.memoryStep t C.b h3 h2
  rw [htr] at hst hmem
  have hplt := C.port_lt hk
  have h1' : (C.state t C.b).pos = C.y := h1
  refine ⟨?_, ?_, by omega, ?_, hmem⟩
  · change (C.state (t + 1) C.b).pos = _
    rw [hst]; simp only [applyAct, CFGraph.after, h1', hplt, ite_true]
  · rw [hst]; rfl
  · rw [hst]; simp only [applyAct, h1', hplt, ite_true]

theorem out_step (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark) {k t : ℕ}
    (hk : sIdx C.iq k < C.w.g.deg C.y) (h : OutInv C mark k t) :
    HomeInv C mark (k + 1) (t + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hplt := C.port_lt hk
  have hports := C.hw.1.1 C.y (C.port (sIdx C.iq k)) hplt
  have hpb : (C.view t C.b).pebble = C.peb (C.neighbour (sIdx C.iq k)) := by
    rw [view_peb, h1]
  have hent : (C.view t C.b).entry = some (C.w.g.back C.y (C.port (sIdx C.iq k))) := h4
  have hst := C.awakeStep t C.b h3 h2
  have hmem := C.memoryStep t C.b h3 h2
  rw [h5, tr_stOut, hpb, hent, Option.getD_some] at hst
  rw [h5, tr_stOut, hpb, hent, Option.getD_some] at hmem
  have h1' : (C.state t C.b).pos = C.w.g.nbr C.y (C.port (sIdx C.iq k)) := h1
  have hy : C.node (t + 1) C.b = C.y := by
    change (C.state (t + 1) C.b).pos = _
    rw [hst]
    simp only [applyAct, CFGraph.after, h1', hports.1, ite_true, hports.2.1]
  refine ⟨hy, by rw [hst]; rfl, by omega, ?_⟩
  dsimp only at hmem
  rw [hmem, tr_stBack, skip_eq C hk, bAt_next C mark hM hk]

theorem final_step (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark) {t : ℕ}
    (h : HomeInv C mark (C.w.g.deg C.y - 1) t) :
    match mark with
    | none => C.node (t + 1) C.b = C.y ∧ (C.state (t + 1) C.b).stopped = true
    | some ib => StarParked C (C.port ib) 0 (t + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd : C.iq < C.w.g.deg C.y := C.placement.iq_lt
  have e : sIdx C.iq (C.w.g.deg C.y - 1) = C.w.g.deg C.y := by
    unfold sIdx; rw [ite_eq_right (by omega)]; omega
  have hdeg : (C.view t C.b).deg = C.w.g.deg C.y := by rw [view_deg, h1]
  have hge : ¬ C.w.g.deg C.y < (C.view t C.b).deg := by rw [hdeg]; omega
  rw [e] at h4
  have hst := C.awakeStep t C.b h3 h2
  have hmem := C.memoryStep t C.b h3 h2
  have h1' : (C.state t C.b).pos = C.y := h1
  have hval := hM.2
  cases mark with
  | none =>
    have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) = (.halt, .stop) := by
      rw [h4]; exact starNext_none hge
    rw [htr] at hst
    show C.node (t + 1) C.b = C.y ∧ (C.state (t + 1) C.b).stopped = true
    refine ⟨?_, ?_⟩
    · change (C.state (t + 1) C.b).pos = _
      rw [hst]; exact h1'
    · rw [hst]; rfl
  | some ib =>
    have hv := hval ib rfl
    have hb : bAt C (some ib) (C.w.g.deg C.y) = some (C.port ib) := by
      simp only [bAt, ite_eq_left hv.1]
    have hplt := C.port_lt hv.1
    have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) =
        (.stOsc 0 (C.port ib), .move (C.port ib)) := by
      rw [h4, hb]; exact starNext_some hge
    rw [htr] at hst hmem
    show StarParked C (C.port ib) 0 (t + 1)
    refine ⟨?_, ?_, ?_, hmem, by omega⟩
    · change (C.state (t + 1) C.b).pos = _
      rw [hst]; simp only [applyAct, CFGraph.after, h1', hplt, ite_true]
    · rw [hst]; rfl
    · rw [hst]; simp only [applyAct, h1', hplt, ite_true]

theorem y_home (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark) :
    ∀ k, k ≤ C.w.g.deg C.y - 1 → HomeInv C mark k (C.w.wake C.b + 2 * k) := by
  intro k
  induction k with
  | zero => intro _; exact home_zero C mark
  | succ k ih =>
    intro hk
    have hik : sIdx C.iq k < C.w.g.deg C.y := sIdx_lt C (by omega)
    have := out_step C mark hM hik (home_step C mark hik (ih (by omega)))
    rwa [show C.w.wake C.b + 2 * k + 1 + 1 = C.w.wake C.b + 2 * (k + 1) by omega] at this

theorem y_at (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark) (t : ℕ)
    (ht : t < C.scanEnd) :
    C.node t C.b = C.y ∨ ∃ k, k + 1 < C.w.g.deg C.y ∧ OutInv C mark k t := by
  unfold StarContext.scanEnd at ht
  by_cases hw : t ≤ C.w.wake C.b
  · left
    change (C.state t C.b).pos = _
    rw [C.beforeWake C.b hw]
  · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (t - C.w.wake C.b)
    · left
      have e : t = C.w.wake C.b + 2 * k := by omega
      rw [e]
      exact (y_home C mark hM k (by omega)).1
    · right
      have e : t = C.w.wake C.b + 2 * k + 1 := by omega
      have hk1 : k + 1 < C.w.g.deg C.y := by omega
      refine ⟨k, hk1, ?_⟩
      rw [e]
      exact home_step C mark (sIdx_lt C hk1) (y_home C mark hM k (by omega))

theorem y_alt (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark) (t : ℕ)
    (ht : t < C.scanEnd) : C.node t C.b = C.y ∨ C.node (t + 1) C.b = C.y := by
  rcases y_at C mark hM t ht with h | ⟨k, hk1, ho⟩
  · exact Or.inl h
  · exact Or.inr (out_step C mark hM (sIdx_lt C hk1) ho).1

theorem presX_home (C : StarContext) {t : ℕ} (hx : C.node t C.a = C.x)
    (hy : C.node t C.b = C.y) : (C.view t C.a).presence = true := by
  rw [C.presence t C.a C.b C.hab, hx, hy]
  have hq := C.port_lt C.placement.iq_lt
  have hp := C.hw.1.1 C.y (C.port C.iq) hq
  have hx' : C.w.g.nbr C.y (C.port C.iq) = C.x := C.placement.iq_x
  show ∃ p, p < C.w.g.deg C.x ∧ C.w.g.nbr C.x p = C.y
  refine ⟨C.w.g.back C.y (C.port C.iq), ?_, ?_⟩
  · rw [← hx']; exact hp.1
  · rw [← hx']; exact hp.2.1

/-- X of degree `n - 1` stops at its first view and never moves. -/
theorem x_full (C : StarContext) (hxcol : C.peb C.x = 0 ∨ C.peb C.x = 3)
    (hfull : C.w.g.deg C.x + 1 = C.w.g.n) :
    ∀ t, C.node t C.a = C.x ∧ ((C.state t C.a).stopped = true ∨ C.memory t C.a = .init) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, Or.inr rfl⟩
  | succ t ih =>
    obtain ⟨hx, hs⟩ := ih
    by_cases hstop : (C.state t C.a).stopped = true
    · have e : C.state (t + 1) C.a = C.state t C.a :=
        run_succ_of_stopped ax algo3 C.w t C.a hstop
      refine ⟨?_, Or.inl ?_⟩
      · change (C.state (t + 1) C.a).pos = _
        rw [e]; exact hx
      · rw [e]; exact hstop
    · have hs' : (C.state t C.a).stopped = false := by simpa using hstop
      have hm : C.memory t C.a = .init := hs.resolve_left hstop
      by_cases hw : t < C.w.wake C.a
      · have e : C.state (t + 1) C.a = C.state t C.a :=
          run_succ_of_asleep ax algo3 C.w t C.a hw
        refine ⟨?_, Or.inr ?_⟩
        · change (C.state (t + 1) C.a).pos = _
          rw [e]; exact hx
        · unfold StarContext.memory; rw [e]; exact hm
      · have hpc : ¬ ((C.view t C.a).pebble = 1 ∨ (C.view t C.a).pebble = 2) := by
          rw [view_peb, hx]; omega
        have hdf : (C.view t C.a).deg + 1 = C.w.g.n := by rw [view_deg, hx]; exact hfull
        have hst := C.awakeStep t C.a (by omega) hs'
        rw [hm, tr_init_x_full _ _ hpc hdf] at hst
        refine ⟨?_, Or.inl ?_⟩
        · change (C.state (t + 1) C.a).pos = _
          rw [hst]; exact hx
        · rw [hst]; rfl

/-- One round of X waiting on `x` without trigger. -/
theorem x_step (C : StarContext) (hxcol : C.peb C.x = 0 ∨ C.peb C.x = 3)
    (hnf : C.w.g.deg C.x + 1 ≠ C.w.g.n) {t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hs : (C.state t C.a).stopped = false) (hx : C.node t C.a = C.x)
    (hm : C.memory t C.a = .init ∨ ∃ o p1, C.memory t C.a = .xWait o p1 ∧
      (p1 = true ∨ (C.view t C.a).presence = true)) :
    C.node (t + 1) C.a = C.x ∧ (C.state (t + 1) C.a).stopped = false ∧
      ∃ o, C.memory (t + 1) C.a = .xWait o (C.view t C.a).presence := by
  have hpc : ¬ ((C.view t C.a).pebble = 1 ∨ (C.view t C.a).pebble = 2) := by
    rw [view_peb, hx]; omega
  have hdf : (C.view t C.a).deg + 1 ≠ C.w.g.n := by rw [view_deg, hx]; exact hnf
  have htr : ∃ o, tr C.w.g.n (C.memory t C.a) (C.view t C.a) =
      (.xWait o (C.view t C.a).presence, .stay) := by
    rcases hm with hm | ⟨o, p1, hm, hp⟩
    · refine ⟨false, ?_⟩
      rw [hm, tr_init_x _ _ hpc hdf]
      unfold xWaitStep
      rw [ite_eq_right (by simp)]
    · refine ⟨p1, ?_⟩
      rw [hm]
      show xWaitStep o p1 _ = _
      unfold xWaitStep
      rw [ite_eq_right]
      rintro ⟨-, h1, h2⟩
      rcases hp with hp | hp
      · rw [hp] at h1; exact absurd h1 (by decide)
      · rw [hp] at h2; exact absurd h2 (by decide)
  obtain ⟨o, htr⟩ := htr
  have hst := C.awakeStep t C.a hw hs
  have hmem := C.memoryStep t C.a hw hs
  rw [htr] at hst hmem
  refine ⟨?_, ?_, o, hmem⟩
  · change (C.state (t + 1) C.a).pos = _
    rw [hst]; exact hx
  · rw [hst]; rfl

theorem x_conv (C : StarContext) {t : ℕ} (hx : C.node t C.a = C.x)
    (hm : (t ≤ C.w.wake C.a ∧ C.memory t C.a = .init) ∨
      (C.w.wake C.a < t ∧ ∃ o p1, C.memory t C.a = .xWait o p1 ∧
        (p1 = true ∨ C.node t C.b = C.y))) :
    C.memory t C.a = .init ∨ ∃ o p1, C.memory t C.a = .xWait o p1 ∧
      (p1 = true ∨ (C.view t C.a).presence = true) := by
  rcases hm with ⟨-, hm⟩ | ⟨-, o, p1, hm, hp⟩
  · exact Or.inl hm
  · exact Or.inr ⟨o, p1, hm, hp.imp_right (presX_home C hx)⟩

/-- X (degree below `n - 1`) waits on `x` during the scan, never triggered. -/
theorem x_scan (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark)
    (hxcol : C.peb C.x = 0 ∨ C.peb C.x = 3) (hnf : C.w.g.deg C.x + 1 ≠ C.w.g.n) :
    ∀ t, t ≤ C.scanEnd →
      C.node t C.a = C.x ∧ (C.state t C.a).stopped = false ∧
        ((t ≤ C.w.wake C.a ∧ C.memory t C.a = .init) ∨
          (C.w.wake C.a < t ∧ ∃ o p1, C.memory t C.a = .xWait o p1 ∧
            (p1 = true ∨ C.node t C.b = C.y))) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨rfl, rfl, Or.inl ⟨Nat.zero_le _, rfl⟩⟩
  | succ t ih =>
    intro ht
    obtain ⟨hx, hs, hm⟩ := ih (by omega)
    by_cases hsl : t + 1 ≤ C.w.wake C.a
    · have hs1 := C.beforeWake C.a hsl
      refine ⟨?_, ?_, Or.inl ⟨hsl, ?_⟩⟩
      · change (C.state (t + 1) C.a).pos = _
        rw [hs1]
      · rw [hs1]
      · unfold StarContext.memory; rw [hs1]; rfl
    · obtain ⟨hx1, hs1, o, hm1⟩ :=
        x_step C hxcol hnf (by omega) hs hx (x_conv C hx hm)
      refine ⟨hx1, hs1, Or.inr ⟨by omega, o, _, hm1, ?_⟩⟩
      rcases y_alt C mark hM t (by omega) with h | h
      · exact Or.inl (presX_home C hx h)
      · exact Or.inr h

theorem x_wait_end (C : StarContext) (mark : Option ℕ) (hM : MarkOk C mark)
    (hxcol : C.peb C.x = 0 ∨ C.peb C.x = 3) (hnf : C.w.g.deg C.x + 1 ≠ C.w.g.n) :
    StarWaiting C C.scanEnd := by
  obtain ⟨-, hs, hm⟩ := x_scan C mark hM hxcol hnf C.scanEnd le_rfl
  refine ⟨hs, ?_⟩
  rcases hm with hm | ⟨hlt, -⟩
  · exact Or.inl hm
  · right
    refine ⟨hlt, ?_⟩
    have hE : C.scanEnd = C.w.wake C.b + 2 * (C.w.g.deg C.y - 1) + 1 := rfl
    rw [hE] at hlt ⊢
    obtain ⟨hxT, hsT, hmT⟩ := x_scan C mark hM hxcol hnf
      (C.w.wake C.b + 2 * (C.w.g.deg C.y - 1)) (by rw [hE]; omega)
    have hyT := (y_home C mark hM (C.w.g.deg C.y - 1) le_rfl).1
    obtain ⟨-, -, o, hm1⟩ := x_step C hxcol hnf (by omega) hsT hxT (x_conv C hxT hmT)
    rw [presX_home C hxT hyT] at hm1
    exact ⟨o, hm1⟩

/-- The scan visits all scan indices except the one corresponding to X. The
last action stops Y on its start node or moves Y to the unique marked neighbour. -/
theorem star_scan (C : StarContext) (mark : Option ℕ)
    (hmark : ∀ i, i < C.w.g.deg C.y → i ≠ C.iq →
      ((C.peb (C.neighbour i) = 2 ∨ C.peb (C.neighbour i) = 3) ↔ mark = some i))
    (hvalid : ∀ i, mark = some i → i < C.w.g.deg C.y ∧ i ≠ C.iq)
    (hxcol : C.peb C.x = 0 ∨ C.peb C.x = 3) :
    (∀ t, t ≤ C.scanEnd → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧
    (∀ i, i < C.w.g.deg C.y → i ≠ C.iq →
      ∃ t, t ≤ C.scanEnd ∧ C.node t C.b = C.neighbour i) ∧
    (match mark with
      | none => C.node C.scanEnd C.b = C.y ∧ (C.state C.scanEnd C.b).stopped = true
      | some ib => StarParked C (C.port ib) 0 C.scanEnd) ∧
    (C.w.g.deg C.x + 1 ≠ C.w.g.n → StarWaiting C C.scanEnd) := by
  have hM : MarkOk C mark := ⟨hmark, hvalid⟩
  have hfin := final_step C mark hM (y_home C mark hM _ le_rfl)
  have hend : (C.node C.scanEnd C.b = C.y ∧ (C.state C.scanEnd C.b).stopped = true) ∨
      ∃ ib, mark = some ib ∧ StarParked C (C.port ib) 0 C.scanEnd := by
    cases mark with
    | none => exact Or.inl hfin
    | some ib => exact Or.inr ⟨ib, rfl, hfin⟩
  have hyx : ∀ t, t ≤ C.scanEnd → C.node t C.b ≠ C.x := by
    intro t ht
    rcases Nat.lt_or_ge t C.scanEnd with hlt | hge
    · rcases y_at C mark hM t hlt with h | ⟨k, hk1, ho⟩
      · rw [h]; exact C.x_ne_y.symm
      · rw [ho.1]; exact C.scan_ne_x (sIdx_lt C hk1) (sIdx_ne _ _)
    · have e : t = C.scanEnd := by omega
      subst e
      rcases hend with h | ⟨ib, hm, hp⟩
      · rw [h.1]; exact C.x_ne_y.symm
      · have hv := hvalid ib hm
        rw [hp.1]; exact C.scan_ne_x hv.1 hv.2
  have hxa : ∀ t, t ≤ C.scanEnd → C.node t C.a = C.x := by
    intro t ht
    by_cases hnf : C.w.g.deg C.x + 1 = C.w.g.n
    · exact (x_full C hxcol hnf t).1
    · exact (x_scan C mark hM hxcol hnf t ht).1
  refine ⟨fun t ht => ⟨hxa t ht, hyx t ht⟩, ?_, ?_, x_wait_end C mark hM hxcol⟩
  swap
  · cases mark with
    | none => exact hfin
    | some ib => exact hfin
  intro i hi hne
  obtain ⟨k, hk1, hks⟩ : ∃ k, k + 1 < C.w.g.deg C.y ∧ sIdx C.iq k = i := by
    have hiq : C.iq < C.w.g.deg C.y := C.placement.iq_lt
    by_cases h : i < C.iq
    · exact ⟨i, by omega, ite_eq_left h⟩
    · refine ⟨i - 1, by omega, ?_⟩
      unfold sIdx; rw [ite_eq_right (by omega)]; omega
  refine ⟨C.w.wake C.b + 2 * k + 1, by unfold StarContext.scanEnd; omega, ?_⟩
  have ho := home_step C mark (sIdx_lt C hk1) (y_home C mark hM k (by omega))
  rw [ho.1, hks]

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarScan
