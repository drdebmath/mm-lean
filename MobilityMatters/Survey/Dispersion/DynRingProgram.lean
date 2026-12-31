module

public import MobilityMatters.Survey.Dispersion.DynRingCycle
public import MobilityMatters.Survey.Dispersion.DynRingRound

@[expose] public section

/-!
# The `dynamic-ring` solver: the program and its view (11 Nov 2026)

Lemma 2 of the plan of `proof/dispersion-dynamics.md` §9.  The program of [Agarwalla2018DynamicRings]
(`VP-1-Interval-Chain`), stateless, for the capability model of `dynamic-ring` (`capsR`: present-edge
sensing, full ring view, chirality).  From its view the agent builds the **relative ring**
`Fin (ring.length + 1)` (position `j` is the node `j` steps clockwise), with the weak counts `rW`
and the edges `rE` it sees, and evaluates the rule `dirOf` of `DynRingRound` at position `0`.

On a chiral ring instance the map `j ↦ succ^[j] x` carries the relative ring to the ring
(`rel_transport`), so the agent's direction is `dirOf` of the whole configuration
(`relDir_eq`), and its move is `next` (`move_eq`).
-/

namespace MobilityMatters.Survey.Dispersion.DynRingSolver

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound Function
open MobilityMatters.Survey.Dispersion.DynRingChains MobilityMatters.Survey.Dispersion.DynRingRound
open MobilityMatters.Survey.Dispersion.DynRingCycle
open MobilityMatters.Assemble.GraphAgents.Compose

/-! ## The program -/

/-- The light of the agents: the label only. -/
abbrev Mem (D : ℕ) : Type := GraphAgentMem 1 D (RegType false)

/-- The key of a light: its label plus one. -/
def key {D : ℕ} (m : Mem D) : ℕ :=
  match m.label with
  | none => 0
  | some n => n + 1

section rel

variable {D : ℕ} (v : CapView (Mem D) D)

/-- The size of the relative ring. -/
def rn : ℕ := v.ring.length + 1

theorem rn_pos : 0 < rn v := Nat.succ_pos _

/-- One step clockwise in the relative ring. -/
def rf (j : Fin (rn v)) : Fin (rn v) := ⟨(j.val + 1) % rn v, Nat.mod_lt _ (rn_pos v)⟩

/-- One step anticlockwise in the relative ring. -/
def rg (j : Fin (rn v)) : Fin (rn v) := ⟨(j.val + rn v - 1) % rn v, Nat.mod_lt _ (rn_pos v)⟩

/-- The weak count at a relative position. -/
def rW (j : Fin (rn v)) : ℕ :=
  if j.val = 0 then min 2 v.base.extra else (v.ring.getD (j.val - 1) (0, false)).1

/-- The edge from a relative position to the next one is present. -/
def rE (j : Fin (rn v)) : Prop :=
  if j.val + 1 < rn v then (v.ring.getD j.val (0, false)).2 = true
  else ∃ h : 1 < D, v.present ⟨1, h⟩ = true

/-- The agent's own position. -/
def r0 : Fin (rn v) := ⟨0, rn_pos v⟩

/-- The agent has the least key at its node. -/
def leastHere : Prop := ∀ l ∈ v.base.others, key v.base.own ≤ key l

/-- **The direction** of the rule `VP-1-Interval-Chain`, read in the relative ring. -/
noncomputable def relDir : Dir := by
  classical
  exact
    if rW v (r0 v) = 1 then
      (if InCw (rf v) (rg v) (rW v) (rE v) (r0 v) then .cw
       else if InAcw (rf v) (rg v) (rW v) (rE v) (r0 v) then .ccw else .stay)
    else if 2 ≤ rW v (r0 v) ∧ leastHere v then
      (if ∃ d, GoodCw (rf v) (rW v) (rE v) (r0 v) d then .cw
       else if ∃ d, GoodAcw (rg v) (rW v) (rE v) (r0 v) d then .ccw else .stay)
    else .stay

/-- **The action**: clockwise is the port `0`, anticlockwise the port `1`. -/
noncomputable def act : AgentAct (Fin D) :=
  match relDir v with
  | .cw => if h : 0 < D then .leave ⟨0, h⟩ else .stay
  | .ccw => if h : 1 < D then .leave ⟨1, h⟩ else .stay
  | .stay => .stay

end rel

/-- **The program**: one state, one data state, no register; the light is kept. -/
noncomputable def program : CapProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := false
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.base.own, act v)

/-- The capabilities of `dynamic-ring`. -/
def capsR : DynCaps := { sensing := true, ring := true, chiral := true }

/-! ## The view on a chiral ring -/

section decode

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} (ht : axes.topology = .ring)
  {w : GraphAgentInstance} (hw : (partsOf axes goal).instanceOk axes w) (hc : PortsChiral w)
  {k : ℕ} (c : Fin k → Fin w.n × Mem w.D)
  (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ) (i : Fin k)

/-- The view of agent `i`. -/
noncomputable abbrev view : CapView (Mem w.D) w.D := capLook capsR w G board c i

/-- The positions. -/
abbrev pos : Fin k → Fin w.n := fun j => (c j).1

/-- The edge from `u` clockwise is present. -/
def Ed (u : Fin w.n) : Prop := G.Adj u (succ w u)

/-- The keys of the agents. -/
def keyF (j : Fin k) : ℕ := key (c j).2

theorem cnt_eq (y : Fin w.n) : cnt (pos c) y = (capAgentsAt w c y).card := by
  classical
  unfold cnt capAgentsAt
  congr 1
  ext a
  simp

theorem ring_length : (view c G board i).ring.length = w.n - 1 := by
  simp [capLook, capsR]

include ht hw hc

theorem ring_fst {d : ℕ} (hd : d < w.n - 1) :
    ((view c G board i).ring.getD d (0, false)).1 =
      min 2 (capAgentsAt w c ((succ w)^[d + 1] (c i).1)).card := by
  simp [capLook, capsR, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
    ringWalk_eq ht hw hc]

theorem ring_snd {d : ℕ} (hd : d < w.n - 1) :
    ((view c G board i).ring.getD d (0, false)).2 = true ↔
      G.Adj ((succ w)^[d] (c i).1) ((succ w)^[d + 1] (c i).1) := by
  simp [capLook, capsR, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
    ringWalk_eq ht hw hc]

omit hc in
theorem present_one (h : 1 < w.D) :
    (view c G board i).present ⟨1, h⟩ = true ↔ G.Adj (c i).1 (pred w (c i).1) := by
  show portPresent w G (c i).1 ⟨1, h⟩ = true ↔ _
  unfold portPresent
  simp only [decide_eq_true_eq]
  rw [degree_two ht hw, pred_eq ht hw]
  exact ⟨fun h' => h'.2, fun h' => ⟨by show 1 < 2; norm_num, h'⟩⟩

theorem rn_eq : rn (view c G board i) = w.n := by
  unfold rn
  rw [ring_length]
  have := (c i).1.pos
  omega

theorem iter_mod (x : Fin w.n) (a : ℕ) : (succ w)^[a % w.n] x = (succ w)^[a] x := by
  have := Function.iterate_mod_minimalPeriod_eq (f := succ w) (x := x) (n := a)
  rwa [period ht hw hc] at this

/-- The map of the relative ring to the ring. -/
noncomputable def φ (j : Fin (rn (view c G board i))) : Fin w.n := (succ w)^[j.val] (c i).1

theorem φ_f (j : Fin (rn (view c G board i))) :
    φ c G board i (rf _ j) = succ w (φ c G board i j) := by
  show (succ w)^[(j.val + 1) % rn (view c G board i)] (c i).1 = succ w ((succ w)^[j.val] (c i).1)
  have key : ∀ a m, m = w.n → (succ w)^[(a + 1) % m] (c i).1 = succ w ((succ w)^[a] (c i).1) := by
    intro a m hm
    subst hm
    rw [iter_mod ht hw hc, iterate_succ_apply']
  exact key _ _ (rn_eq ht hw hc c G board i)

theorem φ_g (j : Fin (rn (view c G board i))) :
    φ c G board i (rg _ j) = pred w (φ c G board i j) := by
  have hn := (c i).1.pos
  show (succ w)^[(j.val + rn (view c G board i) - 1) % rn (view c G board i)] (c i).1 =
    pred w ((succ w)^[j.val] (c i).1)
  have key : ∀ a m, m = w.n → (succ w)^[(a + m - 1) % m] (c i).1 =
      pred w ((succ w)^[a] (c i).1) := by
    intro a m hm
    subst hm
    rw [iter_mod ht hw hc]
    have h1 : (succ w)^[a] (c i).1 = (succ w)^[a + w.n - 1 + 1] (c i).1 := by
      rw [show a + w.n - 1 + 1 = w.n + a by omega, iterate_add_apply, iterate_n ht hw hc]
    rw [h1, pred_iterate ht hw hc]
  exact key _ _ (rn_eq ht hw hc c G board i)

theorem rW_eq (j : Fin (rn (view c G board i))) :
    rW _ j = min 2 (cnt (pos c) (φ c G board i j)) := by
  have hj : j.val < w.n := by
    have h1 := j.isLt; have h2 := rn_eq ht hw hc c G board i; omega
  rw [cnt_eq]
  unfold rW
  split_ifs with h0
  · show min 2 (capAgentsAt w c (c i).1).card = _
    simp [φ, h0]
  · rw [ring_fst ht hw hc c G board i (by omega), show j.val - 1 + 1 = j.val by omega]
    rfl

theorem rE_iff (j : Fin (rn (view c G board i))) :
    rE _ j ↔ Ed G (φ c G board i j) := by
  have hj : j.val < w.n := by
    have h1 := j.isLt; have h2 := rn_eq ht hw hc c G board i; omega
  have hrn := rn_eq ht hw hc c G board i
  unfold rE Ed φ
  split_ifs with h
  · rw [ring_snd ht hw hc c G board i (by omega), iterate_succ_apply']
  · have hjn : j.val = w.n - 1 := by omega
    have hD : 1 < w.D := by have := two_le_D ht hw (c i).1; omega
    have hpred : (succ w)^[j.val] (c i).1 = pred w (c i).1 := by
      have := pred_iterate ht hw hc (c i).1 j.val
      rw [show j.val + 1 = w.n by omega, iterate_n ht hw hc] at this
      exact this.symm
    rw [hpred, succ_pred ht hw hc]
    constructor
    · rintro ⟨h', hp⟩
      exact ((present_one ht hw c G board i h').1 hp).symm
    · intro h'
      exact ⟨hD, (present_one ht hw c G board i hD).2 h'.symm⟩

theorem rel_W (j : Fin (rn (view c G board i))) :
    (rW _ j = 0 ↔ cnt (pos c) (φ c G board i j) = 0) ∧
      (rW _ j = 1 ↔ cnt (pos c) (φ c G board i j) = 1) ∧
      (2 ≤ rW _ j ↔ 2 ≤ cnt (pos c) (φ c G board i j)) := by
  rw [rW_eq ht hw hc]
  omega

omit ht hw hc in
theorem leastHere_iff :
    leastHere (view c G board i) ↔ DynRingRound.IsLeast (pos c) (keyF c) i := by
  unfold leastHere DynRingRound.IsLeast keyF
  show (∀ l ∈ capLightsAt w c (c i).1 i, key (c i).2 ≤ key l) ↔ _
  constructor
  · intro h j hj
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · apply h
      simp only [capLightsAt, Multiset.mem_map, Finset.mem_val, Finset.mem_filter]
      exact ⟨j, ⟨by simpa [capAgentsAt] using hj, hji⟩, rfl⟩
  · intro h l hl
    simp only [capLightsAt, Multiset.mem_map, Finset.mem_val, Finset.mem_filter] at hl
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hl
    exact h j (by simpa [capAgentsAt] using hj)

/-- **The agent's direction is the rule's, on the whole configuration.** -/
theorem relDir_eq :
    relDir (view c G board i) = dirOf (succ w) (pred w) (Ed G) (pos c) (keyF c) i := by
  have h0 : φ c G board i (r0 _) = (c i).1 := rfl
  have e1 := (rel_W ht hw hc c G board i (r0 _)).2.1
  have e2 := (rel_W ht hw hc c G board i (r0 _)).2.2
  have e3 := inCw_transport (φ c G board i) (φ_f ht hw hc c G board i) (φ_g ht hw hc c G board i)
    (rel_W ht hw hc c G board i) (rE_iff ht hw hc c G board i) (r0 _)
  have e4 := inAcw_transport (φ c G board i) (φ_f ht hw hc c G board i)
    (φ_g ht hw hc c G board i) (rel_W ht hw hc c G board i) (rE_iff ht hw hc c G board i) (r0 _)
  have e5 : (∃ d, GoodCw (rf _) (rW _) (rE _) (r0 (view c G board i)) d) ↔
      ∃ d, GoodCw (succ w) (cnt (pos c)) (Ed G) (pos c i) d :=
    exists_congr fun d => goodCw_transport (φ c G board i) (φ_f ht hw hc c G board i)
      (φ_g ht hw hc c G board i) (rel_W ht hw hc c G board i) (rE_iff ht hw hc c G board i) _ d
  have e6 : (∃ d, GoodAcw (rg _) (rW _) (rE _) (r0 (view c G board i)) d) ↔
      ∃ d, GoodAcw (pred w) (cnt (pos c)) (Ed G) (pos c i) d :=
    exists_congr fun d => goodAcw_transport (φ c G board i) (φ_f ht hw hc c G board i)
      (φ_g ht hw hc c G board i) (rel_W ht hw hc c G board i) (rE_iff ht hw hc c G board i) _ d
  have e7 := leastHere_iff c G board i
  rw [h0] at e1 e2 e3 e4
  simp only [pos] at e1 e2 e3 e4 e5 e6 e7 ⊢
  unfold relDir dirOf
  split_ifs <;> simp_all

/-- **The agent's move is the rule's move.** -/
theorem move_eq :
    capMove w G (c i).1 (act (view c G board i)) =
      next (succ w) (pred w) (Ed G) (pos c) (keyF c) i := by
  classical
  have hD : 1 < w.D := by have := two_le_D ht hw (c i).1; omega
  have hdeg := degree_two ht hw (c i).1
  unfold act next
  rw [relDir_eq ht hw hc]
  cases hdir : dirOf (succ w) (pred w) (Ed G) (pos c) (keyF c) i with
  | stay => rfl
  | cw =>
    simp only [dite_eq_left (show 0 < w.D by omega)]
    unfold capMove Ed
    simp only [hdeg, ← succ_eq ht hw]
    by_cases h : G.Adj (c i).1 (succ w (c i).1) <;> simp [h]
  | ccw =>
    simp only [dite_eq_left hD]
    unfold capMove Ed
    simp only [hdeg, ← pred_eq ht hw, succ_pred ht hw hc]
    by_cases h : G.Adj (c i).1 (pred w (c i).1)
    · simp [h, h.symm, pos]
    · have h' : ¬ G.Adj (pred w (c i).1) (c i).1 := fun h' => h h'.symm
      simp [h, h', pos]

end decode

end MobilityMatters.Survey.Dispersion.DynRingSolver
