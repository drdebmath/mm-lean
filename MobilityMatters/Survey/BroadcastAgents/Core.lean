module

public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicRing
public import MobilityMatters.Formalization.Claims.BroadcastAgents.DynamicComplete
public import MobilityMatters.Formalization.Claims.BroadcastAgents.Static
public import MobilityMatters.Formalization.Claims.BroadcastAgents.DynamicRing
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Fixed-team broadcast arguments

These are the legacy per-team algorithms and proofs. `TeamShapes` transfers them to
one input-team program and the generated `assembleT` models. The old shape audits
below concern the legacy model only.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Core

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-! ## The two-agent algorithm `meetAlg` -/

/-- The step of `meetAlg`. -/
noncomputable def meetStep (n : ℕ) (_G : SimpleGraph (Fin n)) (o : Obs n 2)
    (_past : List (Obs n 2)) (i : Fin 2) : Fin n := by
  classical
  exact
    if o.snap.Adj (o.pos 1) (o.pos 0) then o.pos 0
    else if hc : ∃ c, o.snap.Adj (o.pos 0) c ∧ o.snap.Adj (o.pos 1) c then hc.choose
    else if i = 0 then o.pos 0
    else if hw : ∃ v, o.snap.Adj (o.pos 1) v ∧ o.snap.dist v (o.pos 0) < o.snap.dist (o.pos 1) (o.pos 0)
      then hw.choose
    else o.pos 1

/-- **The algorithm `meetAlg`**: two agents, the step `meetStep`. -/
@[reducible] noncomputable def meetAlg : BAlgorithm where
  agents := 2
  two_le := le_rfl
  step := meetStep

/-- The two agents of `meetAlg` meet when they are adjacent or have a common neighbour in the
snapshot. -/
theorem meet_next_eq {n : ℕ} (G H : SimpleGraph (Fin n)) (s : BState n meetAlg.agents)
    (h : H.Adj (s.pos 1) (s.pos 0) ∨ ∃ c, H.Adj (s.pos 0) c ∧ H.Adj (s.pos 1) c) :
    (s.next meetAlg G H).pos 0 = (s.next meetAlg G H).pos 1 := by
  classical
  simp only [BState.next, meetAlg, meetStep]
  by_cases hadj : H.Adj (s.pos 1) (s.pos 0)
  · simp only [hadj, if_true, moveTo_self]
    exact (moveTo_of_adj hadj).symm
  · have hc : ∃ c, H.Adj (s.pos 0) c ∧ H.Adj (s.pos 1) c := h.resolve_left hadj
    simp only [hadj, if_false, dif_pos hc]
    rw [moveTo_of_adj hc.choose_spec.1, moveTo_of_adj hc.choose_spec.2]

/-- In a connected snapshot two distinct nodes `b ≠ a` have a neighbour of `b` closer to `a`. -/
theorem exists_closer {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) {a b : Fin n}
    (hab : b ≠ a) : ∃ v, H.Adj b v ∧ H.dist v a < H.dist b a := by
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist b a
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ v _ hadj q =>
    refine ⟨v, hadj, ?_⟩
    have hq : H.dist v a ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- **One round of `meetAlg`**: in a connected snapshot, two agents on distinct nodes either
meet, or the source agent stays and the ignorant agent gets strictly closer to it. -/
theorem meet_next {n : ℕ} (G H : SimpleGraph (Fin n)) (hH : H.Connected)
    (s : BState n meetAlg.agents) (hne : s.pos 1 ≠ s.pos 0) :
    (s.next meetAlg G H).pos 0 = (s.next meetAlg G H).pos 1 ∨
      ((s.next meetAlg G H).pos 0 = s.pos 0 ∧
        H.dist ((s.next meetAlg G H).pos 1) (s.pos 0) < H.dist (s.pos 1) (s.pos 0)) := by
  classical
  by_cases h : H.Adj (s.pos 1) (s.pos 0) ∨ ∃ c, H.Adj (s.pos 0) c ∧ H.Adj (s.pos 1) c
  · exact Or.inl (meet_next_eq G H s h)
  · right
    push Not at h
    obtain ⟨hadj, hc⟩ := h
    have hc' : ¬ ∃ c, H.Adj (s.pos 0) c ∧ H.Adj (s.pos 1) c := by
      rintro ⟨c, h1, h2⟩; exact hc c h1 h2
    have hw := exists_closer hH hne
    simp only [BState.next, meetAlg, meetStep, hadj, if_false, dif_neg hc', dif_pos hw]
    refine ⟨by simp, ?_⟩
    simp only [show ((1 : Fin 2) = 0) = False from by decide, if_false]
    rw [moveTo_of_adj hw.choose_spec.1]
    exact hw.choose_spec.2

/-- Two agents on one node, the source informed: broadcast holds. -/
theorem meet_broadcast {n : ℕ} (G H : SimpleGraph (Fin n)) (s : BState n meetAlg.agents)
    (h0 : s.informed 0) (heq : (s.next meetAlg G H).pos 0 = (s.next meetAlg G H).pos 1) :
    Broadcast (s.next meetAlg G H) := by
  intro i
  have h0' : s.informed (0 : Fin 2) := h0
  fin_cases i
  · exact Or.inl h0
  · exact Or.inr ⟨0, h0', heq⟩

/-- The run's round `r + 1`. -/
theorem run_succ (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents) (r : ℕ) :
    run alg G start adv (r + 1) =
      (run alg G start adv r).next alg G (adv (run alg G start adv r)) := rfl

/-- **`meetAlg` broadcasts against every adversary whose snapshots are connected and equal to
`G`** (a static graph), from two distinct nodes. -/
theorem meet_static_run {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (start : Fin meetAlg.agents → Fin n) (hstart : start 1 ≠ start 0)
    (adv : BAdversary n meetAlg.agents) (hadv : ∀ s, adv s = G) :
    ∃ r, Broadcast (run meetAlg G start adv r) := by
  classical
  -- invariant: broadcast, or the two agents on distinct nodes
  suffices key : ∀ d r, (Broadcast (run meetAlg G start adv r) ∨
      (run meetAlg G start adv r).pos 1 ≠ (run meetAlg G start adv r).pos 0) →
      G.dist ((run meetAlg G start adv r).pos 1) ((run meetAlg G start adv r).pos 0) ≤ d →
      ∃ r', Broadcast (run meetAlg G start adv r') from
    key _ 0 (Or.inr hstart) le_rfl
  intro d
  induction d with
  | zero =>
    intro r hinv hd
    rcases hinv with hb | hne
    · exact ⟨r, hb⟩
    · have := hG.pos_dist_of_ne hne; omega
  | succ d ih =>
    intro r hinv hd
    rcases hinv with hb | hne
    · exact ⟨r, hb⟩
    · set s := run meetAlg G start adv r with hs
      have hstep := meet_next G G hG s hne
      have hrun : run meetAlg G start adv (r + 1) = s.next meetAlg G G := by
        rw [run_succ, hadv]
      have h0 : s.informed 0 := run_informed_zero meetAlg G start adv 0 rfl r
      rcases hstep with heq | ⟨hpos0, hlt⟩
      · exact ⟨r + 1, by rw [hrun]; exact meet_broadcast G G s h0 heq⟩
      · by_cases heq : (s.next meetAlg G G).pos 0 = (s.next meetAlg G G).pos 1
        · exact ⟨r + 1, by rw [hrun]; exact meet_broadcast G G s h0 heq⟩
        · refine ih (r + 1) (Or.inr ?_) ?_
          · rw [hrun]; exact fun h => heq h.symm
          · rw [hrun, hpos0]; omega

/-- **`meetAlg` broadcasts within the distance of its two agents** (6 Nov 2026), against the
static adversary on a connected graph: every round the agents meet, or the ignorant agent gets
one edge closer to the source agent, which stays ([Das2026Broadcast], Observation 3.1). -/
theorem meet_static_time {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (start : Fin meetAlg.agents → Fin n) (hstart : start 1 ≠ start 0)
    (adv : BAdversary n meetAlg.agents) (hadv : ∀ s, adv s = G) :
    ∃ r ≤ G.dist (start 1) (start 0), Broadcast (run meetAlg G start adv r) := by
  classical
  suffices key : ∀ d r, (Broadcast (run meetAlg G start adv r) ∨
      (run meetAlg G start adv r).pos 1 ≠ (run meetAlg G start adv r).pos 0) →
      G.dist ((run meetAlg G start adv r).pos 1) ((run meetAlg G start adv r).pos 0) ≤ d →
      ∃ r' ≤ r + d, Broadcast (run meetAlg G start adv r') by
    obtain ⟨r', hr', hb⟩ := key _ 0 (Or.inr hstart) le_rfl
    exact ⟨r', le_of_le_of_eq hr' (Nat.zero_add _), hb⟩
  intro d
  induction d with
  | zero =>
    intro r hinv hd
    rcases hinv with hb | hne
    · exact ⟨r, by omega, hb⟩
    · have := hG.pos_dist_of_ne hne; omega
  | succ d ih =>
    intro r hinv hd
    rcases hinv with hb | hne
    · exact ⟨r, by omega, hb⟩
    · set s := run meetAlg G start adv r with hs
      have hstep := meet_next G G hG s hne
      have hrun : run meetAlg G start adv (r + 1) = s.next meetAlg G G := by
        rw [run_succ, hadv]
      have h0 : s.informed 0 := run_informed_zero meetAlg G start adv 0 rfl r
      rcases hstep with heq | ⟨hpos0, hlt⟩
      · exact ⟨r + 1, by omega, by rw [hrun]; exact meet_broadcast G G s h0 heq⟩
      · by_cases heq : (s.next meetAlg G G).pos 0 = (s.next meetAlg G G).pos 1
        · exact ⟨r + 1, by omega, by rw [hrun]; exact meet_broadcast G G s h0 heq⟩
        · obtain ⟨r', hr', hb⟩ := ih (r + 1) (Or.inr (by rw [hrun]; exact fun h => heq h.symm))
            (by rw [hrun, hpos0]; omega)
          exact ⟨r', by omega, hb⟩

/-- **The time of `meetAlg` is at most the diameter** (6 Nov 2026) on every admitted instance
of a static variant, and it is a uniform bound there. -/
theorem meet_time_le_diameter (ax : BroadcastAxes) (hdyn : ax.dynamics = .static)
    (w : BInstance) (hw : w.team = meetAlg.agents ∧ InstanceOk ax w) :
    (assemble ax broadcastGoal).timeBounded meetAlg w ∧
      (assemble ax broadcastGoal).time meetAlg w ≤ (assemble ax broadcastGoal).diameter w := by
  classical
  obtain ⟨hteam, hok⟩ := hw
  obtain ⟨hG, -, -, hinj⟩ := hok
  have hne : startOf meetAlg w hteam.symm 1 ≠ startOf meetAlg w hteam.symm 0 := by
    intro h
    have := Fin.cast_injective _ (hinj h)
    exact absurd this (by decide)
  have htb : TimeBound ax meetAlg w hteam.symm (graphDiameter w.G) := by
    intro adv hadv
    obtain ⟨r, hr, hb⟩ := meet_static_time w.G hG _ hne adv (fun s => (hadv s).2.2 hdyn)
    exact ⟨r, le_trans hr (dist_le_graphDiameter hG _ _), hb⟩
  refine ⟨⟨hteam.symm, _, htb⟩, ?_⟩
  change instanceTime ax meetAlg w ≤ graphDiameter w.G
  unfold instanceTime
  rw [dite_cond_eq_true (eq_true hteam.symm), dite_cond_eq_true (eq_true ⟨_, htb⟩)]
  exact Nat.find_min' _ htb

/-- **`meetAlg` solves every instance of a static variant.** -/
theorem meet_solves_static (ax : BroadcastAxes) (hdyn : ax.dynamics = .static)
    (w : BInstance) (hw : w.team = meetAlg.agents ∧ InstanceOk ax w) :
    BSolves ax meetAlg w := by
  obtain ⟨hteam, hok⟩ := hw
  refine ⟨hok, hteam.symm, fun adv hadv => ?_⟩
  obtain ⟨hG, -, -, hinj⟩ := hok
  refine meet_static_run w.G hG _ ?_ adv (fun s => (hadv s).2.2 hdyn)
  intro h
  have := Fin.cast_injective _ (hinj h)
  exact absurd this (by decide)

/-- The complete graph `K₃` with two agents on the nodes `0` and `1`. -/
def k3Instance : BInstance := ⟨3, ⊤, 2, fun i => ⟨i.val, by omega⟩⟩

/-- The start of `k3Instance` is injective: its two agents start on distinct nodes (`0` and `1`). -/
theorem k3Instance_injective : Function.Injective k3Instance.start := by
  intro i j h
  exact Fin.ext (congrArg Fin.val h :)

/-- `K₃` with two agents is an admitted instance of `meetAlg` in every variant whose topology
it has. -/
theorem k3_admitted (ax : BroadcastAxes) (htop : ax.topology.holds (⊤ : SimpleGraph (Fin 3))) :
    ∃ w, (assemble ax broadcastGoal).admits meetAlg w :=
  ⟨k3Instance, rfl, SimpleGraph.connected_top (V := Fin 3), htop, le_rfl, k3Instance_injective⟩

/-! ## The obligations of the variant `static` -/

/-- **[Das2026Broadcast], Observation 3.1 (2 agents), over the assembled model of the variant
`static`**: `meetAlg` uses two agents and solves every admitted instance.  The generated row
leaves the time unconstrained (the survey's `O(D)` was not read off). -/
theorem obligation_Das2026Broadcast_static_0_assembled (ax : BroadcastAxes)
    (hdyn : ax.dynamics = .static) (htop : ax.topology = .arbitrary)
    (hA : (assemble ax broadcastGoal).assumptions = Claims.broadcast_agents.assumptions_static) :
    Claim (assemble ax broadcastGoal) (Bound.atMost (fun _ => 2)) .finite .finite .finite :=
  ⟨meetAlg, fun _ => le_rfl, trivial, trivial, trivial, k3_admitted ax (by rw [htop]; trivial),
    fun w hw => meet_solves_static ax hdyn w hw⟩

/-- **The agent complexity of the variant `static` is 2**, over the assembled model.  The
upper half is `meetAlg`; the lower half is the problem's own `k ≥ 2` (`BAlgorithm.two_le`:
a team is a source agent and at least one ignorant agent), so it holds by the definition of
the family and is not a lower-bound argument. -/
theorem obligation_optimal_agents_static_assembled (ax : BroadcastAxes)
    (hdyn : ax.dynamics = .static) (htop : ax.topology = .arbitrary)
    (hA : (assemble ax broadcastGoal).assumptions = Claims.broadcast_agents.assumptions_static) :
    AgentComplexityIs (assemble ax broadcastGoal) 2 :=
  ⟨⟨meetAlg, le_rfl, k3_admitted ax (by rw [htop]; trivial),
      fun w hw => meet_solves_static ax hdyn w hw⟩,
    fun alg _ => alg.two_le⟩

/-! ## Three nodes: `meetAlg` always meets in one round (non-vacuity) -/

/-- A node with a different reachable node has a neighbour. -/
theorem exists_adj_of_reachable {n : ℕ} {H : SimpleGraph (Fin n)} {a b : Fin n}
    (h : H.Reachable a b) (hab : a ≠ b) : ∃ y, H.Adj a y := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, hadj⟩

/-- On three nodes, two distinct nodes of a connected graph are adjacent or have a common
neighbour. -/
theorem three_adj_or_common {H : SimpleGraph (Fin 3)} (hH : H.Connected) {a b : Fin 3}
    (hab : b ≠ a) : H.Adj b a ∨ ∃ c, H.Adj a c ∧ H.Adj b c := by
  by_cases h : H.Adj b a
  · exact Or.inl h
  · right
    obtain ⟨y, hy⟩ := exists_adj_of_reachable (hH.preconnected a b) (Ne.symm hab)
    obtain ⟨z, hz⟩ := exists_adj_of_reachable (hH.preconnected b a) hab
    have hya : y ≠ a := hy.ne.symm
    have hyb : y ≠ b := fun e => h (e ▸ hy.symm)
    have hzb : z ≠ b := hz.ne.symm
    have hza : z ≠ a := fun e => h (e ▸ hz)
    have hyz : y = z := by
      apply Fin.ext
      have := a.isLt; have := b.isLt; have := y.isLt; have := z.isLt
      have h1 : y.val ≠ a.val := fun e => hya (Fin.ext e)
      have h2 : y.val ≠ b.val := fun e => hyb (Fin.ext e)
      have h3 : z.val ≠ a.val := fun e => hza (Fin.ext e)
      have h4 : z.val ≠ b.val := fun e => hzb (Fin.ext e)
      have h5 : b.val ≠ a.val := fun e => hab (Fin.ext e)
      omega
    exact ⟨y, hy, hyz ▸ hz⟩

/-- **`meetAlg` solves every instance on three nodes, whatever the dynamics**: the agents
meet in the first round. -/
theorem meet_solves_three (ax : BroadcastAxes) (w : BInstance) (hn : w.n = 3)
    (hw : w.team = meetAlg.agents ∧ InstanceOk ax w) : BSolves ax meetAlg w := by
  obtain ⟨hteam, hok⟩ := hw
  refine ⟨hok, hteam.symm, fun adv hadv => ⟨1, ?_⟩⟩
  obtain ⟨-, -, -, hinj⟩ := hok
  obtain ⟨n, G, team, start⟩ := w
  simp only at hn hteam hinj ⊢
  subst hn
  set s := initState (startOf meetAlg ⟨3, G, team, start⟩ hteam.symm)
  have hne : s.pos 1 ≠ s.pos 0 := by
    intro h
    have := Fin.cast_injective _ (hinj h)
    exact absurd this (by decide)
  have hrun : run meetAlg G (startOf meetAlg ⟨3, G, team, start⟩ hteam.symm) adv 1 =
      s.next meetAlg G (adv s) := rfl
  rw [hrun]
  exact meet_broadcast G (adv s) s rfl
    (meet_next_eq G (adv s) s (three_adj_or_common (hadv s).2.1 hne))

/-! ## The obligations of the variant `dynamic-complete` -/

/-- The spanning tree of the adversary: `a – u`, `u – r`, and `r` joined to every other node. -/
def tree3 {n : ℕ} (a u r : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => (x = a ∧ y = u) ∨ (x = u ∧ y = r) ∨ (x = r ∧ y ≠ a ∧ y ≠ u)

/-- For three distinct nodes `a`, `u`, `r`, the graph `tree3 a u r` is connected: every node reaches `r` (`a` through `u`, `u` directly, every other node directly). -/
theorem tree3_connected {n : ℕ} {a u r : Fin n} (hau : a ≠ u) (har : a ≠ r) (hur : u ≠ r) :
    (tree3 a u r).Connected := by
  have hr : ∀ x, (tree3 a u r).Reachable x r := by
    intro x
    have hur' : (tree3 a u r).Adj u r := by
      rw [tree3, SimpleGraph.fromRel_adj]; exact ⟨hur, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    by_cases hxr : x = r
    · subst hxr; rfl
    by_cases hxu : x = u
    · subst hxu; exact hur'.reachable
    by_cases hxa : x = a
    · subst hxa
      have hau' : (tree3 x u r).Adj x u := by
        rw [tree3, SimpleGraph.fromRel_adj]; exact ⟨hau, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      exact hau'.reachable.trans hur'.reachable
    · have : (tree3 a u r).Adj x r := by
        rw [tree3, SimpleGraph.fromRel_adj]
        exact ⟨hxr, Or.inr (Or.inr (Or.inr ⟨rfl, hxa, hxu⟩))⟩
      exact this.reachable
  haveI : Nonempty (Fin n) := ⟨a⟩
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

/-- In `tree3 a u r` with `a ≠ u` and `a ≠ r`, the only neighbour of `a` is `u`. -/
theorem tree3_adj_a {n : ℕ} {a u r y : Fin n} (hau : a ≠ u) (har : a ≠ r)
    (h : (tree3 a u r).Adj a y) : y = u := by
  rw [tree3, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, h⟩
  rcases h with (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) | (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩)
  · exact h
  · exact absurd h hau
  · exact absurd h har
  · exact absurd h hau
  · exact absurd h har
  · exact absurd rfl h

/-- In `tree3 a u r`, a node `x` different from `a`, `u` and `r` has `r` as its only neighbour. -/
theorem tree3_adj_other {n : ℕ} {a u r x y : Fin n} (hxa : x ≠ a) (hxu : x ≠ u) (hxr : x ≠ r)
    (h : (tree3 a u r).Adj x y) : y = r := by
  rw [tree3, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, h⟩
  rcases h with (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) | (⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩)
  · exact absurd h hxa
  · exact absurd h hxu
  · exact absurd h hxr
  · exact absurd h hxu
  · exact absurd h hxr
  · exact h

/-- Two distinct nodes that no agent occupies, when at most `n - 2` agents are on the
graph. -/
def TwoFree {n k : ℕ} (pos : Fin k → Fin n) : Prop :=
  ∃ u r : Fin n, u ≠ r ∧ (∀ i, pos i ≠ u) ∧ (∀ i, pos i ≠ r)

/-- When `k + 2 ≤ n`, every placement `pos` of `k` agents on `n` nodes leaves two distinct nodes that no agent occupies (`TwoFree pos`): the occupied nodes are at most `k`. -/
theorem twoFree_of_le {n k : ℕ} (pos : Fin k → Fin n) (hk : k + 2 ≤ n) : TwoFree pos := by
  classical
  set occ := Finset.univ.image pos
  have hocc : occ.card ≤ k := by
    calc occ.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hfree : 1 < (Finset.univ \ occ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu, r, hr, hur⟩ := Finset.one_lt_card.1 hfree
  refine ⟨u, r, hur, fun i h => ?_, fun i h => ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
    exact hu (h ▸ Finset.mem_image_of_mem pos (Finset.mem_univ i))
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr
    exact hr (h ▸ Finset.mem_image_of_mem pos (Finset.mem_univ i))

/-- The adversary of [Das2026Broadcast], Lemma 6.1, on the complete graph. -/
noncomputable def completeAdv {n k : ℕ} (i0 : Fin k) : BAdversary n k := fun s => by
  classical
  exact if hx : TwoFree s.pos then
      tree3 (s.pos i0) hx.choose hx.choose_spec.choose
    else ⊤

/-- The adversary is admissible on the complete graph of `n ≥ 1` nodes. -/
theorem completeAdv_ok (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval)
    {n k : ℕ} (hn : 1 ≤ n) (i0 : Fin k) :
    AdvOk ax (⊤ : SimpleGraph (Fin n)) (completeAdv i0) := by
  classical
  intro s
  refine ⟨le_top, ?_, fun h => absurd (hdyn.symm.trans h) (by decide)⟩
  unfold completeAdv
  split_ifs with hx
  · obtain ⟨hur, hu, hr⟩ := hx.choose_spec.choose_spec
    exact tree3_connected (hu i0) (hr i0) hur
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact SimpleGraph.connected_top

/-- The invariant of the adversary's strategy: only the source agent `i0` is informed, and it
is alone on its node. -/
def SourceAlone {n k : ℕ} (i0 : Fin k) (s : BState n k) : Prop :=
  (∀ i, s.informed i ↔ i = i0) ∧ ∀ i, i ≠ i0 → s.pos i ≠ s.pos i0

/-- **The adversary keeps the invariant** when at most `n - 2` agents are on the graph. -/
theorem sourceAlone_next (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (hk : alg.agents + 2 ≤ n) (i0 : Fin alg.agents) (s : BState n alg.agents)
    (hs : SourceAlone i0 s) : SourceAlone i0 (s.next alg G (completeAdv i0 s)) := by
  classical
  have hx : TwoFree s.pos := twoFree_of_le s.pos hk
  have hadv : completeAdv i0 s = tree3 (s.pos i0) hx.choose hx.choose_spec.choose := by
    unfold completeAdv; rw [dif_pos hx]
  obtain ⟨hur, hu, hr⟩ := hx.choose_spec.choose_spec
  set u := hx.choose
  set r := hx.choose_spec.choose
  set a := s.pos i0
  obtain ⟨hinf, hpos⟩ := hs
  -- where the agents can go
  have hsrc : (s.next alg G (completeAdv i0 s)).pos i0 = a ∨
      (s.next alg G (completeAdv i0 s)).pos i0 = u := by
    simp only [BState.next]
    rw [hadv]
    rcases moveTo_cases (tree3 a u r) a (alg.step n G ⟨tree3 a u r, s.pos, s.informed⟩ s.hist i0)
      with ⟨hadj, heq⟩ | heq
    · right; rw [heq]; exact tree3_adj_a (hu i0) (hr i0) hadj
    · left; exact heq
  have hoth : ∀ i, i ≠ i0 → ((s.next alg G (completeAdv i0 s)).pos i = s.pos i ∨
      (s.next alg G (completeAdv i0 s)).pos i = r) := by
    intro i hi
    simp only [BState.next]
    rw [hadv]
    rcases moveTo_cases (tree3 a u r) (s.pos i)
        (alg.step n G ⟨tree3 a u r, s.pos, s.informed⟩ s.hist i) with ⟨hadj, heq⟩ | heq
    · right; rw [heq]; exact tree3_adj_other (hpos i hi) (hu i) (hr i) hadj
    · left; exact heq
  have hsep : ∀ i, i ≠ i0 →
      (s.next alg G (completeAdv i0 s)).pos i ≠ (s.next alg G (completeAdv i0 s)).pos i0 := by
    intro i hi
    have hxa := hpos i hi
    rcases hoth i hi with h1 | h1 <;> rcases hsrc with h2 | h2 <;> rw [h1, h2]
    · exact hxa
    · exact hu i
    · exact fun e => hr i0 e.symm
    · exact fun e => hur e.symm
  refine ⟨fun i => ?_, hsep⟩
  constructor
  · rintro (h | ⟨j, hj, hji⟩)
    · exact (hinf i).1 h
    · have hj0 : j = i0 := (hinf j).1 hj
      subst hj0
      by_contra hi
      exact hsep i hi hji.symm
  · rintro rfl
    exact Or.inl ((hinf _).2 rfl)

/-- **[Das2026Broadcast], Theorem 6.1, over the assembled model of `dynamic-complete`**: on
the complete graph of `n` nodes, no algorithm with fewer than `n - 1` agents solves the
instance, from **every** dispersed start.  (The generated row is per instance and has no
`admits` guard; `BSolves` contains the well-formedness of the instance.) -/
theorem obligation_lb_Das2026Broadcast_dynamic_complete_0_assembled (ax : BroadcastAxes)
    (hdyn : ax.dynamics = .oneInterval) (htop : ax.topology = .complete)
    (hA : (assemble ax broadcastGoal).assumptions =
      Claims.broadcast_agents.assumptions_dynamic_complete) :
    ∀ alg w, (assemble ax broadcastGoal).agents alg < (assemble ax broadcastGoal).size w - 1 → ¬ (assemble ax broadcastGoal).Solves alg w := by
  intro alg w hlt hsol
  obtain ⟨hok, hteam, hall⟩ := hsol
  obtain ⟨-, htopo, -, hinj⟩ := hok
  have hG : w.G = ⊤ := by
    have h := htopo; rw [htop] at h; exact h
  have hlt' : alg.agents + 2 ≤ w.n := by
    have : alg.agents < w.n - 1 := hlt
    omega
  have h2 := alg.two_le
  let i0 : Fin alg.agents := ⟨0, by omega⟩
  let i1 : Fin alg.agents := ⟨1, by omega⟩
  have hok := completeAdv_ok (k := alg.agents) ax hdyn (n := w.n) (by omega) i0
  rw [← hG] at hok
  obtain ⟨r, hr⟩ := hall (completeAdv i0) hok
  -- the invariant holds in every round
  have hinv : ∀ t, SourceAlone i0 (run alg w.G (startOf alg w hteam) (completeAdv i0) t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩, fun i hi h => hi ?_⟩
      exact Fin.cast_injective _ (hinj h)
    | succ t ih => exact sourceAlone_next alg w.G hlt' i0 _ ih
  have h1 := ((hinv r).1 i1).1 (hr i1)
  exact absurd (congrArg Fin.val h1) (by simp [i0, i1])

/-- **The complete variant is not vacuous**: `K₃` with two agents on distinct nodes is an
admitted instance (`2 = n - 1` agents, so the lower bound does not apply) and `meetAlg`
solves it. -/
theorem complete_K3_solved (ax : BroadcastAxes) (htop : ax.topology = .complete) :
    ∃ w : BInstance, (assemble ax broadcastGoal).admits meetAlg w ∧
      (assemble ax broadcastGoal).Solves meetAlg w ∧ w.n = 3 := by
  have hw : k3Instance.team = meetAlg.agents ∧ InstanceOk ax k3Instance := by
    refine ⟨rfl, SimpleGraph.connected_top (V := Fin 3), ?_, le_rfl, k3Instance_injective⟩
    rw [htop]; rfl
  exact ⟨k3Instance, hw, meet_solves_three ax k3Instance rfl hw, rfl⟩

/-! ## Audit: the generated ring lower bound drops `n ≥ 5` -/

/-- The complete graph on three nodes is a ring. -/
theorem K3_isRing : IsRing (⊤ : SimpleGraph (Fin 3)) :=
  ⟨le_rfl, Equiv.refl _, by decide⟩

/-- **Audit, not a result**: the generated row `Needs agents 3` of `dynamic-ring` is per
instance and has lost the survey's precondition `n ≥ 5` ([Das2026Broadcast], Theorem 4.1:
two agents suffice on rings of fewer than five nodes).  On the ring of three nodes the
two-agent `meetAlg` succeeds, so the row is false as generated. -/
theorem ring_lb_generated_refuted_assembled (ax : BroadcastAxes) (htop : ax.topology = .ring)
    (hA : (assemble ax broadcastGoal).assumptions =
      Claims.broadcast_agents.assumptions_dynamic_ring) :
    ¬ Needs (assemble ax broadcastGoal) (fun alg _ => (assemble ax broadcastGoal).agents alg) 3 := by
  intro h
  have hw : k3Instance.team = meetAlg.agents ∧ InstanceOk ax k3Instance := by
    refine ⟨rfl, SimpleGraph.connected_top (V := Fin 3), ?_, le_rfl, k3Instance_injective⟩
    rw [htop]; exact K3_isRing
  exact h meetAlg k3Instance hw (by show 2 < 3 - 1 + 1; omega)
    (meet_solves_three ax k3Instance rfl hw)

/-! ## Rings of `n ≥ 5` nodes: two agents fail ([Das2026Broadcast], Theorem 4.1)

The adversary removes, in every round, the edge at the source agent's node on the shorter arc
towards the ignorant agent.  The longer arc has at least three edges when `n ≥ 5`, so the two
agents cannot meet in that round, and the invariant `SourceAlone` is kept. -/

theorem val_neg_one' {n : ℕ} (hn : 2 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  rw [ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one]

/-- For `n ≥ 3`, the value of `2 : ZMod n` is `2`. -/
theorem val_two' {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n).val = 2 := by
  rw [ZMod.val_two_eq_two_mod]; exact Nat.mod_eq_of_lt (by omega)

/-- For `n ≥ 3`, `2 ≠ 0` in `ZMod n`. -/
theorem two_ne_zero' {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h; have h2 := val_two' hn; rw [h, ZMod.val_zero] at h2; omega

/-- For `n ≥ 3`, the value of `-2 : ZMod n` is `n - 2`. -/
theorem val_neg_two' {n : ℕ} (hn : 3 ≤ n) : (-2 : ZMod n).val = n - 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.neg_val, if_neg (two_ne_zero' hn), val_two' hn]

/-- **No meeting in the normalised coordinates**: the source ends at `ea ∈ {0, -1}`, the
ignorant agent at `D + eb` with `eb ∈ {0, ±1}`, the ignorant agent is `D` ahead on the shorter
arc, and it cannot step onto the source across the removed edge. -/
theorem no_meet {n : ℕ} (hn : 5 ≤ n) (D ea eb : ZMod n) (hD0 : D ≠ 0) (hDv : 2 * D.val ≤ n)
    (hea : ea = 0 ∨ ea = -1) (heb : eb = 0 ∨ eb = 1 ∨ eb = -1) (hcut : D = 1 → D + eb ≠ 0) :
    ea ≠ D + eb := by
  intro h
  have h1 := val_neg_one' (n := n) (by omega)
  have h2 := val_neg_two' (n := n) (by omega)
  rcases hea with rfl | rfl <;> rcases heb with rfl | rfl | rfl
  · exact hD0 (by linear_combination -h)
  · have : D = -1 := by linear_combination -h
    rw [this, h1] at hDv; omega
  · have : D = 1 := by linear_combination -h
    exact hcut this (by rw [← h])
  · have : D = -1 := by linear_combination -h
    rw [this, h1] at hDv; omega
  · have : D = -2 := by linear_combination -h
    rw [this, h2] at hDv; omega
  · exact hD0 (by linear_combination -h)

/-- The ring with the edge `{c, c + s}` removed. -/
def cutRing {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n ≃ ZMod n) (c s : ZMod n) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ¬ ((f u = c ∧ f v = c + s) ∨ (f v = c ∧ f u = c + s))
  symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, fun h' => hc h'.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.irrefl h⟩

/-- A sign `s` with `s = 1` or `s = -1` in `ZMod n` satisfies `s * s = 1`. -/
theorem sign_sq {n : ℕ} {s : ZMod n} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> ring

/-- **The cut ring is connected**: it is a path. -/
theorem cutRing_connected {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)} {f : Fin n ≃ ZMod n}
    (hG : ∀ u v, G.Adj u v ↔ (f v = f u + 1 ∨ f u = f v + 1)) (c s : ZMod n)
    (hs : s = 1 ∨ s = -1) : (cutRing G f c s).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hss := sign_sq hs
  let x : ℕ → Fin n := fun j => f.symm (c - s * j)
  have hx : ∀ j, f (x j) = c - s * j := fun j => by simp [x]
  have step : ∀ j, j + 1 < n → (cutRing G f c s).Adj (x j) (x (j + 1)) := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [hG, hx, hx]; push_cast
      rcases hs with rfl | rfl
      · right; ring
      · left; ring
    · rw [hx, hx]; push_cast
      rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · have h3 : (2 : ZMod n) = 0 := by linear_combination s * (h1 - h2) - 2 * hss
        exact two_ne_zero' hn h3
      · have h3 : ((j + 1 : ℕ) : ZMod n) = 0 := by
          push_cast; linear_combination (-s) * h1 - ((j : ZMod n) + 1) * hss
        rw [ZMod.natCast_eq_zero_iff] at h3
        exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
  have reach : ∀ j, j < n → (cutRing G f c s).Reachable (x 0) (x j) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; exact (ih (by omega)).trans (step j hj).reachable
  have hall : ∀ v, (cutRing G f c s).Reachable (x 0) v := by
    intro v
    have hv : x (s * (c - f v)).val = v := by
      apply f.injective
      rw [hx, ZMod.natCast_zmod_val]
      linear_combination (-(c - f v)) * hss
    rw [← hv]
    exact reach _ (ZMod.val_lt _)
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- Where the agents can go in the cut ring. -/
theorem cutRing_move_src {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n ≃ ZMod n}
    (hG : ∀ u v, G.Adj u v ↔ (f v = f u + 1 ∨ f u = f v + 1)) {c s : ZMod n}
    (hs : s = 1 ∨ s = -1) {u t : Fin n} (hu : f u = c) (h : (cutRing G f c s).Adj u t) :
    f t = c - s := by
  obtain ⟨hadj, hcut⟩ := h
  rw [hG, hu] at hadj
  rcases hs with rfl | rfl <;> rcases hadj with h1 | h1
  · exact absurd (Or.inl ⟨hu, h1⟩) hcut
  · linear_combination -h1
  · rw [h1]; ring
  · exact absurd (Or.inl ⟨hu, by linear_combination -h1⟩) hcut

/-- A move of any agent in the cut ring: if `G` is the ring given by the coordinates `f` (`hG`) and `u – t` is an edge of `cutRing G f c s`, then `f t = f u ± 1`, and from the node with coordinate `c + s` the move cannot reach the node with coordinate `c` (that edge is removed). -/
theorem cutRing_move_other {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n ≃ ZMod n}
    (hG : ∀ u v, G.Adj u v ↔ (f v = f u + 1 ∨ f u = f v + 1)) {c s : ZMod n}
    {u t : Fin n} (h : (cutRing G f c s).Adj u t) :
    (f t = f u + 1 ∨ f t = f u - 1) ∧ (f u = c + s → f t ≠ c) := by
  obtain ⟨hadj, hcut⟩ := h
  rw [hG] at hadj
  refine ⟨hadj.imp id (fun h1 => by linear_combination -h1), fun hu ht => hcut (Or.inr ⟨ht, hu⟩)⟩

/-- **The invariant from separation**: if only `i0` is informed, and after the round every
other agent is on another node than `i0`, then only `i0` is informed after the round. -/
theorem sourceAlone_of_sep (alg : BAlgorithm) {n : ℕ} (G H : SimpleGraph (Fin n))
    (i0 : Fin alg.agents) (s : BState n alg.agents) (hinf : ∀ i, s.informed i ↔ i = i0)
    (hsep : ∀ i, i ≠ i0 → (s.next alg G H).pos i ≠ (s.next alg G H).pos i0) :
    SourceAlone i0 (s.next alg G H) := by
  refine ⟨fun i => ?_, hsep⟩
  constructor
  · rintro (h | ⟨j, hj, hji⟩)
    · exact (hinf i).1 h
    · have hj0 : j = i0 := (hinf j).1 hj
      subst hj0
      by_contra hi
      exact hsep i hi hji.symm
  · rintro rfl
    exact Or.inl ((hinf _).2 rfl)

/-- **Two agents never meet on a ring of `n ≥ 5` nodes** against the adversary that cuts the
edge at the source agent's node on the shorter arc ([Das2026Broadcast], Theorem 4.1). -/
theorem ring_two_agents_fail (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval)
    (htop : ax.topology = .ring) (alg : BAlgorithm) (h2 : alg.agents = 2) (w : BInstance)
    (hn : 5 ≤ w.n) : ¬ BSolves ax alg w := by
  classical
  rintro ⟨hok, hteam, hall⟩
  obtain ⟨hGc, htopo, -, hinj⟩ := hok
  rw [htop] at htopo
  obtain ⟨-, f, hG⟩ := htopo
  have : NeZero w.n := ⟨by omega⟩
  have : Fact (1 < w.n) := ⟨by omega⟩
  let i0 : Fin alg.agents := ⟨0, by omega⟩
  let i1 : Fin alg.agents := ⟨1, by omega⟩
  have hi1 : ∀ i, i ≠ i0 → i = i1 := fun i hi => by
    apply Fin.ext; have := i.isLt; have : i.val ≠ 0 := fun e => hi (Fin.ext e)
    show i.val = 1; omega
  let sgn : BState w.n alg.agents → ZMod w.n := fun st =>
    if 2 * (f (st.pos i1) - f (st.pos i0)).val ≤ w.n then 1 else -1
  have hsgn : ∀ st, sgn st = 1 ∨ sgn st = -1 := fun st => by
    by_cases h : 2 * (f (st.pos i1) - f (st.pos i0)).val ≤ w.n
    · left; simp [sgn, h]
    · right; simp [sgn, h]
  let adv : BAdversary w.n alg.agents := fun st => cutRing w.G f (f (st.pos i0)) (sgn st)
  have hadv : AdvOk ax w.G adv := fun st =>
    ⟨fun _ _ h => h.1, cutRing_connected (by omega) hG _ _ (hsgn st),
      fun h => absurd (hdyn.symm.trans h) (by decide)⟩
  obtain ⟨r, hr⟩ := hall adv hadv
  have hinv : ∀ t, SourceAlone i0 (run alg w.G (startOf alg w hteam) adv t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩, fun i hi h => hi ?_⟩
      exact Fin.cast_injective _ (hinj h)
    | succ t ih =>
      set st := run alg w.G (startOf alg w hteam) adv t
      show SourceAlone i0 (st.next alg w.G (adv st))
      refine sourceAlone_of_sep alg w.G (adv st) i0 st ih.1 (fun i hi => ?_)
      obtain rfl := hi1 i hi
      -- normalised coordinates
      set σ := sgn st with hσdef
      set c := f (st.pos i0)
      have hs : σ = 1 ∨ σ = -1 := hsgn st
      have hss := sign_sq hs
      set a' := (st.next alg w.G (adv st)).pos i0
      set b' := (st.next alg w.G (adv st)).pos i1
      have hne : st.pos i1 ≠ st.pos i0 := ih.2 i1 (by simp [i0, i1, Fin.ext_iff])
      -- the source agent
      have hea : σ * (f a' - c) = 0 ∨ σ * (f a' - c) = -1 := by
        rcases moveTo_cases (adv st) (st.pos i0)
          (alg.step w.n w.G ⟨adv st, st.pos, st.informed⟩ st.hist i0) with ⟨hadj, heq⟩ | heq
        · right
          have := cutRing_move_src hG hs rfl hadj
          show σ * (f (moveTo (adv st) (st.pos i0) _) - c) = -1
          rw [heq, this]; linear_combination -hss
        · left
          show σ * (f (moveTo (adv st) (st.pos i0) _) - c) = 0
          rw [heq]; ring
      -- the ignorant agent
      have hb : (σ * (f b' - f (st.pos i1)) = 0 ∨ σ * (f b' - f (st.pos i1)) = 1 ∨
          σ * (f b' - f (st.pos i1)) = -1) ∧ (f (st.pos i1) = c + σ → f b' ≠ c) := by
        rcases moveTo_cases (adv st) (st.pos i1)
          (alg.step w.n w.G ⟨adv st, st.pos, st.informed⟩ st.hist i1) with ⟨hadj, heq⟩ | heq
        · obtain ⟨hmv, hcut⟩ := cutRing_move_other hG hadj
          have hb' : b' = _ := heq
          refine ⟨?_, fun h => by rw [hb']; exact hcut h⟩
          rw [hb']
          rcases hmv with h1 | h1 <;> rw [h1]
          · rcases hs with h | h
            · right; left; rw [h]; ring
            · right; right; rw [h]; ring
          · rcases hs with h | h
            · right; right; rw [h]; ring
            · right; left; rw [h]; ring
        · have hb' : b' = st.pos i1 := heq
          refine ⟨Or.inl (by rw [hb']; ring), fun h e => ?_⟩
          rw [hb', h] at e
          have : σ = 0 := by linear_combination e
          rcases hs with h' | h' <;> rw [h'] at this
          · exact one_ne_zero this
          · exact one_ne_zero (neg_eq_zero.mp this)
      -- the shorter arc
      set D := σ * (f (st.pos i1) - c)
      have hD0 : D ≠ 0 := by
        intro h
        have : f (st.pos i1) = c := by linear_combination σ * h - (f (st.pos i1) - c) * hss
        exact hne (f.injective this)
      have hDv : 2 * D.val ≤ w.n := by
        by_cases hc : 2 * (f (st.pos i1) - c).val ≤ w.n
        · have : σ = 1 := by simp [hσdef, sgn, c, hc]
          simp only [D, this, one_mul]; exact hc
        · have : σ = -1 := by simp [hσdef, sgn, c, hc]
          have hδ : f (st.pos i1) - c ≠ 0 := fun e => hne (f.injective (by linear_combination e))
          simp only [D, this, neg_one_mul]
          rw [ZMod.neg_val, if_neg hδ]
          have := ZMod.val_lt (f (st.pos i1) - c)
          omega
      have hcut : D = 1 → D + σ * (f b' - f (st.pos i1)) ≠ 0 := by
        intro hD1 h
        have hb1 : f (st.pos i1) = c + σ := by
          linear_combination σ * hD1 - (f (st.pos i1) - c) * hss
        apply hb.2 hb1
        linear_combination σ * h - (f b' - c) * hss
      intro heq
      apply no_meet hn D _ _ hD0 hDv hea hb.1 hcut
      rw [heq]; ring
  have h1 := ((hinv r).1 i1).1 (hr i1)
  exact absurd (congrArg Fin.val h1) (by simp [i0, i1])

/-- **[Das2026Broadcast], Theorem 4.1, over the assembled model of `dynamic-ring`, on the rings
of `n ≥ 5` nodes** (the survey's precondition): no algorithm with fewer than three agents
solves an admitted instance on a ring of five or more nodes, from **every** dispersed start.
The generated row drops `n ≥ 5` and is false as generated (`ring_lb_generated_refuted`). -/
theorem obligation_lb_Das2026Broadcast_dynamic_ring_0_n_ge_5_assembled (ax : BroadcastAxes)
    (hdyn : ax.dynamics = .oneInterval) (htop : ax.topology = .ring) :
    ∀ alg w, (assemble ax broadcastGoal).admits alg w → 5 ≤ (assemble ax broadcastGoal).size w →
      (assemble ax broadcastGoal).agents alg < 3 → ¬ (assemble ax broadcastGoal).Solves alg w := by
  intro alg w _ hn hlt
  have := alg.two_le
  have hlt' : alg.agents < 3 := hlt
  exact ring_two_agents_fail ax hdyn htop alg (by omega) w hn

/-- The ring of five nodes. -/
def ring5 : SimpleGraph (Fin 5) where
  Adj u v := v = u + 1 ∨ u = v + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

/-- The adjacency of `ring5` in the form `IsRing` asks for, with the identity `Fin 5 ≃ ZMod 5` as coordinates: `u` and `v` are adjacent iff `v = u + 1` or `u = v + 1`. -/
theorem ring5_adj : ∀ u v : Fin 5, ring5.Adj u v ↔
    ((Equiv.refl (Fin 5) : Fin 5 ≃ ZMod 5) v = (Equiv.refl (Fin 5) : Fin 5 ≃ ZMod 5) u + 1 ∨
     (Equiv.refl (Fin 5) : Fin 5 ≃ ZMod 5) u = (Equiv.refl (Fin 5) : Fin 5 ≃ ZMod 5) v + 1) :=
  fun _ _ => Iff.rfl

/-- `ring5` is a ring (`IsRing`): five nodes, coordinates the identity, adjacency `ring5_adj`. -/
theorem ring5_isRing : IsRing ring5 := ⟨by norm_num, Equiv.refl _, ring5_adj⟩

/-- `ring5` is connected: it contains the connected cut ring `cutRing ring5 (Equiv.refl _) 0 1` (`cutRing_connected`). -/
theorem ring5_connected : ring5.Connected :=
  SimpleGraph.Connected.mono (G := cutRing ring5 (Equiv.refl (Fin 5) : Fin 5 ≃ ZMod 5) 0 1)
    (fun _ _ h => h.1) (cutRing_connected (by norm_num) ring5_adj 0 1 (Or.inl rfl))

/-- **The lower half of the agent complexity `3` of `dynamic-ring`**: every algorithm that
solves every admitted instance has at least three agents (a two-agent algorithm fails on the
ring of five nodes). -/
theorem ring_agents_lower_half_assembled (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval)
    (htop : ax.topology = .ring) (alg : BAlgorithm)
    (hsol : ∀ w, (assemble ax broadcastGoal).admits alg w →
      (assemble ax broadcastGoal).Solves alg w) :
    3 ≤ (assemble ax broadcastGoal).agents alg := by
  show 3 ≤ alg.agents
  by_contra hlt
  have h2 : alg.agents = 2 := by have := alg.two_le; omega
  let w : BInstance := ⟨5, ring5, alg.agents, fun i => ⟨i.val, by omega⟩⟩
  have hw : (assemble ax broadcastGoal).admits alg w := by
    refine ⟨rfl, ring5_connected, ?_, alg.two_le, ?_⟩
    · rw [htop]; exact ring5_isRing
    · intro i j h; exact Fin.ext (congrArg Fin.val h :)
  exact ring_two_agents_fail ax hdyn htop alg h2 w le_rfl (hsol w hw)

/-! ## Audit: the claims with an instance-dependent team are false by shape -/

/-- **Audit, not a result**: a `Claim` whose agent bound is `< 2` on the empty graph is false
in the assembled model, whatever the algorithm: `Bound.atMost f` quantifies over every world,
and every algorithm has at least two agents.  This is the shape of the generated rows
`n - 1` (`dynamic`, `dynamic-complete`) and `n - 3` (`dynamic-bipartite`, `dynamic-hypercube`,
`dynamic-grid`): the survey's bound is a function of `n` in the worst case over the graphs of
`n` nodes, and the team is a measure of the algorithm (pitfall: fixed team). -/
theorem claim_atMost_small_false (ax : BroadcastAxes) (f : BInstance → ℕ)
    (hf : f ⟨0, ⊥, 0, Fin.elim0⟩ < 2) (c b t : Bound BInstance) :
    ¬ Claim (assemble ax broadcastGoal) (Bound.atMost f) c b t := by
  rintro ⟨alg, ha, -⟩
  have h1 : alg.agents ≤ f ⟨0, ⊥, 0, Fin.elim0⟩ := ha _
  have := alg.two_le
  omega

/-! The ring algorithm below uses the legacy per-team model. -/
open MobilityMatters.Survey.BroadcastAgents.Models

/-- The legacy per-team assembled model of the variant `dynamic-ring`: `assemble axes_dynamic_ring broadcastGoal`. -/
noncomputable def legacyRing : Model := assemble axes_dynamic_ring broadcastGoal

/-! ## Three-agent algorithm for dynamic rings

The source stays put while the two ignorant agents move along the two disjoint
arcs to it. Once one has become informed, the two informed agents move in
opposite directions while the remaining ignorant agent stays put. -/

noncomputable def ringThreeStep (n : ℕ) (G : SimpleGraph (Fin n)) (o : Obs n 3)
    (_past : List (Obs n 3)) (i : Fin 3) : Fin n := by
  classical
  by_cases h : IsRing G
  · let f : Fin n ≃ ZMod n := h.2.choose
    let next (p : Fin n) : Fin n := f.symm (f p + 1)
    let prev (p : Fin n) : Fin n := f.symm (f p - 1)
    exact if ¬ o.informed 1 ∧ ¬ o.informed 2 then
      if i = 0 then o.pos i
      else if (f (o.pos 1) - f (o.pos 0)).val < (f (o.pos 2) - f (o.pos 0)).val then
        if i = 1 then prev (o.pos i) else next (o.pos i)
      else if i = 1 then next (o.pos i) else prev (o.pos i)
    else if o.informed 1 ∧ ¬ o.informed 2 then
      if i = 0 then next (o.pos i) else if i = 1 then prev (o.pos i) else o.pos i
    else if o.informed 2 ∧ ¬ o.informed 1 then
      if i = 0 then next (o.pos i) else if i = 2 then prev (o.pos i) else o.pos i
    else o.pos i
  · exact o.pos i

/-- **The algorithm `ringThreeAlg`**: three agents (agent `0` the source), the step `ringThreeStep`. -/
@[reducible] noncomputable def ringThreeAlg : BAlgorithm where
  agents := 3
  two_le := by decide
  step := ringThreeStep

/-- A ring has exactly as many edges as nodes. -/
theorem ring_upper_card {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsRing G) : Nat.card G.edgeSet = n := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h.1
  have hn : n = m + 3 := by omega
  clear hm
  subst n
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  obtain ⟨_, f, hf⟩ := h
  let e : Fin (m + 3) ≃ Fin (m + 3) := f.trans (ZMod.finEquiv (m+3)).symm.toEquiv
  let iso : G ≃g SimpleGraph.cycleGraph (m + 3) := {
    toEquiv := e
    map_rel_iff' := by
      intro u v
      rw [hf, SimpleGraph.cycleGraph_adj]
      have he (x : Fin (m+3)) : (ZMod.finEquiv (m+3)) (e x) = f x := by simp [e]
      constructor
      · rintro (h | h)
        · right
          have hm := congrArg (ZMod.finEquiv (m+3)) h
          simp only [map_sub, map_one, he] at hm
          linear_combination hm
        · left
          have hm := congrArg (ZMod.finEquiv (m+3)) h
          simp only [map_sub, map_one, he] at hm
          linear_combination hm
      · rintro (h | h)
        · right
          apply (ZMod.finEquiv (m+3)).injective
          simp only [map_sub, map_one, he]
          linear_combination h
        · left
          apply (ZMod.finEquiv (m+3)).injective
          simp only [map_sub, map_one, he]
          linear_combination h
  }
  rw [iso.card_edgeFinset_eq]
  have hd : ∀ v : Fin (m + 3), (SimpleGraph.cycleGraph (m+3)).degree v = 2 := fun _ => SimpleGraph.cycleGraph_degree_three_le
  have hs := (SimpleGraph.cycleGraph (m+3)).sum_degrees_eq_twice_card_edges
  simp [hd] at hs
  omega

/-- A connected spanning subgraph of a ring omits at most one edge. -/
theorem ring_upper_one_missing {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : IsRing G) (hle : H ≤ G) (hconn : H.Connected)
    {a b c d : Fin n} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hnoab : ¬ H.Adj a b) (hnocd : ¬ H.Adj c d) : s(a,b) = s(c,d) := by
  classical
  have he : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hle
  have hn := ring_upper_card hG
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hn
  have hc := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hc
  have hm : (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset he]
    have hle' := Finset.card_le_card he
    omega
  apply Finset.card_le_one_iff.mp hm
  · simpa [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] using And.intro hab hnoab
  · simpa [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] using And.intro hcd hnocd

/-- When there is a single informed agent, a newly informed agent ends the
round at that agent's node. This justifies the common starting node of the
second phase, even when the source itself moves. -/
theorem ring_upper_first_transmission {alg : BAlgorithm} {n : ℕ}
    (G H : SimpleGraph (Fin n)) (s : BState n alg.agents) (source j : Fin alg.agents)
    (halone : ∀ i, s.informed i → i = source) (hignorant : ¬ s.informed j)
    (hnew : (s.next alg G H).informed j) :
    (s.next alg G H).pos source = (s.next alg G H).pos j := by
  rcases hnew with hj | ⟨i, hi, heq⟩
  · exact (hignorant hj).elim
  · rw [halone i hi] at heq
    exact heq

/-- Of any two distinct ring edges, at least one is present in a connected
snapshot. This is the progress fact used by both phases of the candidate. -/
theorem ring_upper_one_available {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : IsRing G) (hle : H ≤ G) (hconn : H.Connected)
    {a b c d : Fin n} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hdistinct : s(a, b) ≠ s(c, d)) : H.Adj a b ∨ H.Adj c d := by
  classical
  by_contra h
  push_neg at h
  exact hdistinct (ring_upper_one_missing hG hle hconn hab hcd h.1 h.2)

/-- An ordered nonzero node cannot be the successor of a later node. -/
theorem ring_upper_order_ne_succ {n : ℕ} (hn : 3 ≤ n) {x y : ZMod n}
    (hx : 0 < x.val) (hxy : x.val < y.val) : x ≠ y + 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  intro h
  have hy := ZMod.val_lt y
  by_cases hl : y.val + 1 < n
  · have hv : (y + 1).val = y.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hl]
    rw [← h] at hv
    omega
  · have hv : (y + 1).val = y.val + 1 - n := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← h] at hv
    omega

/-- The two moves towards the source along disjoint arcs use distinct edges. -/
theorem ring_upper_separate_arcs {n : ℕ} (hn : 3 ≤ n) (f : Fin n ≃ ZMod n)
    {x y : ZMod n} (hx : 0 < x.val) (hxy : x.val < y.val) :
    s(f.symm x, f.symm (x - 1)) ≠ s(f.symm y, f.symm (y + 1)) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · have := congrArg f h
    simp only [Equiv.apply_symm_apply] at this
    have := congrArg ZMod.val this
    omega
  · exact ring_upper_order_ne_succ hn hx hxy (f.symm.injective h)

/-- The predecessor of a nonzero ring coordinate lowers its value by one. -/
theorem ring_upper_val_pred {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) (hx : 0 < x.val) :
    (x - 1).val = x.val - 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]

/-- If the successor is nonzero, it increases the coordinate by one. -/
theorem ring_upper_val_succ {n : ℕ} (hn : 3 ≤ n) (y : ZMod n) (hy : y + 1 ≠ 0) :
    (y + 1).val = y.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hylt := ZMod.val_lt y
  have hpos : 0 < (y + 1).val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero _).1 h))
  by_cases h : y.val + 1 < n
  · rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt h]
  · have hv : (y + 1).val = y.val + 1 - n := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The sum of the two distances to zero strictly decreases when at least
one of the agents moves and neither reaches zero. -/
theorem ring_upper_arc_progress {n : ℕ} (hn : 3 ≤ n) (x y : ZMod n) (a b : Bool)
    (hx : 0 < x.val) (hxy : x.val ≤ y.val) (hmove : a = true ∨ b = true)
    (hx' : (if a then x - 1 else x) ≠ 0) (hy' : (if b then y + 1 else y) ≠ 0) :
    let x' := if a then x - 1 else x
    let y' := if b then y + 1 else y
    0 < x'.val ∧ x'.val ≤ y'.val ∧
      x'.val + (n - y'.val) < x.val + (n - y.val) := by
  have : NeZero n := ⟨by omega⟩
  have hxlt := ZMod.val_lt x
  have hylt := ZMod.val_lt y
  cases a <;> cases b
  · simp at hmove
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx' hy' ⊢
    have hv := ring_upper_val_succ hn y hy'
    have hvl : (y + 1).val < n := ZMod.val_lt _
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx' hy' ⊢
    have hv := ring_upper_val_pred hn x hx
    have hp : 0 < (x - 1).val := Nat.pos_of_ne_zero (fun h => hx' ((ZMod.val_eq_zero _).1 h))
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx' hy' ⊢
    have hv := ring_upper_val_pred hn x hx
    have hw := ring_upper_val_succ hn y hy'
    have hp : 0 < (x - 1).val := Nat.pos_of_ne_zero (fun h => hx' ((ZMod.val_eq_zero _).1 h))
    have hwl : (y + 1).val < n := ZMod.val_lt _
    omega

/-- The arcs also use distinct edges when the two agents start together. -/
theorem ring_upper_separate_arcs_le {n : ℕ} (hn : 3 ≤ n) (f : Fin n ≃ ZMod n)
    {x y : ZMod n} (hx : 0 < x.val) (hxy : x.val ≤ y.val) :
    s(f.symm x, f.symm (x - 1)) ≠ s(f.symm y, f.symm (y + 1)) := by
  have : NeZero n := ⟨by omega⟩
  by_cases heq : x = y
  · subst y
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, he⟩ | ⟨he, _⟩
    · have he' := f.symm.injective he
      have h2 : (2 : ZMod n) = 0 := by linear_combination -he'
      exact two_ne_zero' hn h2
    · have he' := f.symm.injective he
      have h1 : (1 : ZMod n) = 0 := by linear_combination -he'
      have : NeZero n := ⟨by omega⟩
      have : Fact (1 < n) := ⟨by omega⟩
      have hv := congrArg ZMod.val h1
      simp [ZMod.val_one] at hv
  · have hlt : x.val < y.val := by
      have hv : x.val ≠ y.val := fun h => heq ((ZMod.val_injective n) h)
      omega
    exact ring_upper_separate_arcs hn f hx hlt

/-- Two agents advancing on opposite arcs eventually reach the target when
at least one can advance each round. -/
theorem ring_upper_two_arcs_eventually {n : ℕ} (hn : 3 ≤ n)
    (x y : ℕ → ZMod n) (a b : ℕ → Bool)
    (hstepx : ∀ t, x (t+1) = if a t then x t - 1 else x t)
    (hstepy : ∀ t, y (t+1) = if b t then y t + 1 else y t)
    (hmove : ∀ t, x t ≠ 0 → y t ≠ 0 → 0 < (x t).val → (x t).val ≤ (y t).val →
      a t = true ∨ b t = true)
    (hx0 : 0 < (x 0).val) (hxy0 : (x 0).val ≤ (y 0).val) :
    ∃ t, x t = 0 ∨ y t = 0 := by
  have : NeZero n := ⟨by omega⟩
  suffices key : ∀ d t, 0 < (x t).val → (x t).val ≤ (y t).val →
      (x t).val + (n - (y t).val) ≤ d → ∃ r, x r = 0 ∨ y r = 0 by
    exact key _ 0 hx0 hxy0 le_rfl
  intro d
  induction d with
  | zero =>
    intro t hx hxy hp
    omega
  | succ d ih =>
    intro t hx hxy hp
    by_cases hx0 : x t = 0
    · exact ⟨t, Or.inl hx0⟩
    by_cases hy0 : y t = 0
    · exact ⟨t, Or.inr hy0⟩
    by_cases hx1 : x (t+1) = 0
    · exact ⟨t+1, Or.inl hx1⟩
    by_cases hy1 : y (t+1) = 0
    · exact ⟨t+1, Or.inr hy1⟩
    have ha := ring_upper_arc_progress hn (x t) (y t) (a t) (b t) hx hxy
      (hmove t hx0 hy0 hx hxy) (by rwa [← hstepx t]) (by rwa [← hstepy t])
    rw [← hstepx t, ← hstepy t] at ha
    obtain ⟨hp1, hp2, hp3⟩ := ha
    exact ih (t+1) hp1 hp2 (by omega)

/-- In every connected snapshot, at least one of the two arc moves is available. -/
theorem ring_upper_arcs_available {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (f : Fin n ≃ ZMod n)
    (hf : ∀ u v, G.Adj u v ↔ f v = f u + 1 ∨ f u = f v + 1)
    (hle : H ≤ G) (hconn : H.Connected) {x y : ZMod n}
    (hx : 0 < x.val) (hxy : x.val ≤ y.val) :
    H.Adj (f.symm x) (f.symm (x - 1)) ∨
      H.Adj (f.symm y) (f.symm (y + 1)) := by
  apply ring_upper_one_available ⟨hn, f, hf⟩ hle hconn
  · rw [hf]
    simp only [Equiv.apply_symm_apply]
    right
    ring
  · rw [hf]
    simp only [Equiv.apply_symm_apply]
    left
    trivial
  · exact ring_upper_separate_arcs_le hn f hx hxy

/-- One round of `ringThreeAlg` in the first phase, ordered case: on a ring `G` with the coordinates `hG.2.choose`, if agents `1` and `2` are not informed and agent `1` is fewer coordinates ahead of the source than agent `2`, then the source stays, agent `1` moves towards its predecessor and agent `2` towards its successor, each move taken only if the edge is in the snapshot `H` (`moveTo`). -/
theorem ring_upper_first_step {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n ringThreeAlg.agents) (hG : IsRing G)
    (h1 : ¬ s.informed 1) (h2 : ¬ s.informed 2)
    (horder : (hG.2.choose (s.pos 1) - hG.2.choose (s.pos 0)).val <
        (hG.2.choose (s.pos 2) - hG.2.choose (s.pos 0)).val) :
    (s.next ringThreeAlg G H).pos 0 = s.pos 0 ∧
    (s.next ringThreeAlg G H).pos 1 =
      moveTo H (s.pos 1) (hG.2.choose.symm (hG.2.choose (s.pos 1) - 1)) ∧
    (s.next ringThreeAlg G H).pos 2 =
      moveTo H (s.pos 2) (hG.2.choose.symm (hG.2.choose (s.pos 2) + 1)) := by
  classical
  simp [BState.next, ringThreeAlg, ringThreeStep, hG, h1, h2, horder]

/-- One round of `ringThreeAlg` in the first phase, reversed case: if agents `1` and `2` are not informed and agent `1` is not fewer coordinates ahead of the source than agent `2`, then the source stays, agent `2` moves towards its predecessor and agent `1` towards its successor, each only along an edge of the snapshot `H` (`moveTo`). -/
theorem ring_upper_first_step_rev {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n ringThreeAlg.agents) (hG : IsRing G)
    (h1 : ¬ s.informed 1) (h2 : ¬ s.informed 2)
    (horder : ¬ (hG.2.choose (s.pos 1) - hG.2.choose (s.pos 0)).val <
        (hG.2.choose (s.pos 2) - hG.2.choose (s.pos 0)).val) :
    (s.next ringThreeAlg G H).pos 0 = s.pos 0 ∧
    (s.next ringThreeAlg G H).pos 2 =
      moveTo H (s.pos 2) (hG.2.choose.symm (hG.2.choose (s.pos 2) - 1)) ∧
    (s.next ringThreeAlg G H).pos 1 =
      moveTo H (s.pos 1) (hG.2.choose.symm (hG.2.choose (s.pos 1) + 1)) := by
  classical
  simp [BState.next, ringThreeAlg, ringThreeStep, hG, h1, h2, horder]

/-- One round of `ringThreeAlg` in the second phase after agent `1` is informed and agent `2` is not: agent `2` stays, agent `1` moves towards its predecessor and the source (agent `0`) towards its successor, each only along an edge of the snapshot `H` (`moveTo`). -/
theorem ring_upper_second_step_one {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n ringThreeAlg.agents) (hG : IsRing G)
    (h1 : s.informed 1) (h2 : ¬ s.informed 2) :
    (s.next ringThreeAlg G H).pos 2 = s.pos 2 ∧
    (s.next ringThreeAlg G H).pos 1 =
      moveTo H (s.pos 1) (hG.2.choose.symm (hG.2.choose (s.pos 1) - 1)) ∧
    (s.next ringThreeAlg G H).pos 0 =
      moveTo H (s.pos 0) (hG.2.choose.symm (hG.2.choose (s.pos 0) + 1)) := by
  classical
  simp [BState.next, ringThreeAlg, ringThreeStep, hG, h1, h2]

/-- One round of `ringThreeAlg` in the second phase after agent `2` is informed and agent `1` is not: agent `1` stays, agent `2` moves towards its predecessor and the source (agent `0`) towards its successor, each only along an edge of the snapshot `H` (`moveTo`). -/
theorem ring_upper_second_step_two {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n ringThreeAlg.agents) (hG : IsRing G)
    (h1 : ¬ s.informed 1) (h2 : s.informed 2) :
    (s.next ringThreeAlg G H).pos 1 = s.pos 1 ∧
    (s.next ringThreeAlg G H).pos 2 =
      moveTo H (s.pos 2) (hG.2.choose.symm (hG.2.choose (s.pos 2) - 1)) ∧
    (s.next ringThreeAlg G H).pos 0 =
      moveTo H (s.pos 0) (hG.2.choose.symm (hG.2.choose (s.pos 0) + 1)) := by
  classical
  simp [BState.next, ringThreeAlg, ringThreeStep, hG, h1, h2]

/-- In a connected snapshot one of the moves towards any fixed target is available. -/
theorem ring_upper_from_target {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (f : Fin n ≃ ZMod n)
    (hf : ∀ u v, G.Adj u v ↔ f v = f u + 1 ∨ f u = f v + 1)
    (hle : H ≤ G) (hconn : H.Connected) (p q target : Fin n)
    (hp : 0 < (f p - f target).val)
    (hpq : (f p - f target).val ≤ (f q - f target).val) :
    H.Adj p (f.symm (f p - 1)) ∨ H.Adj q (f.symm (f q + 1)) := by
  let g : Fin n ≃ ZMod n := f.trans (Equiv.addRight (- f target))
  have hg (v : Fin n) : g v = f v - f target := by simp [g, sub_eq_add_neg]
  have hg1 (z : ZMod n) : g.symm z = f.symm (z + f target) := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    have hh := g.apply_symm_apply z
    rw [hg] at hh
    linear_combination hh
  have hggraph : ∀ u v, G.Adj u v ↔ g v = g u + 1 ∨ g u = g v + 1 := by
    intro u v
    rw [hf, hg, hg]
    constructor <;> rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
    · left; linear_combination h
    · right; linear_combination h
  have ha := ring_upper_arcs_available hn g hggraph hle hconn hp hpq
  rw [show g.symm (f p - f target) = p by rw [hg1]; simp,
    show g.symm (f q - f target) = q by rw [hg1]; simp] at ha
  rw [hg1, hg1] at ha
  rw [show (f p - f target - 1) + f target = f p - 1 by ring,
    show (f q - f target + 1) + f target = f q + 1 by ring] at ha
  exact ha

/-- After a round, an agent on the node of an informed agent is informed: if `i` is informed in `s.next alg G H` and `i` and `j` are on the same node there, then `j` is informed. -/
theorem ring_upper_next_colocated {alg : BAlgorithm} {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n alg.agents) (i j : Fin alg.agents)
    (hi : (s.next alg G H).informed i)
    (hij : (s.next alg G H).pos i = (s.next alg G H).pos j) :
    (s.next alg G H).informed j := by
  rcases hi with hi | ⟨k, hk, hki⟩
  · exact Or.inr ⟨i, hi, hij⟩
  · exact Or.inr ⟨k, hk, hki.trans hij⟩

/-- In every round of a run from an injective (dispersed) start, an agent on the node of an informed agent is informed. In round `0` two agents share no node, so `i = j`; later rounds use `ring_upper_next_colocated`. -/
theorem ring_upper_run_colocated (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin alg.agents → Fin n) (hinj : Function.Injective start)
    (adv : BAdversary n alg.agents) (t : ℕ) (i j : Fin alg.agents)
    (hi : (run alg G start adv t).informed i)
    (hij : (run alg G start adv t).pos i = (run alg G start adv t).pos j) :
    (run alg G start adv t).informed j := by
  cases t with
  | zero =>
    have : i = j := hinj hij
    subst j
    exact hi
  | succ t =>
    exact ring_upper_next_colocated G (adv (run alg G start adv t)) _ i j hi hij

/-- Informed agents stay informed: an agent informed in round `t` of a run is informed in round `t + d` for every `d`. -/
theorem ring_upper_run_persistent (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents) (t d : ℕ)
    (i : Fin alg.agents) (hi : (run alg G start adv t).informed i) :
    (run alg G start adv (t + d)).informed i := by
  induction d with
  | zero => simpa using hi
  | succ d ih =>
    rw [Nat.add_succ, run_succ]
    exact informed_next ih

/-- Once agent 1 first meets the source, the second phase broadcasts. -/
theorem ring_upper_phase_two_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsRing G)
    (start : Fin ringThreeAlg.agents → Fin n) (hinj : Function.Injective start)
    (adv : BAdversary n ringThreeAlg.agents)
    (hadv : ∀ s, adv s ≤ G ∧ (adv s).Connected) (r : ℕ)
    (hi : (run ringThreeAlg G start adv r).informed 1)
    (hcol : (run ringThreeAlg G start adv r).pos 1 = (run ringThreeAlg G start adv r).pos 0) :
    ∃ t, Broadcast (run ringThreeAlg G start adv t) := by
  classical
  by_contra hnot
  push Not at hnot
  let f : Fin n ≃ ZMod n := hG.2.choose
  let st : ℕ → BState n ringThreeAlg.agents := fun t => run ringThreeAlg G start adv (r + t)
  have hnext (t : ℕ) : st (t+1) = (st t).next ringThreeAlg G (adv (st t)) := by
    change run ringThreeAlg G start adv (r + (t+1)) = _
    rw [← Nat.add_assoc, run_succ]
  have h0 (t : ℕ) : (st t).informed 0 := run_informed_zero ringThreeAlg G start adv 0 rfl (r+t)
  have h1 (t : ℕ) : (st t).informed 1 := ring_upper_run_persistent ringThreeAlg G start adv r t 1 hi
  have h2 (t : ℕ) : ¬ (st t).informed 2 := by
    intro h2
    apply hnot (r+t)
    intro i
    fin_cases i
    · exact h0 t
    · exact h1 t
    · exact h2
  have hsep1 (t : ℕ) : (st t).pos 1 ≠ (st t).pos 2 := by
    intro heq
    exact h2 t (ring_upper_run_colocated ringThreeAlg G start hinj adv (r+t) 1 2 (h1 t) heq)
  have hsep0 (t : ℕ) : (st t).pos 0 ≠ (st t).pos 2 := by
    intro heq
    exact h2 t (ring_upper_run_colocated ringThreeAlg G start hinj adv (r+t) 0 2 (h0 t) heq)
  let x : ℕ → ZMod n := fun t => f ((st t).pos 1) - f ((st t).pos 2)
  let y : ℕ → ZMod n := fun t => f ((st t).pos 0) - f ((st t).pos 2)
  let a : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 1)
    (f.symm (f ((st t).pos 1) - 1)))
  let b : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 0)
    (f.symm (f ((st t).pos 0) + 1)))
  have hstepx (t : ℕ) : x (t+1) = if a t then x t - 1 else x t := by
    have hs := ring_upper_second_step_one G (adv (st t)) (st t) hG (h1 t) (h2 t)
    dsimp [x, a, f]
    rw [hnext, hs.1, hs.2.1]
    simp only [decide_eq_true_eq]
    unfold moveTo
    split_ifs <;> simp [*] <;> ring
  have hstepy (t : ℕ) : y (t+1) = if b t then y t + 1 else y t := by
    have hs := ring_upper_second_step_one G (adv (st t)) (st t) hG (h1 t) (h2 t)
    dsimp [y, b, f]
    rw [hnext, hs.1, hs.2.2]
    simp only [decide_eq_true_eq]
    unfold moveTo
    split_ifs <;> simp [*] <;> ring
  have hm (t : ℕ) (_ : x t ≠ 0) (_ : y t ≠ 0) (hx : 0 < (x t).val)
      (hxy : (x t).val ≤ (y t).val) : a t = true ∨ b t = true := by
    simpa [a, b] using ring_upper_from_target hG.1 f hG.2.choose_spec
      (hadv (st t)).1 (hadv (st t)).2 ((st t).pos 1) ((st t).pos 0) ((st t).pos 2) hx hxy
  have hx0 : 0 < (x 0).val := by
    have : NeZero n := ⟨by have := hG.1; omega⟩
    apply Nat.pos_of_ne_zero
    intro hv
    have hz := (ZMod.val_eq_zero _).1 hv
    apply hsep1 0
    apply f.injective
    exact sub_eq_zero.mp hz
  have hxy0 : (x 0).val ≤ (y 0).val := by
    simp [x, y, st, hcol]
  obtain ⟨t, ht | ht⟩ := ring_upper_two_arcs_eventually hG.1 x y a b hstepx hstepy hm hx0 hxy0
  · apply hsep1 t
    apply f.injective
    exact sub_eq_zero.mp ht
  · apply hsep0 t
    apply f.injective
    exact sub_eq_zero.mp ht

/-- Once agent 2 first meets the source, the second phase broadcasts. -/
theorem ring_upper_phase_two_two {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsRing G)
    (start : Fin ringThreeAlg.agents → Fin n) (hinj : Function.Injective start)
    (adv : BAdversary n ringThreeAlg.agents)
    (hadv : ∀ s, adv s ≤ G ∧ (adv s).Connected) (r : ℕ)
    (hi : (run ringThreeAlg G start adv r).informed 2)
    (hcol : (run ringThreeAlg G start adv r).pos 2 = (run ringThreeAlg G start adv r).pos 0) :
    ∃ t, Broadcast (run ringThreeAlg G start adv t) := by
  classical
  by_contra hnot
  push Not at hnot
  let f : Fin n ≃ ZMod n := hG.2.choose
  let st : ℕ → BState n ringThreeAlg.agents := fun t => run ringThreeAlg G start adv (r + t)
  have hnext (t : ℕ) : st (t+1) = (st t).next ringThreeAlg G (adv (st t)) := by
    change run ringThreeAlg G start adv (r + (t+1)) = _
    rw [← Nat.add_assoc, run_succ]
  have h0 (t : ℕ) : (st t).informed 0 := run_informed_zero ringThreeAlg G start adv 0 rfl (r+t)
  have h1 (t : ℕ) : (st t).informed 2 := ring_upper_run_persistent ringThreeAlg G start adv r t 2 hi
  have h2 (t : ℕ) : ¬ (st t).informed 1 := by
    intro h2
    apply hnot (r+t)
    intro i
    fin_cases i
    · exact h0 t
    · exact h2
    · exact h1 t
  have hsep1 (t : ℕ) : (st t).pos 2 ≠ (st t).pos 1 := by
    intro heq
    exact h2 t (ring_upper_run_colocated ringThreeAlg G start hinj adv (r+t) 2 1 (h1 t) heq)
  have hsep0 (t : ℕ) : (st t).pos 0 ≠ (st t).pos 1 := by
    intro heq
    exact h2 t (ring_upper_run_colocated ringThreeAlg G start hinj adv (r+t) 0 1 (h0 t) heq)
  let x : ℕ → ZMod n := fun t => f ((st t).pos 2) - f ((st t).pos 1)
  let y : ℕ → ZMod n := fun t => f ((st t).pos 0) - f ((st t).pos 1)
  let a : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 2)
    (f.symm (f ((st t).pos 2) - 1)))
  let b : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 0)
    (f.symm (f ((st t).pos 0) + 1)))
  have hstepx (t : ℕ) : x (t+1) = if a t then x t - 1 else x t := by
    have hs := ring_upper_second_step_two G (adv (st t)) (st t) hG (h2 t) (h1 t)
    dsimp [x, a, f]
    rw [hnext, hs.1, hs.2.1]
    simp only [decide_eq_true_eq]
    unfold moveTo
    split_ifs <;> simp [*] <;> ring
  have hstepy (t : ℕ) : y (t+1) = if b t then y t + 1 else y t := by
    have hs := ring_upper_second_step_two G (adv (st t)) (st t) hG (h2 t) (h1 t)
    dsimp [y, b, f]
    rw [hnext, hs.1, hs.2.2]
    simp only [decide_eq_true_eq]
    unfold moveTo
    split_ifs <;> simp [*] <;> ring
  have hm (t : ℕ) (_ : x t ≠ 0) (_ : y t ≠ 0) (hx : 0 < (x t).val)
      (hxy : (x t).val ≤ (y t).val) : a t = true ∨ b t = true := by
    simpa [a, b] using ring_upper_from_target hG.1 f hG.2.choose_spec
      (hadv (st t)).1 (hadv (st t)).2 ((st t).pos 2) ((st t).pos 0) ((st t).pos 1) hx hxy
  have hx0 : 0 < (x 0).val := by
    have : NeZero n := ⟨by have := hG.1; omega⟩
    apply Nat.pos_of_ne_zero
    intro hv
    have hz := (ZMod.val_eq_zero _).1 hv
    apply hsep1 0
    apply f.injective
    exact sub_eq_zero.mp hz
  have hxy0 : (x 0).val ≤ (y 0).val := by
    simp [x, y, st, hcol]
  obtain ⟨t, ht | ht⟩ := ring_upper_two_arcs_eventually hG.1 x y a b hstepx hstepy hm hx0 hxy0
  · apply hsep1 t
    apply f.injective
    exact sub_eq_zero.mp ht
  · apply hsep0 t
    apply f.injective
    exact sub_eq_zero.mp ht

/-- Until the target is reached, the two disjoint arcs stay ordered. -/
theorem ring_upper_arc_strict {n : ℕ} (hn : 3 ≤ n) (x y : ZMod n) (a b : Bool)
    (hx : 0 < x.val) (hxy : x.val < y.val)
    (hy' : (if b then y + 1 else y) ≠ 0) :
    (if a then x - 1 else x).val < (if b then y + 1 else y).val := by
  cases a <;> cases b
  · simpa using hxy
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy' ⊢
    have h := ring_upper_val_succ hn y hy'
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy' ⊢
    have h := ring_upper_val_pred hn x hx
    omega
  · simp only [↓reduceIte] at hy' ⊢
    have h := ring_upper_val_pred hn x hx
    have h' := ring_upper_val_succ hn y hy'
    omega

/-- At least one ignorant agent reaches the source from the ordered start. -/
theorem ring_upper_phase_one_ordered {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsRing G)
    (start : Fin ringThreeAlg.agents → Fin n) (hinj : Function.Injective start)
    (adv : BAdversary n ringThreeAlg.agents)
    (hadv : ∀ s, adv s ≤ G ∧ (adv s).Connected)
    (hinit : (hG.2.choose (start 1) - hG.2.choose (start 0)).val <
      (hG.2.choose (start 2) - hG.2.choose (start 0)).val) :
    ∃ t, (run ringThreeAlg G start adv t).informed 1 ∨
      (run ringThreeAlg G start adv t).informed 2 := by
  classical
  by_contra hnot
  push Not at hnot
  let f : Fin n ≃ ZMod n := hG.2.choose
  let st : ℕ → BState n ringThreeAlg.agents := fun t => run ringThreeAlg G start adv t
  have hnext (t : ℕ) : st (t+1) = (st t).next ringThreeAlg G (adv (st t)) := rfl
  have h0 (t : ℕ) : (st t).informed 0 := run_informed_zero ringThreeAlg G start adv 0 rfl t
  have h1 (t : ℕ) : ¬ (st t).informed 1 := (hnot t).1
  have h2 (t : ℕ) : ¬ (st t).informed 2 := (hnot t).2
  have hsep1 (t : ℕ) : (st t).pos 1 ≠ (st t).pos 0 := by
    intro heq
    exact h1 t (ring_upper_run_colocated ringThreeAlg G start hinj adv t 0 1 (h0 t) heq.symm)
  have hsep2 (t : ℕ) : (st t).pos 2 ≠ (st t).pos 0 := by
    intro heq
    exact h2 t (ring_upper_run_colocated ringThreeAlg G start hinj adv t 0 2 (h0 t) heq.symm)
  let x : ℕ → ZMod n := fun t => f ((st t).pos 1) - f ((st t).pos 0)
  let y : ℕ → ZMod n := fun t => f ((st t).pos 2) - f ((st t).pos 0)
  let a : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 1)
    (f.symm (f ((st t).pos 1) - 1)))
  let b : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 2)
    (f.symm (f ((st t).pos 2) + 1)))
  have hxne (t : ℕ) : x t ≠ 0 := by
    intro ht
    exact hsep1 t (f.injective (sub_eq_zero.mp ht))
  have hyne (t : ℕ) : y t ≠ 0 := by
    intro ht
    exact hsep2 t (f.injective (sub_eq_zero.mp ht))
  have hxpos (t : ℕ) : 0 < (x t).val :=
    Nat.pos_of_ne_zero (fun h => hxne t ((ZMod.val_eq_zero _).1 h))
  have hsteps (t : ℕ) (ho : (x t).val < (y t).val) :
      (x (t+1) = if a t then x t - 1 else x t) ∧
      (y (t+1) = if b t then y t + 1 else y t) := by
    have hs := ring_upper_first_step G (adv (st t)) (st t) hG (h1 t) (h2 t) ho
    constructor
    · dsimp [x, a, f]
      rw [hnext, hs.1, hs.2.1]
      simp only [decide_eq_true_eq]
      unfold moveTo
      split_ifs <;> simp [*] <;> ring
    · dsimp [y, b, f]
      rw [hnext, hs.1, hs.2.2]
      simp only [decide_eq_true_eq]
      unfold moveTo
      split_ifs <;> simp [*] <;> ring
  have horder (t : ℕ) : (x t).val < (y t).val := by
    induction t with
    | zero => exact hinit
    | succ t ih =>
      have hs := hsteps t ih
      have hp := ring_upper_arc_strict hG.1 (x t) (y t) (a t) (b t) (hxpos t) ih
        (by rw [← hs.2]; exact hyne (t+1))
      rw [← hs.1, ← hs.2] at hp
      exact hp
  have hm (t : ℕ) (_ : x t ≠ 0) (_ : y t ≠ 0) (hx : 0 < (x t).val)
      (hxy : (x t).val ≤ (y t).val) : a t = true ∨ b t = true := by
    simpa [a, b] using ring_upper_from_target hG.1 f hG.2.choose_spec
      (hadv (st t)).1 (hadv (st t)).2 ((st t).pos 1) ((st t).pos 2) ((st t).pos 0) hx hxy
  obtain ⟨t, ht | ht⟩ := ring_upper_two_arcs_eventually hG.1 x y a b
    (fun t => (hsteps t (horder t)).1) (fun t => (hsteps t (horder t)).2)
    hm (hxpos 0) (Nat.le_of_lt (horder 0))
  · exact hxne t ht
  · exact hyne t ht

/-- At least one ignorant agent reaches the source from the reversed start. -/
theorem ring_upper_phase_one_reversed {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsRing G)
    (start : Fin ringThreeAlg.agents → Fin n) (hinj : Function.Injective start)
    (adv : BAdversary n ringThreeAlg.agents)
    (hadv : ∀ s, adv s ≤ G ∧ (adv s).Connected)
    (hinit : (hG.2.choose (start 2) - hG.2.choose (start 0)).val <
      (hG.2.choose (start 1) - hG.2.choose (start 0)).val) :
    ∃ t, (run ringThreeAlg G start adv t).informed 2 ∨
      (run ringThreeAlg G start adv t).informed 1 := by
  classical
  by_contra hnot
  push Not at hnot
  let f : Fin n ≃ ZMod n := hG.2.choose
  let st : ℕ → BState n ringThreeAlg.agents := fun t => run ringThreeAlg G start adv t
  have hnext (t : ℕ) : st (t+1) = (st t).next ringThreeAlg G (adv (st t)) := rfl
  have h0 (t : ℕ) : (st t).informed 0 := run_informed_zero ringThreeAlg G start adv 0 rfl t
  have h1 (t : ℕ) : ¬ (st t).informed 2 := (hnot t).1
  have h2 (t : ℕ) : ¬ (st t).informed 1 := (hnot t).2
  have hsep1 (t : ℕ) : (st t).pos 2 ≠ (st t).pos 0 := by
    intro heq
    exact h1 t (ring_upper_run_colocated ringThreeAlg G start hinj adv t 0 2 (h0 t) heq.symm)
  have hsep2 (t : ℕ) : (st t).pos 1 ≠ (st t).pos 0 := by
    intro heq
    exact h2 t (ring_upper_run_colocated ringThreeAlg G start hinj adv t 0 1 (h0 t) heq.symm)
  let x : ℕ → ZMod n := fun t => f ((st t).pos 2) - f ((st t).pos 0)
  let y : ℕ → ZMod n := fun t => f ((st t).pos 1) - f ((st t).pos 0)
  let a : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 2)
    (f.symm (f ((st t).pos 2) - 1)))
  let b : ℕ → Bool := fun t => decide ((adv (st t)).Adj ((st t).pos 1)
    (f.symm (f ((st t).pos 1) + 1)))
  have hxne (t : ℕ) : x t ≠ 0 := by
    intro ht
    exact hsep1 t (f.injective (sub_eq_zero.mp ht))
  have hyne (t : ℕ) : y t ≠ 0 := by
    intro ht
    exact hsep2 t (f.injective (sub_eq_zero.mp ht))
  have hxpos (t : ℕ) : 0 < (x t).val :=
    Nat.pos_of_ne_zero (fun h => hxne t ((ZMod.val_eq_zero _).1 h))
  have hsteps (t : ℕ) (ho : (x t).val < (y t).val) :
      (x (t+1) = if a t then x t - 1 else x t) ∧
      (y (t+1) = if b t then y t + 1 else y t) := by
    have hs := ring_upper_first_step_rev G (adv (st t)) (st t) hG (h2 t) (h1 t) (not_lt_of_ge (Nat.le_of_lt ho))
    constructor
    · dsimp [x, a, f]
      rw [hnext, hs.1, hs.2.1]
      simp only [decide_eq_true_eq]
      unfold moveTo
      split_ifs <;> simp [*] <;> ring
    · dsimp [y, b, f]
      rw [hnext, hs.1, hs.2.2]
      simp only [decide_eq_true_eq]
      unfold moveTo
      split_ifs <;> simp [*] <;> ring
  have horder (t : ℕ) : (x t).val < (y t).val := by
    induction t with
    | zero => exact hinit
    | succ t ih =>
      have hs := hsteps t ih
      have hp := ring_upper_arc_strict hG.1 (x t) (y t) (a t) (b t) (hxpos t) ih
        (by rw [← hs.2]; exact hyne (t+1))
      rw [← hs.1, ← hs.2] at hp
      exact hp
  have hm (t : ℕ) (_ : x t ≠ 0) (_ : y t ≠ 0) (hx : 0 < (x t).val)
      (hxy : (x t).val ≤ (y t).val) : a t = true ∨ b t = true := by
    simpa [a, b] using ring_upper_from_target hG.1 f hG.2.choose_spec
      (hadv (st t)).1 (hadv (st t)).2 ((st t).pos 2) ((st t).pos 1) ((st t).pos 0) hx hxy
  obtain ⟨t, ht | ht⟩ := ring_upper_two_arcs_eventually hG.1 x y a b
    (fun t => (hsteps t (horder t)).1) (fun t => (hsteps t (horder t)).2)
    hm (hxpos 0) (Nat.le_of_lt (horder 0))
  · exact hxne t ht
  · exact hyne t ht

/-- The three-agent algorithm broadcasts on every dynamic ring, from every
dispersed start, against every connected-snapshot adversary. -/
theorem ring_upper_run_broadcast {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsRing G)
    (start : Fin ringThreeAlg.agents → Fin n) (hinj : Function.Injective start)
    (adv : BAdversary n ringThreeAlg.agents)
    (hadv : ∀ s, adv s ≤ G ∧ (adv s).Connected) :
    ∃ t, Broadcast (run ringThreeAlg G start adv t) := by
  classical
  have : NeZero n := ⟨by have := hG.1; omega⟩
  let f : Fin n ≃ ZMod n := hG.2.choose
  have hval : (f (start 1) - f (start 0)).val ≠ (f (start 2) - f (start 0)).val := by
    intro heq
    have heq' := (ZMod.val_injective n) heq
    have heq'' : f (start 1) = f (start 2)  := by linear_combination heq'
    have := hinj (f.injective heq'')
    have hv := congrArg Fin.val this
    simp at hv
  have hex : ∃ t, (run ringThreeAlg G start adv t).informed 1 ∨
      (run ringThreeAlg G start adv t).informed 2 := by
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact ring_upper_phase_one_ordered G hG start hinj adv hadv hlt
    · obtain ⟨t, ht | ht⟩ := ring_upper_phase_one_reversed G hG start hinj adv hadv hgt
      · exact ⟨t, Or.inr ht⟩
      · exact ⟨t, Or.inl ht⟩
  have hr := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at hr
    simp [run, initState] at hr
  | succ t =>
    rw [hfind] at hr
    have hp : ¬ ((run ringThreeAlg G start adv t).informed 1 ∨
        (run ringThreeAlg G start adv t).informed 2) := by
      apply Nat.find_min hex
      rw [hfind]
      exact Nat.lt_succ_self t
    let s := run ringThreeAlg G start adv t
    have h1 : ¬ s.informed 1 := fun h => hp (Or.inl h)
    have h2 : ¬ s.informed 2 := fun h => hp (Or.inr h)
    have halone : ∀ i, s.informed i → i = 0 := by
      intro i hi
      fin_cases i
      · rfl
      · exact (h1 hi).elim
      · exact (h2 hi).elim
    rcases hr with hi | hi
    · have hc := ring_upper_first_transmission G (adv s) s 0 1 halone h1 hi
      exact ring_upper_phase_two_one G hG start hinj adv hadv (t+1) hi hc.symm
    · have hc := ring_upper_first_transmission G (adv s) s 0 2 halone h2 hi
      exact ring_upper_phase_two_two G hG start hinj adv hadv (t+1) hi hc.symm

/-- The three-agent algorithm admits an actual dispersed ring instance. -/
theorem ringThree_admitted : ∃ w, legacyRing.admits ringThreeAlg w := by
  let w : BInstance := ⟨5, ring5, 3, fun i => ⟨i.val, by omega⟩⟩
  refine ⟨w, rfl, ring5_connected, ring5_isRing, by decide, ?_⟩
  intro i j hij
  exact Fin.ext (congrArg (fun x : Fin 5 => x.val) hij)

/-- The three-agent algorithm solves every admitted dynamic-ring instance. -/
theorem ringThree_solves (w : BInstance) (hw : legacyRing.admits ringThreeAlg w) :
    legacyRing.Solves ringThreeAlg w := by
  change w.team = ringThreeAlg.agents ∧ InstanceOk axes_dynamic_ring w at hw
  change BSolves axes_dynamic_ring ringThreeAlg w
  obtain ⟨hteam, hok⟩ := hw
  refine ⟨hok, hteam.symm, fun adv hadv => ?_⟩
  have hG : IsRing w.G := hok.2.1
  have hinj : Function.Injective (startOf ringThreeAlg w hteam.symm) :=
    hok.2.2.2.comp (Fin.cast_injective _)
  exact ring_upper_run_broadcast w.G hG _ hinj adv (fun s => ⟨(hadv s).1, (hadv s).2.1⟩)

end MobilityMatters.Survey.BroadcastAgents.Core
