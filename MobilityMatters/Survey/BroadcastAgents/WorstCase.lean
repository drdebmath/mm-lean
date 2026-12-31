module

public import MobilityMatters.Survey.BroadcastAgents.HypercubeLower
public import MobilityMatters.Survey.BroadcastAgents.Models.Dynamic
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicHypercube
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.Dynamic

@[expose] public section

/-!
# The agent lower bounds as worst cases over the graphs of a size (rows 4 and 16)

The generator states the agent lower bounds of [Das2026Broadcast] for the dynamic variants as
`NeedsAgentsWorst M f` (6 Nov 2026, `BROADCAST_WORST_CASE` of `scripts/formalize.py`): for
sizes as large as one likes, every team below `f` has an admitted instance of that size that
defeats every program.  The instance -- the graph and the start -- is the adversary's.  Before,
the rows were per-instance (`∀ alg w, teamAt < f w → ¬ Solves`), which dropped the graph class
and the start class of the source's argument and was false (a path is a static tree; a start
with the source's neighbours occupied forces a meeting).

* **Row 4** (`dynamic`, `n - 1`, Theorem 6.1): the adversary picks `K_n`.  The argument of row 12
  (`Core.completeAdv`: a spanning tree with every ignorant agent three edges from the source
  agent) works in every variant with 1-interval dynamics once the graph is `⊤`
  (`top_lower`); `K_n` with `k ≤ n - 2` agents on the nodes `0, …, k - 1` is an admitted
  instance of the arbitrary-topology variant (`topInstance_ok`).
* **Row 16** (`dynamic-hypercube`, `n/2`, Theorem 6.4): the adversary picks `Q_{m+1}` and a
  separated start: the source agent on the word `0…0`, every ignorant agent in the half whose
  first bit is `1` (`cubeInstance`, in `HypercubeLower.HalfStart`); then
  `HypercubeLower.hypercube_lower_halfStart`.

Non-vacuity (the library's rule): at the sizes of row 4, `holeProgram` solves `K_n` with `n - 1`
agents (`lb_dynamic_worst_nonvacuous`); for row 16, `holeProgram` solves `Q_3` with five agents
from a separated start (`HypercubeLower.hypercube_lower_halfStart_nonvacuous`).
-/

namespace MobilityMatters.Survey.BroadcastAgents.WorstCase

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core
open MobilityMatters.Survey.BroadcastAgents.HoleProgram
open MobilityMatters.Survey.BroadcastAgents.HypercubeLower

/-! ## Row 4: `K_n` -/

/-- `K_n` with `k ≤ n` agents on the nodes `0, …, k - 1`. -/
def topInstance (n k : ℕ) (hk : k ≤ n) : BInstance := ⟨n, ⊤, k, Fin.castLE hk⟩

theorem topInstance_ok (ax : BroadcastAxes) {n k : ℕ} (hk : k ≤ n)
    (htop : ax.topology.holds (⊤ : SimpleGraph (Fin n))) (h2 : 2 ≤ k) :
    InstanceOk ax (topInstance n k hk) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨SimpleGraph.connected_top (V := Fin n), htop, h2, Fin.castLE_injective hk⟩

/-- **[Das2026Broadcast], Theorem 6.1, on any variant with 1-interval dynamics**: on a graph
that is `⊤`, no algorithm with at most `n - 2` agents solves the instance, from every dispersed
start (the argument of `Core.obligation_lb_Das2026Broadcast_dynamic_complete_0_assembled`,
without the topology of the axes). -/
theorem top_lower (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) (alg : BAlgorithm)
    (w : BInstance) (hG : w.G = ⊤) (hlt' : alg.agents + 2 ≤ w.n) : ¬ BSolves ax alg w := by
  rintro ⟨hok, hteam, hall⟩
  obtain ⟨-, -, -, hinj⟩ := hok
  have h2 := alg.two_le
  let i0 : Fin alg.agents := ⟨0, by omega⟩
  let i1 : Fin alg.agents := ⟨1, by omega⟩
  have hok := completeAdv_ok (k := alg.agents) ax hdyn (n := w.n) (by omega) i0
  rw [← hG] at hok
  obtain ⟨r, hr⟩ := hall (completeAdv i0) hok
  have hinv : ∀ t, SourceAlone i0 (run alg w.G (startOf alg w hteam) (completeAdv i0) t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩, fun i hi h => hi ?_⟩
      exact Fin.cast_injective _ (hinj h)
    | succ t ih => exact sourceAlone_next alg w.G hlt' i0 _ ih
  have h1 := ((hinv r).1 i1).1 (hr i1)
  exact absurd (congrArg Fin.val h1) (by simp [i0, i1])

/-- **Row 4, as generated** (`NeedsAgentsWorst`, `f = n - 1`): at every size `N + 4`, every
admitted team below `n - 1` has `K_n` with that team, which every program fails. -/
theorem lb_dynamic_worst :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_0 model_dynamic
      model_dynamic_assumptions := by
  intro N
  refine ⟨N + 4, by omega, ⟨topInstance (N + 4) 2 (by omega), rfl, fun u => ?_, ?_⟩, ?_⟩
  · exact (assembleT_admits _ _ _ _).2 (topInstance_ok axes_dynamic _ trivial le_rfl)
  · change 2 < N + 4 - 1
    omega
  · intro w hn hadm hlt
    have hn' : w.n = N + 4 := hn
    have hlt' : w.team < w.n - 1 := hlt
    have h2 : 2 ≤ w.team := ((assembleT_admits _ _ _ _).1 (hadm holeProgram)).2.2.1
    refine ⟨topInstance (N + 4) w.team (by omega), rfl, rfl, fun u => ?_, fun u hs => ?_⟩
    · exact (assembleT_admits _ _ _ _).2 (topInstance_ok axes_dynamic _ trivial h2)
    · change BSolves axes_dynamic (u.runAlgorithm w.team) (topInstance (N + 4) w.team _) at hs
      have ht : (u.runAlgorithm w.team).agents = w.team := Nat.max_eq_right h2
      exact top_lower axes_dynamic rfl _ _ rfl (by rw [ht]; change w.team + 2 ≤ N + 4; omega) hs

/-- **Row 4 is not vacuous**: at every size of the shape, `holeProgram` solves `K_n` with the
threshold team `n - 1` (Observation 3.4, row 3). -/
theorem lb_dynamic_worst_nonvacuous (N : ℕ) :
    ∃ u w, model_dynamic.admits u w ∧ model_dynamic.size w = N + 4 ∧
      model_dynamic.team w = model_dynamic.size w - 1 ∧ model_dynamic.Solves u w := by
  have hok := topInstance_ok axes_dynamic (show N + 3 ≤ N + 4 by omega) trivial (by omega)
  refine ⟨holeProgram, topInstance (N + 4) (N + 3) (by omega),
    (assembleT_admits _ _ _ _).2 hok, rfl, rfl, ?_⟩
  exact hole_solves axes_dynamic _ hok (Or.inl (by change N + 4 ≤ N + 3 + 1; omega))

/-! ## Row 16: `Q_{m+1}` with a separated start -/

/-- A labelling of the nodes of `Q_{m+1}` by words of `m + 1` bits. -/
noncomputable def cubeE (m : ℕ) : Fin (2 ^ (m + 1)) ≃ (Fin (m + 1) → Bool) :=
  Fintype.equivOfCardEq (by simp)

/-- The cube `Q_{m+1}`. -/
noncomputable def cubeGraph (m : ℕ) : SimpleGraph (Fin (2 ^ (m + 1))) where
  Adj u v := (Finset.univ.filter fun i => cubeE m u i ≠ cubeE m v i).card = 1
  symm := ⟨fun u v h => by
    have : (Finset.univ.filter fun i => cubeE m v i ≠ cubeE m u i) =
        Finset.univ.filter fun i => cubeE m u i ≠ cubeE m v i := by
      ext i; simp [ne_comm]
    rw [this]; exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

theorem cube_adj (m : ℕ) : ∀ u v, (cubeGraph m).Adj u v ↔
    (Finset.univ.filter fun i => cubeE m u i ≠ cubeE m v i).card = 1 := fun _ _ => Iff.rfl

theorem cubeGraph_connected (m : ℕ) : (cubeGraph m).Connected :=
  cube_connected (cube_adj m) (by omega) (by positivity)

/-- The words of the last `m` bits, numbered. -/
noncomputable def restWords (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Fintype.equivOfCardEq (by simp)

/-- The word of agent `a`: `0…0` for the source agent, first bit `1` for the others. -/
noncomputable def cubeWord (m t : ℕ) (ht : t ≤ 2 ^ m + 1) (a : Fin t) : Fin (m + 1) → Bool :=
  if h : a.val = 0 then fun _ => false
  else Fin.cons true (restWords m ⟨a.val - 1, by omega⟩)

theorem cubeWord_zero (m t : ℕ) (ht : t ≤ 2 ^ m + 1) (a : Fin t) :
    cubeWord m t ht a 0 = decide (a.val ≠ 0) := by
  unfold cubeWord
  split_ifs with h <;> simp [h]

theorem cubeWord_injective (m t : ℕ) (ht : t ≤ 2 ^ m + 1) :
    Function.Injective (cubeWord m t ht) := by
  intro a b hab
  have h0 := congrFun hab 0
  rw [cubeWord_zero, cubeWord_zero] at h0
  by_cases ha : a.val = 0
  · have hb : b.val = 0 := by simpa [ha] using h0
    exact Fin.ext (ha.trans hb.symm)
  · have hb : b.val ≠ 0 := by simpa [ha] using h0
    unfold cubeWord at hab
    simp only [ha, hb, ↓reduceDIte] at hab
    have := (restWords m).injective (Fin.cons_injective2 hab).2
    have h' := congrArg Fin.val this
    simp only at h'
    exact Fin.ext (by omega)

/-- `Q_{m+1}` with `t ≤ 2^m + 1` agents: the source agent on `0…0`, the others in the half
whose first bit is `1`. -/
noncomputable def cubeInstance (m t : ℕ) (ht : t ≤ 2 ^ m + 1) : BInstance :=
  ⟨2 ^ (m + 1), cubeGraph m, t, fun a => (cubeE m).symm (cubeWord m t ht a)⟩

theorem cubeInstance_halfStart (m t : ℕ) (ht : t ≤ 2 ^ m + 1) :
    HalfStart (cubeInstance m t ht) := by
  refine ⟨m + 1, cubeE m, cube_adj m, 0, fun (a b : Fin t) ha hb => ?_⟩
  change cubeE m ((cubeE m).symm _) 0 ≠ cubeE m ((cubeE m).symm _) 0
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, cubeWord_zero, cubeWord_zero]
  simp [ha, hb]

theorem cubeInstance_ok (ax : BroadcastAxes) (htop : ax.topology = .hypercube) (m t : ℕ)
    (ht : t ≤ 2 ^ m + 1) (h2 : 2 ≤ t) : InstanceOk ax (cubeInstance m t ht) := by
  refine ⟨cubeGraph_connected m, by rw [htop]; exact ⟨m + 1, cubeE m, cube_adj m⟩, h2,
    fun a b h => ?_⟩
  exact cubeWord_injective m t ht ((cubeE m).symm.injective h)

/-- **Row 16, as generated** (`NeedsAgentsWorst`, `f = n/2`): at every size `2^(N+3)`, every
admitted team below `n/2` has `Q_{N+3}` with that team and a separated start, which every
program fails (Theorem 6.4). -/
theorem lb_hypercube_worst :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_hypercube_0
      model_dynamic_hypercube model_dynamic_hypercube_assumptions := by
  intro N
  have hpow : 2 ^ (N + 2 + 1) / 2 = 2 ^ (N + 2) := by
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have h4 : 4 ≤ 2 ^ (N + 2) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n := N)
    omega
  have hN : N ≤ 2 ^ (N + 2 + 1) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨2 ^ (N + 2 + 1), hN, ⟨cubeInstance (N + 2) 2 (by omega), rfl, fun u => ?_, ?_⟩, ?_⟩
  · exact (assembleT_admits _ _ _ _).2 (cubeInstance_ok _ rfl _ _ _ le_rfl)
  · change 2 < 2 ^ (N + 2 + 1) / 2
    omega
  · intro w hn hadm hlt
    have hn' : w.n = 2 ^ (N + 2 + 1) := hn
    have hlt' : w.team < w.n / 2 := hlt
    have h2 : 2 ≤ w.team := ((assembleT_admits _ _ _ _).1 (hadm holeProgram)).2.2.1
    have hk : w.team ≤ 2 ^ (N + 2) + 1 := by rw [hn', hpow] at hlt'; omega
    refine ⟨cubeInstance (N + 2) w.team hk, rfl, rfl, fun u => ?_, fun u => ?_⟩
    · exact (assembleT_admits _ _ _ _).2 (cubeInstance_ok _ rfl _ _ _ h2)
    · refine hypercube_lower_halfStart u _ (cubeInstance_halfStart _ _ _) ?_
      change w.team < 2 ^ (N + 2 + 1) / 2
      rw [← hn']
      exact hlt'

/-- **Row 16 is not vacuous**: some program solves an admitted hypercube instance from a
separated start (`holeProgram`, `Q_3`, five agents, Lemma 6.2), and the shape's own
inhabitation clause gives the smaller teams. -/
theorem lb_hypercube_worst_nonvacuous :
    ∃ u w, model_dynamic_hypercube.admits u w ∧ HalfStart w ∧ model_dynamic_hypercube.Solves u w :=
  hypercube_lower_halfStart_nonvacuous.2

end MobilityMatters.Survey.BroadcastAgents.WorstCase
