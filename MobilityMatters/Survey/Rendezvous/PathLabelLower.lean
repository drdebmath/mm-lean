module

public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTrees
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import MobilityMatters.Assemble.GraphAgents.RendezvousQuantities
public import MobilityMatters.Survey.Rendezvous.InternalRegular
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two labelled agents on a long path: the lower bounds, simultaneous start

Shared lemmas (hub task #6106) for the lower rows of [Bhagat2024Deterministic] on the variants
`rendezvous/labelled-infinite-trees` and `rendezvous/labelled-infinite-trees-simultaneous`.  The two
variants differ in the axis `start` only, so everything is stated for the axes `syncAxes σ` with an
arbitrary value `σ` of that axis.  `hard_instance` gives the instance and the run; each row file reads
its own model's time on that run.

The argument was first formalised in `Rows/LabelledInfiniteTreesSimultaneous.lean` (hub task #6099);
it is stated here because a row file does not import another row file.  Between the ends of a long
path every node looks the same, so the walk of an agent before a meeting depends on its label only
(`sync_lone`).  The block codes of [Dessmark2006Deterministic] Theorem 3.1 give two labels in
`[4^N, 2·4^N)` whose walks stay close (`exists_close_labels`).

| source | Lean name | status |
|---|---|---|
| [Dessmark2006Deterministic] Theorem 3.1, the pigeonhole on block codes | `exists_close_labels` | PROVED |
| [Bhagat2024Deterministic] Corollary 2.3, p. 20, on paths: hard labels at distance `d`, apart for `N h` rounds | `hard_instance` | PROVED (the witnesses are paths, internal degree `Δ = 2`, where `z(d) ≤ 2d + 1`) |
| [Bhagat2024Deterministic] Theorem 2.2, p. 19, for each degree `Δ ≥ 3` | `InfiniteTreesDegreeLower.ball_simultaneous`, `ball_delay` | PROVED in `Rows/InfiniteTreesDegreeLower.lean` |
-/

namespace MobilityMatters.Survey.Rendezvous.PathLabelLower

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Dispersion.PathInstance

/-- The axes of the labelled agents in (locally finite) trees, with the start axis `σ`. -/
abbrev syncAxes (σ : Start) : GraphAgentAxes := { axes_labelled_infinite_trees with start := σ }

/-- The meanings of `syncAxes σ`, for the goal of the family.  For `σ = .delay` they are the generated
`parts_labelled_infinite_trees`, by `rfl`. -/
noncomputable abbrev syncParts (σ : Start) : Parts :=
  { parts_labelled_infinite_trees with start := ⟨σ = .simultaneous⟩ }

variable (σ : Start)

/-! ## 1. The path instance -/

/-- The path of `m + 2` nodes with `k` agents, starts `st` and labels `lab`. -/
noncomputable def pathOf (m k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin (m + 2)) (lab : Fin k → ℕ) :
    GraphAgentInstance :=
  { pathInst m k hk with start := st, labels := lab }

/-- The path instance is well formed for distinct positive labels. -/
theorem pathOf_ok (m k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin (m + 2)) (lab : Fin k → ℕ)
    (hinj : Function.Injective lab) (hpos : ∀ i, 0 < lab i) :
    (syncParts σ).arbitraryInstanceOk
      (syncAxes σ) (pathOf m k hk st lab) := by
  have htree := pathGraph_isTree (m + 1)
  exact ⟨hk, hinj, hpos, ⟨hk, le_rfl, fun _ => rfl⟩, trivial, htree, fun _ => htree.1,
    fun _ _ _ huv => huv.symm, hk,
    ⟨inferInstanceAs (Countable (Fin (m + 2))), fun _ => Set.toFinite _⟩, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- The path is internally regular, with internal degree two. -/
theorem pathOf_regular (m k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin (m + 2)) (lab : Fin k → ℕ) :
    InternalRegular (pathOf m k hk st lab) := by
  classical
  refine ⟨by show 2 ≤ m + 2; omega, 2, fun v hv => le_antisymm ?_ hv⟩
  change Fin (m + 2) at v
  unfold nbrCount
  have hsub : ∀ u ∈ (Finset.univ.filter fun u : Fin (m + 2) =>
      (SimpleGraph.pathGraph (m + 2)).Adj v u), u.val ∈ ({v.val + 1, v.val - 1} : Finset ℕ) := by
    intro u hu
    have := (Finset.mem_filter.1 hu).2
    rw [SimpleGraph.pathGraph_adj] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h := Finset.card_le_card_of_injOn Fin.val hsub (Fin.val_injective.injOn)
  refine le_trans (le_of_eq ?_) (h.trans Finset.card_le_two)
  congr 1

/-- A walk on the path is at least as long as the difference of its ends. -/
theorem path_walk_ge {n : ℕ} {u v : Fin n} (q : (SimpleGraph.pathGraph n).Walk u v) :
    u.val ≤ v.val + q.length ∧ v.val ≤ u.val + q.length := by
  induction q with
  | nil => simp
  | cons h q ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The distance on the path is at least the difference of the nodes. -/
theorem path_dist_ge (m : ℕ) (u v : Fin (m + 2)) :
    u.val ≤ v.val + (SimpleGraph.pathGraph (m + 2)).dist u v ∧
      v.val ≤ u.val + (SimpleGraph.pathGraph (m + 2)).dist u v := by
  obtain ⟨q, hq⟩ := (SimpleGraph.pathGraph_connected (m + 1)).exists_walk_length_eq_dist u v
  rw [← hq]
  exact path_walk_ge q

/-- The distance on the path is at most the difference of the nodes. -/
theorem path_dist_le (m j : ℕ) (u v : Fin (m + 2)) (h : v.val = u.val + j) :
    (SimpleGraph.pathGraph (m + 2)).dist u v ≤ j := by
  induction j generalizing v with
  | zero =>
    obtain rfl : u = v := Fin.ext (by omega)
    simp
  | succ j ih =>
    have hv := v.isLt
    have h1 := ih ⟨u.val + j, by omega⟩ rfl
    have hadj : (SimpleGraph.pathGraph (m + 2)).Adj ⟨u.val + j, by omega⟩ v := by
      rw [SimpleGraph.pathGraph_adj]; left; show u.val + j + 1 = v.val; omega
    have hcon : (SimpleGraph.pathGraph (m + 2)).Connected :=
      SimpleGraph.pathGraph_connected (m + 1)
    have h2 := hcon.dist_triangle
      (u := u) (v := ⟨u.val + j, by omega⟩) (w := v)
    have h3 := SimpleGraph.dist_le hadj.toWalk
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h3
    omega

/-! ## 2. Two labels with close walks -/

/-- **The pigeonhole on block codes** ([Dessmark2006Deterministic] Theorem 3.1): for walks of
speed one, two labels of `[4^N, 2·4^N)` stay less than `d` apart during `N h` rounds, when
`3h ≤ d`, or `h = 1 ≤ d`. -/
theorem exists_close_labels (X : ℕ → ℕ → ℤ) (h0 : ∀ l, X l 0 = 0)
    (hstep : ∀ l t, X l t - 1 ≤ X l (t + 1) ∧ X l (t + 1) ≤ X l t + 1) (N h d : ℕ)
    (hN : 1 ≤ N) (hh : 0 < h) (hd : 3 * h ≤ d ∨ (h = 1 ∧ 1 ≤ d)) :
    ∃ a b : ℕ, 4 ^ N ≤ a ∧ a < 2 * 4 ^ N ∧ 4 ^ N ≤ b ∧ b < 2 * 4 ^ N ∧ a ≠ b ∧
      ∀ t ≤ N * h, X a t - X b t < d ∧ X b t - X a t < d := by
  classical
  have hlip : ∀ l s j, X l (s + j) - X l s ≤ j ∧ X l s - X l (s + j) ≤ j := by
    intro l s j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hstep l (s + j)
      rw [← Nat.add_assoc]
      push_cast
      omega
  have hhz : (0 : ℤ) < h := by exact_mod_cast hh
  let blk : ℕ → ℕ → ℤ := fun l i => X l (i * h) / h
  let code : ℕ → Fin N → ℤ := fun l i => blk l (i.val + 1) - blk l i.val
  have hmem : ∀ l ∈ Finset.Ico (4 ^ N) (2 * 4 ^ N),
      code l ∈ Fintype.piFinset fun _ : Fin N => ({-1, 0, 1} : Finset ℤ) := by
    intro l _
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := hlip l (i.val * h) h
    rw [← Nat.succ_mul] at h1
    have e1 : X l ((i.val + 1) * h) / h ≤ X l (i.val * h) / h + 1 := by
      rw [← Int.add_mul_ediv_right _ _ hhz.ne']
      exact Int.ediv_le_ediv hhz (by have := h1.1; simp only [Nat.succ_eq_add_one] at this; omega)
    have e2 : X l (i.val * h) / h ≤ X l ((i.val + 1) * h) / h + 1 := by
      rw [← Int.add_mul_ediv_right _ _ hhz.ne']
      exact Int.ediv_le_ediv hhz (by have := h1.2; simp only [Nat.succ_eq_add_one] at this; omega)
    show X l ((i.val + 1) * h) / h - X l (i.val * h) / h ∈ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : (Fintype.piFinset fun _ : Fin N => ({-1, 0, 1} : Finset ℤ)).card <
      (Finset.Ico (4 ^ N) (2 * 4 ^ N)).card := by
    have e1 : (Fintype.piFinset fun _ : Fin N => ({-1, 0, 1} : Finset ℤ)).card = 3 ^ N := by
      rw [Fintype.card_piFinset]; simp
    rw [e1, Nat.card_Ico]
    have : 3 ^ N < 4 ^ N := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  obtain ⟨a, ha, b, hb, hab, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmem
  rw [Finset.mem_Ico] at ha hb
  have hblk : ∀ i ≤ N, blk a i = blk b i := by
    intro i
    induction i with
    | zero => intro _; simp [blk, h0]
    | succ i ih =>
      intro hi
      have h1 : blk a (i + 1) - blk a i = blk b (i + 1) - blk b i := congrFun hc ⟨i, by omega⟩
      have := ih (by omega)
      omega
  refine ⟨a, b, ha.1, ha.2, hb.1, hb.2, hab, fun t ht => ?_⟩
  have hi : t / h ≤ N := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  have hq : X a (t / h * h) / h = X b (t / h * h) / h := hblk _ hi
  have hm := Nat.mod_lt t hh
  have ht' : t / h * h + t % h = t := Nat.div_add_mod' t h
  have la := hlip a (t / h * h) (t % h)
  have lb := hlip b (t / h * h) (t % h)
  rw [ht'] at la lb
  have ea := Int.mul_ediv_add_emod (X a (t / h * h)) h
  have eb := Int.mul_ediv_add_emod (X b (t / h * h)) h
  have a0 := Int.emod_nonneg (X a (t / h * h)) hhz.ne'
  have b0 := Int.emod_nonneg (X b (t / h * h)) hhz.ne'
  have a1 := Int.emod_lt_of_pos (X a (t / h * h)) hhz
  have b1 := Int.emod_lt_of_pos (X b (t / h * h)) hhz
  rw [hq] at ea
  generalize (h : ℤ) * (X b (t / h * h) / h) = z at ea eb
  constructor <;> omega

/-! ## 3. The lone run on the inner part of the path -/

section solo

variable (p : GraphAgentProgram)

/-- What a lone agent sees at a node at distance at least two from the last node and at least one
from the first. -/
def innerView (l : p.Mem 2) : AgentSnap (Fin p.agents) (p.Mem 2) (Fin 2) ℕ ℕ where
  entry := l.mem.entry
  degree := 2
  arrival := fun q => ⟨1 - q.val, by omega⟩
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- The displacement of an action on the inner part of the path. -/
def shift : AgentAct (Fin 2) → ℤ
  | .stay => 0
  | .leave q => if q.val = 0 then 1 else -1
  | .terminate => 0

/-- **The lone run** of a label: state, light and displacement after `t` rounds. -/
noncomputable def lone (l : ℕ) : ℕ → Fin p.states × p.Mem 2 × ℤ
  | 0 => (p.init, ⟨(p.initLight 2).mem, some l, (p.initLight 2).reg⟩, 0)
  | t + 1 =>
    let o := p.computeFixed 2 (lone l t).1 (innerView p (lone l t).2.1)
    (o.1, o.2.1, (lone l t).2.2 + shift o.2.2)

/-- The displacement changes by at most one per round. -/
theorem lone_step (l t : ℕ) : (lone p l t).2.2 - 1 ≤ (lone p l (t + 1)).2.2 ∧
    (lone p l (t + 1)).2.2 ≤ (lone p l t).2.2 + 1 := by
  have h : ∀ act, -1 ≤ shift act ∧ shift act ≤ 1 := by
    intro act
    cases act with
    | stay => simp [shift]
    | leave q => by_cases hq : q.val = 0 <;> simp [shift, hq]
    | terminate => simp [shift]
  have := h (p.computeFixed 2 (lone p l t).1 (innerView p (lone p l t).2.1)).2.2
  show _ ≤ (lone p l t).2.2 + _ ∧ (lone p l t).2.2 + _ ≤ _
  omega

/-- After `t` rounds the displacement is at most `t`. -/
theorem lone_abs (l t : ℕ) : -(t : ℤ) ≤ (lone p l t).2.2 ∧ (lone p l t).2.2 ≤ t := by
  induction t with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ t ih => have := lone_step p l t; push_cast; omega

end solo

section sync

variable (m k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin (m + 2)) (lab : Fin k → ℕ)
  (p : GraphAgentProgram) (h : p.agents = (pathOf m k hk st lab).team)

/-- The environment: empty whiteboards. -/
def emptyEnv : (graphAgentSystem (pathOf m k hk st lab) p).Adv := ⟨fun _ => 0, ()⟩

/-- **The synchronous run** on the path. -/
noncomputable def syncRun :
    ℕ → Common.Configuration (graphAgentSystem (pathOf m k hk st lab) p) p.stateType
  | 0 => (syncParts σ).initialConf (pathOf m k hk st lab) p h
  | t + 1 => Common.step (graphAgentSystem (pathOf m k hk st lab) p)
      (p.toAlgorithm (pathOf m k hk st lab)) Set.univ (emptyEnv m k hk st lab p) (syncRun t)

/-- The view of a lone agent at an inner node. -/
theorem look_inner (c : Fin p.agents → (graphAgentSystem (pathOf m k hk st lab) p).Pos ×
      (graphAgentSystem (pathOf m k hk st lab) p).Light) (i : Fin p.agents)
    (hapart : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) (v : Fin (m + 2)) (hv : (c i).1 = v)
    (h1 : 1 ≤ v.val) (h2 : v.val + 1 ≤ m) :
    (graphAgentSystem (pathOf m k hk st lab) p).look (emptyEnv m k hk st lab p) c i =
      innerView p (c i).2 := by
  have hdeg : pdeg m v = 2 := by
    unfold pdeg; rw [ite_eq_right]; omega
  show AgentSnap.mk _ _ _ _ _ _ _ _ = innerView p (c i).2
  unfold innerView
  congr 1
  · show pdeg m (c i).1 = 2
    rw [hv, hdeg]
  · funext q
    show (if q.val < pdeg m (c i).1 then prev m (c i).1 q else q) = _
    rw [hv, hdeg]
    refine (ite_eq_left (show q.val < 2 from q.isLt)).trans ?_
    obtain ⟨q, hq⟩ := q
    have hq2 : q < 2 := hq
    unfold prev
    interval_cases q
    · rw [ite_eq_left ⟨rfl, by omega, by omega⟩]; rfl
    · rw [ite_eq_right (by simp)]; rfl
  · funext j
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (hapart j h1)
    · rfl
  · dsimp only
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => Classical.byContradiction fun hne => hapart j hne hj, fun hj => hj ▸ rfl⟩

/-- A move at an inner node is the displacement of the action. -/
theorem move_inner (c : Fin p.agents → (graphAgentSystem (pathOf m k hk st lab) p).Pos ×
      (graphAgentSystem (pathOf m k hk st lab) p).Light) (i : Fin p.agents)
    (act : AgentAct (Fin 2)) (v v' : Fin (m + 2)) (hv : (c i).1 = v) (h1 : 1 ≤ v.val)
    (h2 : v.val + 1 ≤ m)
    (hv' : (graphAgentSystem (pathOf m k hk st lab) p).move (emptyEnv m k hk st lab p) c i act =
      v') : (v'.val : ℤ) = v.val + shift act := by
  have hdeg : pdeg m v = 2 := by
    unfold pdeg; rw [ite_eq_right]; omega
  subst hv
  cases act with
  | stay => subst hv'; show _ = _ + (0 : ℤ); rw [add_zero]; rfl
  | terminate => subst hv'; show _ = _ + (0 : ℤ); rw [add_zero]; rfl
  | leave q =>
    have e : v' = pnbr m (c i).1 q := by
      rw [← hv']
      refine ite_eq_left ?_
      show q.val < pdeg m (c i).1
      rw [hdeg]; exact q.isLt
    rw [e]
    generalize (c i).1 = v at *
    change Fin (m + 2) at v
    obtain ⟨q, hq⟩ := q
    unfold pnbr shift
    interval_cases q
    · rw [dite_eq_left ⟨rfl, by omega⟩]; simp
    · rw [dite_eq_right (by simp)]
      simp only [one_ne_zero, ite_false]
      omega

/-- **Before the agents meet, and while they are at inner nodes, the synchronous run is the lone
runs.** -/
theorem sync_lone (T : ℕ) (hst : ∀ i, T + 1 ≤ (st i).val ∧ (st i).val + T + 1 ≤ m) (t : ℕ)
    (ht : t ≤ T)
    (hapart : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncRun σ m k hk st lab p h s i).1.1 ≠ (syncRun σ m k hk st lab p h s j).1.1)
    (i : Fin p.agents) :
    ∃ v : Fin (m + 2), (syncRun σ m k hk st lab p h t i).1.1 = v ∧
      (v.val : ℤ) = (st (Fin.cast h i)).val + (lone p (lab (Fin.cast h i)) t).2.2 ∧
      (syncRun σ m k hk st lab p h t i).1.2 = (lone p (lab (Fin.cast h i)) t).2.1 ∧
      (syncRun σ m k hk st lab p h t i).2 = (lone p (lab (Fin.cast h i)) t).1 := by
  induction t generalizing i with
  | zero => exact ⟨st (Fin.cast h i), rfl, (add_zero _).symm, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨v, hv, hval, hlight, hstate⟩ :=
      ih (by omega) (fun s hs => hapart s (by omega)) i
    have habs := lone_abs p (lab (Fin.cast h i)) t
    have hs := hst (Fin.cast h i)
    have h1 : 1 ≤ v.val := by omega
    have h2 : v.val + 1 ≤ m := by omega
    set c := syncRun σ m k hk st lab p h t with hc
    have hlook := look_inner m k hk st lab p (fun j => (c j).1) i
      (fun j hj => hapart t (by omega) j i hj) v hv h1 h2
    have hcomp : (p.toAlgorithm (pathOf m k hk st lab)).compute (c i).2
        ((graphAgentSystem (pathOf m k hk st lab) p).look (emptyEnv m k hk st lab p)
          (fun j => (c j).1) i) =
        p.computeFixed 2 (lone p (lab (Fin.cast h i)) t).1
          (innerView p (lone p (lab (Fin.cast h i)) t).2.1) := by
      rw [hlook, hstate]
      exact congrArg (fun z => p.computeFixed 2 (lone p (lab (Fin.cast h i)) t).1
        (innerView p z)) hlight
    have hpos := Common.step_active_position (graphAgentSystem (pathOf m k hk st lab) p)
      (p.toAlgorithm (pathOf m k hk st lab)) Set.univ (emptyEnv m k hk st lab p) c (Set.mem_univ i)
    have hli := Common.step_active_light (graphAgentSystem (pathOf m k hk st lab) p)
      (p.toAlgorithm (pathOf m k hk st lab)) Set.univ (emptyEnv m k hk st lab p) c (Set.mem_univ i)
    have hsta := Common.step_active (graphAgentSystem (pathOf m k hk st lab) p)
      (p.toAlgorithm (pathOf m k hk st lab)) Set.univ (emptyEnv m k hk st lab p) c (Set.mem_univ i)
    rw [hcomp] at hpos hli hsta
    refine ⟨_, rfl, ?_, hli, hsta⟩
    have hmv := move_inner m k hk st lab p (fun j => (c j).1) i _ v _ hv h1 h2 hpos.symm
    refine hmv.trans ?_
    rw [hval, add_assoc]
    rfl

end sync

/-! ## 4. The lower bound -/

/-- The start nodes of the witness: `T + 1` and `T + 1 + d`. -/
def twoStarts (T d : ℕ) (i : Fin 2) : Fin (2 * T + d + 2 + 2) :=
  ⟨T + 1 + i.val * d, by
    have := i.isLt
    have : i.val * d ≤ 1 * d := Nat.mul_le_mul_right _ (by omega)
    omega⟩

/-- **The witness**: two agents at distance `d` on a path so long that no end is seen for `T`
rounds. -/
noncomputable def longPath (T d a b : ℕ) : GraphAgentInstance :=
  pathOf (2 * T + d + 2) 2 (by norm_num) (twoStarts T d) (fun i => if i.val = 0 then a else b)

/-- The initial distance of the witness is `d`. -/
theorem longPath_distance (T d a b : ℕ) :
    GraphAgentsArbitraryLabels.startDistance (longPath T d a b) = d := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i, j⟩ -
    change Fin 2 at i
    change Fin 2 at j
    show (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).dist (twoStarts T d i) (twoStarts T d j) ≤ d
    fin_cases i <;> fin_cases j
    · simp
    · exact path_dist_le _ d _ _ (by simp [twoStarts])
    · rw [SimpleGraph.dist_comm]; exact path_dist_le _ d _ _ (by simp [twoStarts])
    · simp
  · have h := (path_dist_ge _ (twoStarts T d 0) (twoStarts T d 1)).2
    have h2 : (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).dist (twoStarts T d 0)
        (twoStarts T d 1) ≤ GraphAgentsArbitraryLabels.startDistance (longPath T d a b) :=
      Finset.le_sup (f := fun ij : Fin 2 × Fin 2 => (SimpleGraph.pathGraph _).dist
        (twoStarts T d ij.1) (twoStarts T d ij.2)) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
    simp [twoStarts] at h
    simp [twoStarts] at h2
    omega

/-- The ball of radius `d` around a start has between `d` and `2d + 1` nodes. -/
theorem longPath_ball (T d a b : ℕ) :
    d ≤ startBall (longPath T d a b) ∧ startBall (longPath T d a b) ≤ 2 * d + 1 := by
  classical
  have hD := longPath_distance T d a b
  have hball : startBall (longPath T d a b) = Finset.univ.sup fun i : Fin 2 =>
      (Finset.univ.filter fun v : Fin (2 * T + d + 2 + 2) =>
        (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).Reachable (twoStarts T d i) v ∧
          (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).dist (twoStarts T d i) v ≤ d).card := by
    unfold startBall
    rw [hD]
    refine Finset.sup_congr rfl fun i _ => ?_
    congr 1
  rw [hball]
  constructor
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin d)))
      (t := Finset.univ.filter fun v : Fin (2 * T + d + 2 + 2) =>
        (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).Reachable (twoStarts T d 0) v ∧
          (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).dist (twoStarts T d 0) v ≤ d)
      (fun j => ⟨T + 1 + j.val, by omega⟩)
      (by
        intro j _
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (SimpleGraph.pathGraph_connected _).preconnected _ _, ?_⟩)
        exact (path_dist_le _ j.val _ _ (by simp [twoStarts])).trans j.isLt.le)
      (by
        intro x _ y _ hxy
        have := congrArg Fin.val hxy
        dsimp only at this
        exact Fin.ext (by omega))
    simpa using h
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.card_le_card_of_injOn (t := Finset.Icc ((twoStarts T d i).val - d)
        ((twoStarts T d i).val + d)) Fin.val
      (s := Finset.univ.filter fun v : Fin (2 * T + d + 2 + 2) =>
        (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).Reachable (twoStarts T d i) v ∧
          (SimpleGraph.pathGraph (2 * T + d + 2 + 2)).dist (twoStarts T d i) v ≤ d)
      (by
        intro v hv
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2.2
        have h2 := path_dist_ge _ (twoStarts T d i) v
        exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      Fin.val_injective.injOn
    rw [Nat.card_Icc] at h
    omega

/-- **The hard instance**: for every two-agent program there are labels of `[4^N, 2·4^N)` with which
the agents of a long path, at distance `d`, are on different nodes in the rounds `0, …, N h` of an
admitted run that activates both agents in every round. -/
theorem hard_instance (p : GraphAgentProgram) (hA : p.agents = 2) (N h d : ℕ) (hN : 1 ≤ N)
    (hh : 0 < h) (hd : 3 * h ≤ d ∨ (h = 1 ∧ 1 ≤ d)) :
    ∃ w : GraphAgentInstance, (syncParts σ).arbitraryInstanceOk (syncAxes σ) w ∧
      InternalRegular w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      d ≤ startBall w ∧ startBall w ≤ 2 * d + 1 ∧
      Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      ∃ (hag : p.agents = w.team)
        (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)),
        (∀ t, e.sched t = Set.univ) ∧ e.conf 0 = (syncParts σ).initialConf w p hag ∧
        (syncParts σ).execOk (syncAxes σ) w hag e ∧
        ∀ t, t ≤ N * h → ∀ i j : Fin p.agents, i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1 := by
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hclose⟩ := exists_close_labels
    (fun l t => (lone p l t).2.2) (fun _ => rfl) (lone_step p) N h d hN hh hd
  have h4 : 0 < 4 ^ N := by positivity
  have hadm : (syncParts σ).arbitraryInstanceOk (syncAxes σ) (longPath (N * h) d a b) := by
    refine pathOf_ok σ _ _ _ _ _ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      show 0 < if i.val = 0 then a else b
      split_ifs <;> omega
  have hL : GraphAgentsArbitraryLabels.labelSpace (longPath (N * h) d a b) < 2 * 4 ^ N ∧
      4 ^ N ≤ GraphAgentsArbitraryLabels.labelSpace (longPath (N * h) d a b) := by
    constructor
    · refine (Finset.sup_lt_iff (by simp)).2 fun i _ => ?_
      show (if i.val = 0 then a else b) < _
      split_ifs <;> assumption
    · exact ha1.trans (GraphAgentsArbitraryLabels.label_le_space (longPath (N * h) d a b)
        (0 : Fin 2))
  have hball := longPath_ball (N * h) d a b
  have hag : p.agents = (longPath (N * h) d a b).team := hA
  refine ⟨longPath (N * h) d a b, hadm, pathOf_regular _ _ _ _ _, longPath_distance _ _ _ _,
    hball.1, hball.2, ?_, hag,
    { conf := syncRun σ _ _ _ _ _ p hag
      sched := fun _ => Set.univ
      adv := fun _ => emptyEnv _ _ _ _ _ p },
    fun _ => rfl, rfl,
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun hf => absurd hf
      (show ¬ GraphAgentFamily.rendezvous = .blackHoleSearch by decide)⟩, ?_⟩
  · have e : 4 ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
    rw [e] at hL
    have h1 := (Nat.le_log2 (by omega)).2 hL.2
    have h2 := (Nat.log2_lt (n := GraphAgentsArbitraryLabels.labelSpace (longPath (N * h) d a b))
      (k := 2 * N + 1) (by omega)).2 (by rw [pow_succ]; omega)
    omega
  · -- the agents are apart in the first `N h` rounds
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro ht i j hij heq
    have hst : ∀ i : Fin 2, N * h + 1 ≤ (twoStarts (N * h) d i).val ∧
        (twoStarts (N * h) d i).val + N * h + 1 ≤ 2 * (N * h) + d + 2 := by
      intro i
      have : i.val * d ≤ 1 * d := Nat.mul_le_mul_right _ (by omega)
      simp only [twoStarts]
      omega
    obtain ⟨v, hv, hv', -⟩ := sync_lone σ _ _ _ _ _ p hag (N * h) hst t ht
      (fun s hs => ih s hs (by omega)) i
    obtain ⟨u, hu, hu', -⟩ := sync_lone σ _ _ _ _ _ p hag (N * h) hst t ht
      (fun s hs => ih s hs (by omega)) j
    obtain rfl : v = u := hv.symm.trans (heq.trans hu)
    have hcl := hclose t ht
    have hi2 : i.val < 2 := hA ▸ i.isLt
    have hj2 : j.val < 2 := hA ▸ j.isLt
    have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    have hv2 : (v.val : ℤ) = ((N * h + 1 + i.val * d : ℕ) : ℤ) +
      (lone p (if i.val = 0 then a else b) t).2.2 := hv'
    have hu2 : (v.val : ℤ) = ((N * h + 1 + j.val * d : ℕ) : ℤ) +
      (lone p (if j.val = 0 then a else b) t).2.2 := hu'
    rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
      ⟨h0, h1⟩ | ⟨h1, h0⟩
    · simp only [h0, h1, ite_true, one_ne_zero, ite_false] at hv2 hu2
      push_cast at hv2 hu2
      omega
    · simp only [h0, h1, ite_true, one_ne_zero, ite_false] at hv2 hu2
      push_cast at hv2 hu2
      omega

end MobilityMatters.Survey.Rendezvous.PathLabelLower
