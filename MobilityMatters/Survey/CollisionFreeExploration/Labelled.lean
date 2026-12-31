module

public import MobilityMatters.Survey.CollisionFreeExploration.TreeCover
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.LabelledTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.MapTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.LabelledTrees

@[expose] public section

/-!
# Collision-free exploration with labelled nodes: the rows (6 Nov 2026)

The rows of the variants `map-trees`, `labelled-trees` and `labelled` of the family
`collision-free-exploration` ([Czyzowicz2017Collisionfree]).

* **Upper bound on labelled trees** (`obligation_Czyzowicz2017Collisionfree_labelled_trees_0`):
  the phase algorithm with the colour rotation (`Flow.flowAlg TreeCover.treeSched`), which knows
  nothing, solves every well-formed instance on a labelled tree within `32 n²` rounds.
* **The star** (`starG n`, centre `0`, `n - 1` leaves) with `n` agents: an agent enters the
  centre at least `n - 2` times (it visits the `n - 1` leaves, and between two leaves it passes
  through the centre), and no two agents enter it in one round, so the time is at least
  `n (n - 2)` (`star_time`).  This is the congestion argument of Theorem 3.2 of the paper,
  and gives the `Ω(n²)` rows of `labelled-trees` and `labelled`.
* **`map-trees`, lower bound** (`obligation_lb_Czyzowicz2017Collisionfree_map_trees_0`, with
  the growth clause since the generator repair of 6 Nov 2026): the stars, on which
  `n Δ = n (n - 1) ≤ 2 · n (n - 2) + 2`.

The time is the route length of the paper (the last round in which an agent moves,
`SettledBy`; repaired on 6 Nov 2026, it counted the round of the stop before), so the star
bound is stated for every round after which no agent moves.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Labelled

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Flow
open MobilityMatters.Survey.CollisionFreeExploration.TreeCover

/-! ## Facts about every run -/

/-- An agent stays or crosses a port. -/
theorem pos_succ (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ) (i : Fin w.k) :
    pos axes alg w (t + 1) i = pos axes alg w t i ∨
      ∃ p, p < w.g.deg (pos axes alg w t i) ∧ w.g.nbr (pos axes alg w t i) p =
        pos axes alg w (t + 1) i := by
  unfold pos
  have e : run axes alg w (t + 1) i = step axes alg w t (run axes alg w t) i := rfl
  rw [e]
  unfold step
  split_ifs
  · left; rfl
  · simp only
    generalize alg.act _ _ = a
    cases a with
    | stay => left; rfl
    | stop => left; rfl
    | move p =>
      simp only [applyAct, CFGraph.after]
      split_ifs with hp
      · right; exact ⟨p, hp, rfl⟩
      · left; rfl

/-- An agent stops where it is. -/
theorem pos_of_stop (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ) (i : Fin w.k)
    (h0 : (run axes alg w t i).stopped = false) (h1 : (run axes alg w (t + 1) i).stopped = true) :
    pos axes alg w (t + 1) i = pos axes alg w t i := by
  unfold pos
  revert h1
  show (step axes alg w t (run axes alg w t) i).stopped = true →
    (step axes alg w t (run axes alg w t) i).pos = _
  unfold step
  split_ifs
  · intro _; rfl
  · simp only
    generalize alg.act _ _ = a
    cases a with
    | stay => intro h; simp [applyAct] at h
    | stop => intro _; rfl
    | move p => intro h; simp [applyAct] at h

theorem stopped_mono (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (i : Fin w.k) {s t : ℕ}
    (hst : s ≤ t) (h : (run axes alg w s i).stopped = true) :
    run axes alg w t i = run axes alg w s i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  exact run_add_of_stopped axes alg w s i h d

/-- **No agent moves after `T`**, for an instance whose agents are all awake from round `0`. -/
theorem settledBy_iff (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (hwake : ∀ i, w.wake i = 0)
    (T : ℕ) : SettledBy axes alg w T ↔ ∀ i s, pos axes alg w (T + s) i = pos axes alg w T i := by
  have hl : lastWake w = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by rw [hwake])
  unfold SettledBy; rw [hl, zero_add]

/-- Every visit happens by a round after which the agent does not move. -/
theorem visit_before_settled (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (i : Fin w.k)
    {T t : ℕ} (hT : ∀ s, pos axes alg w (T + s) i = pos axes alg w T i) :
    ∃ t', t' ≤ T ∧ pos axes alg w t' i = pos axes alg w t i := by
  rcases le_or_gt t T with h | h
  · exact ⟨t, h, rfl⟩
  · refine ⟨T, le_rfl, ?_⟩
    rw [show t = T + (t - T) by omega, hT]

/-- Every visit happens by the time the agent has stopped. -/
theorem visit_before (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (i : Fin w.k) {T t : ℕ}
    (hT : (run axes alg w T i).stopped = true) :
    ∃ t', t' ≤ T ∧ pos axes alg w t' i = pos axes alg w t i := by
  rcases le_or_gt t T with h | h
  · exact ⟨t, h, rfl⟩
  · refine ⟨T, le_rfl, ?_⟩
    unfold pos; rw [stopped_mono axes alg w i h.le hT]

/-! ## The star -/

/-- The **star** with `n` nodes: the centre `0`, whose port `p` leads to the leaf `p + 1`, and
the leaves, whose only port leads to the centre. -/
def starG (n : ℕ) : CFGraph where
  n := n
  deg v := if v.val = 0 then n - 1 else 1
  nbr v p := if v.val = 0 then ⟨(p + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)⟩
    else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt⟩
  back v _ := if v.val = 0 then 0 else v.val - 1

theorem starG_deg (n : ℕ) (v : Fin (starG n).n) :
    (starG n).deg v = if v.val = 0 then n - 1 else 1 := rfl

theorem starG_back (n : ℕ) (v : Fin (starG n).n) (p : ℕ) :
    (starG n).back v p = if v.val = 0 then 0 else v.val - 1 := rfl

theorem starG_nbr (n : ℕ) (v : Fin (starG n).n) (p : ℕ) :
    ((starG n).nbr v p).val = if v.val = 0 then (p + 1) % n else 0 := by
  by_cases h : v.val = 0
  · rw [if_pos h]
    show (if v.val = 0 then _ else _ : Fin n).val = _
    rw [if_pos h]
  · rw [if_neg h]
    show (if v.val = 0 then _ else _ : Fin n).val = _
    rw [if_neg h]

theorem starG_lt (n : ℕ) (v : Fin (starG n).n) : v.val < n := v.isLt

theorem starG_portsOk (n : ℕ) : (starG n).PortsOk := by
  refine ⟨?_, ?_, ?_⟩
  · intro v p hp
    have hvn := starG_lt n v
    rw [starG_deg] at hp
    by_cases hv : v.val = 0
    · rw [if_pos hv] at hp
      have hm : (p + 1) % n = p + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : ((starG n).nbr v p).val = p + 1 := by rw [starG_nbr, if_pos hv, hm]
      refine ⟨?_, ?_, ?_⟩
      · rw [starG_deg, starG_back, if_pos hv, if_neg (by omega)]; omega
      · rw [Fin.ext_iff, starG_nbr, starG_back, if_pos hv, if_neg (by omega), hv]
      · rw [starG_back, h1, if_neg (by omega)]; omega
    · rw [if_neg hv] at hp
      have h1 : ((starG n).nbr v p).val = 0 := by rw [starG_nbr, if_neg hv]
      refine ⟨?_, ?_, ?_⟩
      · rw [starG_deg, starG_back, if_pos h1, if_neg hv]; omega
      · rw [Fin.ext_iff, starG_nbr, starG_back, if_pos h1, if_neg hv,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [starG_back, if_pos h1]; omega
  · intro v p hp e
    have hvn := starG_lt n v
    rw [starG_deg] at hp
    rw [Fin.ext_iff, starG_nbr] at e
    split_ifs at e hp with hv
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
    · omega
  · intro v p q hp hq e
    have hvn := starG_lt n v
    rw [starG_deg] at hp hq
    rw [Fin.ext_iff, starG_nbr, starG_nbr] at e
    split_ifs at e hp hq with hv
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
    · omega

theorem starG_connected (n : ℕ) : (starG n).Connected := by
  intro u v
  have hu := starG_lt n u
  have hv := starG_lt n v
  by_cases h0u : u.val = 0 <;> by_cases h0v : v.val = 0
  · exact ⟨[], by simp only [CFGraph.endNode, CFGraph.walkEnd, Option.map_some]
                  exact congrArg some (Fin.ext (by omega))⟩
  · refine ⟨[v.val - 1], ?_⟩
    simp only [CFGraph.endNode, CFGraph.walkEnd]
    rw [if_pos (by rw [starG_deg, if_pos h0u]; omega)]
    simp only [Option.map_some]
    exact congrArg some (Fin.ext (by rw [starG_nbr, if_pos h0u, Nat.mod_eq_of_lt (by omega)]; omega))
  · refine ⟨[0], ?_⟩
    simp only [CFGraph.endNode, CFGraph.walkEnd]
    rw [if_pos (by rw [starG_deg, if_neg h0u]; omega)]
    simp only [Option.map_some]
    exact congrArg some (Fin.ext (by rw [starG_nbr, if_neg h0u]; omega))
  · refine ⟨[0, v.val - 1], ?_⟩
    have hc : ((starG n).nbr u 0).val = 0 := by rw [starG_nbr, if_neg h0u]
    simp only [CFGraph.endNode, CFGraph.walkEnd]
    rw [if_pos (by rw [starG_deg, if_neg h0u]; omega),
      if_pos (by rw [starG_deg, if_pos hc]; omega)]
    simp only [Option.map_some]
    exact congrArg some (Fin.ext (by rw [starG_nbr, if_pos hc, Nat.mod_eq_of_lt (by omega)]; omega))

theorem starG_tree (n : ℕ) (hn : 1 ≤ n) : ∑ v, (starG n).deg v + 2 = 2 * (starG n).n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change ∑ v : Fin (m + 1), (if v.val = 0 then m + 1 - 1 else 1) + 2 = 2 * (m + 1)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- `n` agents on the star, one on every node, woken together. -/
abbrev starInst (n : ℕ) : CFInstance where
  g := starG n
  k := n
  start := fun i => i
  wake := fun _ => 0
  bound := n

theorem starInst_wf (axes : CFAxes) (hteam : axes.team = .any)
    (htop : axes.topology = .tree ∨ axes.topology = .arbitrary) (n : ℕ) (hn : 2 ≤ n) :
    WellFormed axes (starInst n) := by
  refine ⟨starG_portsOk n, starG_connected n, fun a b h => h, ?_, fun _ => le_rfl,
    fun _ _ => rfl, ?_⟩
  · rw [hteam]; exact ⟨hn, le_rfl⟩
  · rcases htop with h | h <;> rw [h]
    · exact starG_tree n (by omega)
    · trivial

/-- The centre of the star. -/
def ctr (n : ℕ) (hn : 0 < n) : Fin (starG n).n := ⟨0, hn⟩

/-- On the star, a move is to or from the centre. -/
theorem star_move (n : ℕ) (hn : 0 < n) {u v : Fin (starG n).n}
    (h : u = v ∨ ∃ p, p < (starG n).deg u ∧ (starG n).nbr u p = v) (hne : u ≠ v) :
    u = ctr n hn ∨ v = ctr n hn := by
  rcases h with h | ⟨p, -, hp⟩
  · exact absurd h hne
  · by_cases hu : u.val = 0
    · left; exact Fin.ext hu
    · right; rw [← hp]; exact Fin.ext (by rw [starG_nbr, if_neg hu]; rfl)

section StarCount

variable (axes : CFAxes) (alg : CFAlgo) (n : ℕ) (hn : 2 ≤ n)

/-- The rounds before `T` in which agent `i` enters the centre. -/
def entries (T : ℕ) (i : Fin (starInst n).k) (hn0 : 0 < n) : Finset ℕ :=
  (Finset.range T).filter fun r =>
    pos axes alg (starInst n) r i ≠ ctr n hn0 ∧ pos axes alg (starInst n) (r + 1) i = ctr n hn0

/-- The leaves agent `i` has visited by round `t`. -/
def leavesSeen (t : ℕ) (i : Fin (starInst n).k) (hn0 : 0 < n) : Finset (Fin (starG n).n) :=
  ((Finset.range (t + 1)).image fun r => pos axes alg (starInst n) r i).filter
    (· ≠ ctr n hn0)

/-- **The potential**: the leaves visited are paid for by the entries into the centre, plus one
for the leaf the agent is on. -/
theorem leaves_le (i : Fin (starInst n).k) (hn0 : 0 < n) :
    ∀ t, (leavesSeen axes alg n t i hn0).card ≤ (entries axes alg n t i hn0).card +
      (if pos axes alg (starInst n) t i ≠ ctr n hn0 then 1 else 0)
  | 0 => by
    unfold leavesSeen entries
    simp only [zero_add, Finset.range_one, Finset.image_singleton, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty]
    split_ifs with h
    · rw [Finset.filter_singleton, if_pos h]; simp
    · rw [Finset.filter_singleton, if_neg h]; simp
  | t + 1 => by
    have ih := leaves_le i hn0 t
    have hS : leavesSeen axes alg n (t + 1) i hn0 =
        leavesSeen axes alg n t i hn0 ∪
          ({pos axes alg (starInst n) (t + 1) i} : Finset _).filter (· ≠ ctr n hn0) := by
      unfold leavesSeen
      rw [Finset.range_add_one, Finset.image_insert, Finset.insert_eq, Finset.filter_union,
        Finset.union_comm]
    have hE : (entries axes alg n (t + 1) i hn0).card = (entries axes alg n t i hn0).card +
        (if pos axes alg (starInst n) t i ≠ ctr n hn0 ∧
          pos axes alg (starInst n) (t + 1) i = ctr n hn0 then 1 else 0) := by
      unfold entries
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [hS, hE]
    by_cases hc : pos axes alg (starInst n) (t + 1) i = ctr n hn0
    · rw [Finset.filter_singleton, if_neg (by simp [hc]), Finset.union_empty]
      simp only [hc, ne_eq, not_true_eq_false, ite_false, add_zero, and_true]
      exact ih
    · have hmv := pos_succ axes alg (starInst n) t i
      by_cases hsame : pos axes alg (starInst n) (t + 1) i = pos axes alg (starInst n) t i
      · have hmem : pos axes alg (starInst n) (t + 1) i ∈ leavesSeen axes alg n t i hn0 := by
          unfold leavesSeen
          rw [Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨t, Finset.mem_range.2 (by omega), hsame.symm⟩, hc⟩
        rw [Finset.filter_singleton, if_pos hc, Finset.union_eq_left.2 (by simpa using hmem)]
        rw [hsame] at hc ⊢
        simp only [hc]
        simpa [hc] using ih
      · have hct : pos axes alg (starInst n) t i = ctr n hn0 := by
          rcases star_move n hn0 (hmv.imp Eq.symm id) (Ne.symm hsame) with h | h
          · exact h
          · exact absurd h hc
        rw [hct] at ih
        simp only [ne_eq, not_true_eq_false, ite_false, add_zero] at ih
        simp only [hct, ne_eq, not_true_eq_false, false_and, ite_false, add_zero, hc,
          not_false_eq_true, ite_true]
        calc _ ≤ (leavesSeen axes alg n t i hn0).card +
              (({pos axes alg (starInst n) (t + 1) i} : Finset _).filter (· ≠ ctr n hn0)).card :=
              Finset.card_union_le _ _
          _ ≤ (leavesSeen axes alg n t i hn0).card + 1 := by
              gcongr
              exact (Finset.card_filter_le _ _).trans (by simp)
          _ ≤ _ := by omega

include hn in
/-- **The star needs `n (n - 2)` rounds**: every algorithm that solves the star with `n`
agents moves some agent in a round after `n (n - 2) - 1`. -/
theorem star_time (hs : Solves axes alg (starInst n)) (hcov : axes.coverage = .each) (T : ℕ)
    (hT : ∀ i s, pos axes alg (starInst n) (T + s) i = pos axes alg (starInst n) T i) :
    n * (n - 2) ≤ T := by
  classical
  have hn0 : 0 < n := by omega
  -- every agent enters the centre at least `n - 2` times
  have hag : ∀ i, n - 2 ≤ (entries axes alg n T i hn0).card := by
    intro i
    have h := leaves_le axes alg n i hn0 T
    have hall : (Finset.univ.filter (· ≠ ctr n hn0)) ⊆ leavesSeen axes alg n T i hn0 := by
      intro v hv
      have hcv := hs.2.1
      unfold Covers at hcv; rw [hcov] at hcv
      obtain ⟨t, ht⟩ := hcv i v
      obtain ⟨t', ht', e⟩ := visit_before_settled axes alg (starInst n) i (hT i) (t := t)
      unfold leavesSeen
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨t', Finset.mem_range.2 (by omega), e.trans ht⟩, (Finset.mem_filter.1 hv).2⟩
    have hcard : (Finset.univ.filter (· ≠ ctr n hn0)).card = n - 1 := by
      rw [Finset.filter_ne' Finset.univ, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      rfl
    have := Finset.card_le_card hall
    split_ifs at h <;> omega
  -- no two agents enter the centre in one round
  have hround : ∀ r, (Finset.univ.filter fun i : Fin (starInst n).k =>
      pos axes alg (starInst n) r i ≠ ctr n hn0 ∧
        pos axes alg (starInst n) (r + 1) i = ctr n hn0).card ≤ 1 := by
    intro r
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hs.1 (r + 1) a b hab ((Finset.mem_filter.1 ha).2.2.trans (Finset.mem_filter.1 hb).2.2.symm)
  have hsum : ∑ i : Fin (starInst n).k, (entries axes alg n T i hn0).card ≤ T := by
    unfold entries
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _r ∈ Finset.range T, 1 := by
          apply Finset.sum_le_sum
          intro r _
          rw [← Finset.card_filter]
          exact hround r
      _ = T := by simp
  calc n * (n - 2) = ∑ _i : Fin (starInst n).k, (n - 2) := by simp
    _ ≤ ∑ i : Fin (starInst n).k, (entries axes alg n T i hn0).card :=
        Finset.sum_le_sum fun i _ => hag i
    _ ≤ T := hsum

end StarCount

/-! ## The generic statements on a model of the family -/

/-- In a model of the family on labelled nodes with the star admitted, every algorithm that
solves every instance has time at least `n (n - 2)` on the star. -/
theorem star_needs (axes : CFAxes) (hteam : axes.team = .any)
    (htop : axes.topology = .tree ∨ axes.topology = .arbitrary) (hcov : axes.coverage = .each) :
    NeedsOmegaTimeT (assemble axes familyGoal) (fun w => (assemble axes familyGoal).size w ^ 2) := by
  classical
  intro alg' hsol'
  refine ⟨4, by norm_num, fun N => ?_⟩
  let n := N + 3
  let w : (assemble axes familyGoal).World := ⟨starInst n, starInst_wf axes hteam htop n (by omega)⟩
  refine ⟨w, trivial, trivial, ?_, ?_⟩
  · show N ≤ (N + 3) ^ 2
    nlinarith
  · by_cases hb : (assemble axes familyGoal).timeBounded alg' w
    · right
      have hs : Solves axes alg'.1 (starInst n) := hsol' w trivial trivial
      show n ^ 2 ≤ 4 * time axes alg'.1 (starInst n) + 4
      have hspec := settledBy_time axes alg'.1 (starInst n) hb
      rw [settledBy_iff axes alg'.1 (starInst n) (fun _ => rfl)] at hspec
      have := star_time axes alg'.1 n (by omega) hs hcov _ hspec
      have h2 : n ^ 2 ≤ 4 * (n * (n - 2)) + 4 := by
        have : n - 2 + 2 = n := by omega
        nlinarith
      omega
    · left; exact hb

/-- **The phase algorithm with the colour rotation solves every instance of a tree variant on
labelled nodes, within `32 n²` rounds.** -/
theorem tree_claim (axes : CFAxes) (ha : FlowAxes axes) (hteam : axes.team = .any)
    (hstart : axes.start = .simultaneous) (htop : axes.topology = .tree) :
    ClaimT (assemble axes familyGoal) Bound.finite Bound.finite Bound.finite
      (Bound.bigO fun w => (assemble axes familyGoal).size w ^ 2) := by
  classical
  let alg : (assemble axes familyGoal).Algo := ⟨flowAlg treeSched, flowAlg_admissible _ _⟩
  have key : ∀ w : (assemble axes familyGoal).World,
      Solves axes (flowAlg treeSched) w.1 ∧
        StoppedBy axes (flowAlg treeSched) w.1 (startOf treeSched (jf w.1.g.n + 1)) := by
    intro w
    have hw := w.2
    have htree : ∑ v, w.1.g.deg v + 2 = 2 * w.1.g.n := by
      have := hw.2.2.2.2.2.2; rw [htop] at this; exact this
    exact flow_solves ha treeSched treeSched_ok w.1 hw (hw.2.2.2.2.2.1 hstart)
      (fun j => treeSched_cov w.1.g hw.1 hw.2.1 htree _)
  refine ⟨alg, 0, ⟨?_, trivial, trivial, ?_, ?_⟩⟩
  · exact ⟨⟨starInst 2, starInst_wf axes hteam (Or.inl htop) 2 le_rfl⟩, trivial, trivial⟩
  · refine ⟨⟨32, fun w _ => ?_⟩, fun w _ => ⟨_, settledBy_of_stoppedBy axes _ _ (key w).2⟩⟩
    have hn : 2 ≤ w.1.g.n := by
      have := w.2.2.2.2.1; rw [hteam] at this; exact this.1.trans this.2
    have hT := settledBy_of_stoppedBy axes _ _ (key w).2
    have h1 : time axes (flowAlg treeSched) w.1 ≤ startOf treeSched (jf w.1.g.n + 1) :=
      time_le_of_settledBy axes _ _ hT
    have h2 := treeSched_time w.1.g.n hn
    show time axes (flowAlg treeSched) w.1 ≤ 32 * w.1.g.n ^ 2 + 32
    omega
  · exact fun w _ => (key w).1

/-- **Some algorithm solves every instance** of a tree variant on labelled nodes. -/
theorem tree_solvable (axes : CFAxes) (ha : FlowAxes axes) (hstart : axes.start = .simultaneous)
    (htop : axes.topology = .tree) :
    ∃ alg : (assemble axes familyGoal).Algo, ∀ w, (assemble axes familyGoal).Solves alg w := by
  refine ⟨⟨flowAlg treeSched, flowAlg_admissible _ _⟩, fun w => ?_⟩
  have hw := w.2
  have htree : ∑ v, w.1.g.deg v + 2 = 2 * w.1.g.n := by
    have := hw.2.2.2.2.2.2; rw [htop] at this; exact this
  exact (flow_solves ha treeSched treeSched_ok w.1 hw (hw.2.2.2.2.2.1 hstart)
    (fun j => treeSched_cov w.1.g hw.1 hw.2.1 htree _)).1

/-! ## The rows -/

theorem flowAxes_labelled_trees : FlowAxes axes_labelled_trees := ⟨rfl, rfl, rfl⟩
theorem flowAxes_labelled : FlowAxes axes_labelled := ⟨rfl, rfl, rfl⟩
theorem flowAxes_map_trees : FlowAxes axes_map_trees := ⟨rfl, rfl, rfl⟩

/-- **Row `labelled-trees`, upper bound `O(n²)`** [Czyzowicz2017Collisionfree, Theorem 4.1]:
the phase algorithm with the colour rotation, which knows nothing, solves every instance on a
labelled tree within `32 n² + 32` rounds. -/
theorem obligation_Czyzowicz2017Collisionfree_labelled_trees_0 :
    Claims.collision_free_exploration.obligation_Czyzowicz2017Collisionfree_labelled_trees_0
      model_labelled_trees model_labelled_trees_assumptions :=
  tree_claim axes_labelled_trees flowAxes_labelled_trees rfl rfl rfl

/-- **Row `labelled-trees`, lower bound `Ω(n²)`** [Czyzowicz2017Collisionfree, Theorem 3.2]:
the star with `n` agents. -/
theorem obligation_lb_Czyzowicz2017Collisionfree_labelled_trees_0 :
    Claims.collision_free_exploration.obligation_lb_Czyzowicz2017Collisionfree_labelled_trees_0
      model_labelled_trees model_labelled_trees_assumptions :=
  star_needs axes_labelled_trees rfl (Or.inl rfl) rfl

/-- **Non-vacuity** of the lower bound: some algorithm solves every instance of the model. -/
theorem labelled_trees_solvable :
    ∃ alg : model_labelled_trees.Algo, ∀ w, model_labelled_trees.Solves alg w :=
  tree_solvable axes_labelled_trees flowAxes_labelled_trees rfl rfl

/-- **Row `labelled-trees`, `Θ(n²)`.** -/
theorem obligation_optimal_time_labelled_trees :
    Claims.collision_free_exploration.obligation_optimal_time_labelled_trees
      model_labelled_trees model_labelled_trees_assumptions :=
  ⟨obligation_Czyzowicz2017Collisionfree_labelled_trees_0,
    obligation_lb_Czyzowicz2017Collisionfree_labelled_trees_0⟩

/-- **Row `labelled`, lower bound `Ω(n²)`** [Czyzowicz2017Collisionfree]: the star with `n`
agents. The statement holds for every algorithm of the model; its non-vacuity needs a solver of
every labelled graph (`Graphs.labelled_solvable`). -/
theorem obligation_lb_Czyzowicz2017Collisionfree_labelled_0 :
    Claims.collision_free_exploration.obligation_lb_Czyzowicz2017Collisionfree_labelled_0
      model_labelled model_labelled_assumptions :=
  star_needs axes_labelled rfl (Or.inr rfl) rfl

/-- The largest degree of the star with `n ≥ 2` nodes is `n - 1`. -/
theorem starG_maxDeg (n : ℕ) (hn : 2 ≤ n) : Finset.univ.sup (starG n).deg = n - 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun v _ => by rw [starG_deg]; split_ifs <;> omega
  · have h0 : (starG n).deg (⟨0, by show 0 < n; omega⟩ : Fin (starG n).n) = n - 1 := by
      rw [starG_deg]; rfl
    rw [← h0]
    exact Finset.le_sup (Finset.mem_univ _)

/-- **Row `map-trees`, lower bound `n Δ`** [Czyzowicz2017Collisionfree, Theorem 3.2], read with
the growth clause (`NeedsOmegaTimeT`): on the star with `n` nodes and `n` agents, `n Δ =
n (n - 1)`, and every solver moves an agent in a round after `n (n - 2) - 1` (`star_time`), so
`n Δ ≤ 2 · time + 2`.  The map does not help: the bound holds for every algorithm. -/
theorem obligation_lb_Czyzowicz2017Collisionfree_map_trees_0 :
    Claims.collision_free_exploration.obligation_lb_Czyzowicz2017Collisionfree_map_trees_0
      model_map_trees model_map_trees_assumptions := by
  classical
  intro alg hsol
  refine ⟨2, by norm_num, fun N => ?_⟩
  let n := N + 3
  let w : model_map_trees.World := ⟨starInst n, starInst_wf _ rfl (Or.inl rfl) n (by omega)⟩
  have hdeg : model_map_trees.degree w = n - 1 := starG_maxDeg n (by omega)
  have hsize : model_map_trees.size w = n := rfl
  refine ⟨w, trivial, trivial, ?_, ?_⟩
  · show N ≤ model_map_trees.size w * model_map_trees.degree w
    rw [hdeg, hsize, show n - 1 = N + 2 by omega]
    show N ≤ (N + 3) * (N + 2)
    nlinarith
  · by_cases hb : model_map_trees.timeBounded alg w
    · right
      have hs : Solves axes_map_trees alg.1 (starInst n) := hsol w trivial trivial
      have hspec := settledBy_time axes_map_trees alg.1 (starInst n) hb
      rw [settledBy_iff axes_map_trees alg.1 (starInst n) (fun _ => rfl)] at hspec
      have h := star_time axes_map_trees alg.1 n (by omega) hs rfl _ hspec
      show model_map_trees.size w * model_map_trees.degree w ≤
        2 * time axes_map_trees alg.1 (starInst n) + 2
      rw [hdeg, hsize, show n - 1 = N + 2 by omega]
      rw [show n - 2 = N + 1 by omega] at h
      show (N + 3) * (N + 2) ≤ _
      have h' : (N + 3) * (N + 1) ≤ time axes_map_trees alg.1 (starInst n) := h
      nlinarith
    · left; exact hb

/-- **Non-vacuity** of the `map-trees` lower bound: the phase algorithm with the colour rotation
(which ignores the map) solves every instance of the model. -/
theorem map_trees_solvable :
    ∃ alg : model_map_trees.Algo, ∀ w, model_map_trees.Solves alg w :=
  tree_solvable axes_map_trees flowAxes_map_trees rfl rfl

/-- With a map, the trees are explored within `O(n²)` rounds by the algorithm that ignores the
map (not a generated statement; the generated upper bound `n Δ` is `MapTrees`). -/
theorem map_trees_quadratic :
    ClaimT model_map_trees Bound.finite Bound.finite Bound.finite
      (Bound.bigO fun w => model_map_trees.size w ^ 2) :=
  tree_claim axes_map_trees flowAxes_map_trees rfl rfl rfl

end MobilityMatters.Survey.CollisionFreeExploration.Labelled
