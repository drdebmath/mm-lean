module

public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.StageDown

@[expose] public section

/-!
# Rooted trees, `k = n`: the settling round and the up phase of a stage (subtask of hub task 539)

[Augustine2018Tradeoffs] Alg. 5-7 pp. 11-13 and the proof of Lemma 1 pp. 13-14, for the program
`step` of `Program.lean`.  Continues `StageDown.lean`: from the down invariant in round `ρ = s` of
stage `s` (one traveller at each node of depth `s`), the round `ρ = s` settles the travellers
(`upInv_settle`), and the rounds `ρ = s + 1, …, 2 s` are the convergecast of the new counts
`cnt (s + 1)` (`upInv_succ`).  `Stage.lean` turns `UpInv … (2 s + 1)` into `StageInv` of stage
`s + 1` (`stageInv_of_upInv`).

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] Alg. 5-7, proof of Lemma 1 (the robots settle at depth `s`) | `upInv_settle` | PROVED |
| [Augustine2018Tradeoffs] Alg. 5-7, proof of Lemma 1 (convergecast, one round) | `upInv_succ`, `upInv_convSum` | PROVED |

**How they go.**  `upInv_settle`: by `DownInv … s` each node `v` of depth `s` holds exactly one
traveller (`cnt s v = 1`, `cnt_self`), which takes the branch `st = 3 ∧ ρ = s` of `step`: it
settles with `dep = s` and `need = deg v - 1 = cnt (s + 1) v` (`v ≠ root`; `card_childPorts`,
`cnt_eq_sum`, `cnt_self`), and moves to the parent through `pp` when that is positive (else it is
frozen); its new home is `v` (`home' i = (c i).1` for the travellers, `home i` otherwise).  The
active settled robots (depth `≤ s - 1`, at home) and the waiting robots only advance their
counters (`step_wait`); the frozen ones keep their record (`step_frozen`;
`cnt_succ_eq_zero`).  `upInv_succ`: the live robot of depth `j` with `ρ + j = 2 s` is at home with
exactly the live children `c` with `cnt (s + 1) c > 0` (they are at their parent in round
`ρ + j + 1 = 2 s + 1`); no other robot of depth `j + 1` is there, so the sum of their `need` is
`cnt (s + 1)` of its home (`cnt_eq_sum`); it goes up through `pp` when that is positive and
`j ≥ 1`, and is frozen when it is `0`.  A live robot at its parent goes back through `pap`.
Every other robot stays and advances its counters.  Caps never bind (`K = team = n`, `hex`).
The helpers `step_*`, `advance_mid`, `moveTo_pp`, `moveTo_pap`, `cnt_succ_frontier`, `sum_others`
and `upInv_convSum` (the convergecast sum) are proved here.  Axioms: `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- **The up phase of stage `s`, round `ρ` with `s + 1 ≤ ρ ≤ 2 s + 1`** (configuration `c` in
round `s² + s - 1 + ρ`).  `home` are the homes of the settled robots: injective, covering the
nodes of depth `≤ s`.  A settled robot at the home `h` of depth `j` is frozen (`need = 0`,
`cnt (s + 1) h = 0`, at `h`), or live with the counters `(s, ρ)`: before its convergecast round
(`ρ + j ≤ 2 s`) with `need = cnt s h > 0` at `h`; from it on (`ρ + j ≥ 2 s + 1`) with
`need = cnt (s + 1) h > 0`, at the parent of `h` in the round `ρ + j = 2 s + 1` (when `j ≥ 1`)
and at `h` otherwise.  The other robots wait at the root with the counters `(s, ρ)`. -/
def UpInv (w : GraphAgentInstance) (root : Fin w.n) (s : ℕ) (home : Fin w.team → Fin w.n)
    (ρ : ℕ) (c : Fin w.team → Fin w.n × Rec) : Prop :=
  (∀ i j, (c i).2.st = 2 → (c j).2.st = 2 → home i = home j → i = j) ∧
  (∀ v, w.H.dist root v ≤ s → ∃ i, (c i).2.st = 2 ∧ home i = v) ∧
  ∀ i, (c i).2.K = w.team ∧
    (((c i).2.st = 2 ∧ w.H.dist root (home i) ≤ s ∧
        (c i).2.dep = w.H.dist root (home i) ∧ SetPorts w root (home i) (c i).2 ∧
        (((c i).2.need = 0 ∧ cnt w root (s + 1) (home i) = 0 ∧ (c i).1 = home i) ∨
          ((c i).2.s = s ∧ (c i).2.ρ = ρ ∧
            ((ρ + w.H.dist root (home i) ≤ 2 * s ∧ (c i).2.need = cnt w root s (home i) ∧
                0 < cnt w root s (home i) ∧ (c i).1 = home i) ∨
              (2 * s + 1 ≤ ρ + w.H.dist root (home i) ∧
                (c i).2.need = cnt w root (s + 1) (home i) ∧ 0 < cnt w root (s + 1) (home i) ∧
                (if 1 ≤ w.H.dist root (home i) ∧ ρ + w.H.dist root (home i) = 2 * s + 1 then
                    IsParent w root (c i).1 (home i)
                  else (c i).1 = home i)))))) ∨
      ((c i).2.st = 1 ∧ (c i).2.s = s ∧ (c i).2.ρ = ρ ∧ (c i).1 = root))

/-! ### Helpers (one round of `step`) -/

/-- A traveller in round `ρ = s` settles (branch `st = 3 ∧ ρ = s` of `step`). -/
theorem step_settle (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 3) (h2 : R.ρ = R.s) :
    step deg arr me R O = ({ advance R with st := 2, dep := R.s, need := cap R.K (deg - 1) },
      if 0 < cap R.K (deg - 1) then some R.pp else none) := by
  unfold step
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]

/-- A live settled robot outside its moving and convergecast rounds only advances. -/
theorem step_live_stay (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 2) (h2 : 0 < R.need)
    (a : ¬ (2 ≤ R.dep ∧ R.ρ + 2 = R.dep)) (b : ¬ (1 ≤ R.dep ∧ R.ρ + 1 = R.dep))
    (c : R.ρ + R.dep ≠ 2 * R.s) (d : ¬ (1 ≤ R.dep ∧ R.ρ + R.dep = 2 * R.s + 1))
    (e : ¬ (R.dep = 1 ∧ R.ρ = 2 * R.s + 1)) :
    step deg arr me R O = (advance R, none) := by
  unfold step
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_left h1, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d, ite_eq_right e]

/-- A live settled robot in its convergecast round `ρ + dep = 2 s` sums the `need` of the
co-located settled robots one level below. -/
theorem step_conv (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 2) (h2 : 0 < R.need)
    (a : ¬ (2 ≤ R.dep ∧ R.ρ + 2 = R.dep)) (b : ¬ (1 ≤ R.dep ∧ R.ρ + 1 = R.dep))
    (c : R.ρ + R.dep = 2 * R.s) :
    step deg arr me R O = ({ advance R with need := cap R.K (((O.filter
        (fun o => o.2.st = 2 ∧ o.2.dep = R.dep + 1)).map (fun o => o.2.need)).sum) },
      if 1 ≤ R.dep ∧ 0 < cap R.K (((O.filter
        (fun o => o.2.st = 2 ∧ o.2.dep = R.dep + 1)).map (fun o => o.2.need)).sum)
      then some R.pp else none) := by
  unfold step
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_left h1, ite_eq_right a, ite_eq_right b, ite_eq_left c]

/-- A live settled robot at its parent in round `ρ + dep = 2 s + 1` goes back through `pap`. -/
theorem step_back (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 2) (h2 : 0 < R.need)
    (a : ¬ (2 ≤ R.dep ∧ R.ρ + 2 = R.dep)) (b : ¬ (1 ≤ R.dep ∧ R.ρ + 1 = R.dep))
    (c : R.ρ + R.dep ≠ 2 * R.s) (d : 1 ≤ R.dep ∧ R.ρ + R.dep = 2 * R.s + 1) :
    step deg arr me R O = (advance R, some R.pap) := by
  unfold step
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_left h1, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_left d]

/-- The counters inside a stage (`ρ ≠ 2 s + 1`, cap not reached). -/
theorem advance_mid (R : Rec) (h : R.ρ ≠ 2 * R.s + 1) (hK : R.ρ + 1 ≤ 3 * R.K + 3) :
    advance R = { R with ρ := R.ρ + 1 } := by
  unfold advance
  rw [ite_eq_right h]
  simp only [cap, Nat.min_eq_left hK]

/-- `SetPorts` only reads `pp` and `pap`. -/
theorem setPorts_congr {w : GraphAgentInstance} {root h : Fin w.n} {R R' : Rec}
    (hpp : R'.pp = R.pp) (hpap : R'.pap = R.pap) (hS : SetPorts w root h R) :
    SetPorts w root h R' := by
  intro hpos
  obtain ⟨p, a, b, c, d⟩ := hS hpos
  exact ⟨p, a.trans hpp.symm, b, c, d.trans hpap.symm⟩

/-- Leaving by the stored parent port reaches the parent. -/
theorem moveTo_pp (w : GraphAgentInstance) (root h : Fin w.n) (R : Rec)
    (hS : SetPorts w root h R) (hpos : 0 < w.H.dist root h) :
    IsParent w root (moveTo w h (some R.pp)) h := by
  obtain ⟨p, hp1, hp2, hp3, -⟩ := hS hpos
  rw [← hp1]
  simp only [moveTo, dite_eq_left p.isLt, Fin.eta]
  exact ⟨adj_nbr w h p hp2, hp3⟩

/-- Leaving the parent by the stored `pap` reaches the node. -/
theorem moveTo_pap (w : GraphAgentInstance) (htree : w.H.IsTree) (root h x : Fin w.n) (R : Rec)
    (hS : SetPorts w root h R) (hpos : 0 < w.H.dist root h) (hx : IsParent w root x h) :
    moveTo w x (some R.pap) = h := by
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hS hpos
  have hxe : x = w.G.nbr h p :=
    tree_parent_unique htree hx.1.symm (adj_nbr w h p hp2).symm hx.2 hp3
  rw [← hp4, hxe]
  simp only [moveTo, dite_eq_left (w.G.rev h p).isLt, Fin.eta]
  exact w.G.rev_spec h p hp2

/-- A count is at most the number of nodes. -/
theorem cnt_le_n (w : GraphAgentInstance) (root : Fin w.n) (s : ℕ) (v : Fin w.n) :
    cnt w root s v ≤ w.n := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- At a node `v ≠ root`, the count one level below is `deg v - 1` (`card_childPorts`,
`cnt_eq_sum`, `cnt_self`). -/
theorem cnt_succ_frontier (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (hv : v ≠ root) : cnt w root (w.H.dist root v + 1) v = w.G.degree v - 1 := by
  rw [cnt_eq_sum w htree root v _ (by omega)]
  have : ∀ p ∈ childPorts w root v,
      cnt w root (w.H.dist root v + 1) (w.G.nbr v p) = 1 := by
    intro p hp
    simp only [childPorts, Finset.mem_filter] at hp
    rw [← hp.2.2]
    exact cnt_self w htree root _
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
    card_childPorts w htree, ite_eq_right hv]

/-- The sum of `step` over the co-located records, as a sum over robots. -/
theorem sum_others (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team)
    (d : ℕ) :
    ((((Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
        (fun j => (w.labels j, (c j).2))).filter
        (fun o => o.2.st = 2 ∧ o.2.dep = d)).map (fun o => o.2.need)).sum =
      ∑ j ∈ Finset.univ.filter (fun j => (j ≠ i ∧ (c j).1 = (c i).1) ∧
        ((c j).2.st = 2 ∧ (c j).2.dep = d)), (c j).2.need := by
  rw [Multiset.filter_map, Multiset.map_map, Finset.sum_eq_multiset_sum, ← Finset.filter_val,
    Finset.filter_filter]
  rfl


/-- A settled robot stays settled. -/
theorem step_st_two (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h : R.st = 2) : (step deg arr me R O).1.st = 2 := by
  unfold step
  rw [ite_eq_right (by omega)]
  by_cases hn : R.need = 0
  · rw [ite_eq_left ⟨h, hn⟩]; exact h
  · rw [ite_eq_right (fun h' => hn h'.2)]
    dsimp only
    rw [ite_eq_left h]
    split_ifs <;> simp only [advance_fields, h]

/-- A settled robot stays settled (one round of the configuration). -/
theorem stageNext_st (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team)
    (h : (c i).2.st = 2) : (stageNext w c i).2.st = 2 := by
  unfold stageNext
  exact step_st_two _ _ _ _ _ h

/-- **Round `ρ = s` of the stage** (the travellers settle): each node of depth `s` holds exactly
one travelling robot, which settles there with `need = deg - 1 = cnt (s + 1)` and goes up when
it is positive; the other robots only advance their counters. -/
theorem upInv_settle (w : GraphAgentInstance) (htree : w.H.IsTree)
    (hlab : Function.Injective w.labels) (hkn : w.team = w.n) (root : Fin w.n) (s : ℕ)
    (hs : 1 ≤ s) (hex : ∃ u, s ≤ w.H.dist root u) (home : Fin w.team → Fin w.n)
    (c : Fin w.team → Fin w.n × Rec) (hD : DownInv w root s home s c) :
    ∃ home', UpInv w root s home' (s + 1) (stageNext w c) := by
  have _ := hlab
  obtain ⟨hinj, hcov, -, hcnt, hrob⟩ := hD
  obtain ⟨u, hu⟩ := hex
  have hsn : s < w.n := lt_of_le_of_lt hu (dist_lt_n w htree root u)
  have htrav : ∀ i, (c i).2.st = 3 → (c i).2.s = s ∧ (c i).2.ρ = s ∧
      w.H.dist root (c i).1 = s ∧ SetPorts w root (c i).1 (c i).2 := by
    intro i h3
    rcases (hrob i).2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, a, b, d, e⟩
    · omega
    · omega
    · exact ⟨a, b, d, e⟩
  have hone : ∀ v, w.H.dist root v = s →
      (Finset.univ.filter (fun i => (c i).2.st = 3 ∧ (c i).1 = v)).card = 1 := by
    intro v hv
    rw [hcnt hs v hv, ← hv]
    exact cnt_self w htree root v
  have htuniq : ∀ i j, (c i).2.st = 3 → (c j).2.st = 3 → (c i).1 = (c j).1 → i = j := by
    intro i j hi hj he
    have h := hone (c i).1 (htrav i hi).2.2.1
    exact Finset.card_le_one.mp h.le i (by simp [hi]) j (by simp [hj, he])
  obtain ⟨home', hh'⟩ : ∃ f : Fin w.team → Fin w.n,
      ∀ i, f i = if (c i).2.st = 3 then (c i).1 else home i := ⟨_, fun _ => rfl⟩
  have hnext : ∀ i, (stageNext w c i).2.st = if (c i).2.st = 3 then 2 else (c i).2.st := by
    intro i
    rcases (hrob i).2 with ⟨h1, -⟩ | ⟨h1, -, h3, -⟩ | ⟨-, h1, h2, h3, -, -⟩
    · rw [ite_eq_right (by omega), h1]
      exact stageNext_st w c i h1
    · rw [ite_eq_right (by omega), stageNext_eq w c i _ _ (step_wait _ _ _ _ _ h1 (by omega))]
      exact (advance_fields _).1
    · rw [ite_eq_left h1, stageNext_eq w c i _ _ (step_settle _ _ _ _ _ h1 (by omega))]
  have hdepth : ∀ i, (c i).2.st = 2 → w.H.dist root (home i) < s := by
    intro i h1
    rcases (hrob i).2 with ⟨-, h2, -⟩ | ⟨h1', -⟩ | ⟨-, h1', -⟩
    · exact h2
    · omega
    · omega
  refine ⟨home', ⟨?_, ?_, ?_⟩⟩
  · intro i j hi hj he
    rw [hnext] at hi hj
    rw [hh' i, hh' j] at he
    by_cases ti : (c i).2.st = 3 <;> by_cases tj : (c j).2.st = 3
    · rw [ite_eq_left ti, ite_eq_left tj] at he
      exact htuniq i j ti tj he
    · rw [ite_eq_left ti, ite_eq_right tj] at he
      rw [ite_eq_right tj] at hj
      have := hdepth j hj
      rw [← he, (htrav i ti).2.2.1] at this
      omega
    · rw [ite_eq_right ti, ite_eq_left tj] at he
      rw [ite_eq_right ti] at hi
      have := hdepth i hi
      rw [he, (htrav j tj).2.2.1] at this
      omega
    · rw [ite_eq_right ti, ite_eq_right tj] at he
      rw [ite_eq_right ti] at hi
      rw [ite_eq_right tj] at hj
      exact hinj i j hi hj he
  · intro v hv
    rcases Nat.lt_or_ge (w.H.dist root v) s with hlt | hge
    · obtain ⟨i, hi, he⟩ := hcov v hlt
      refine ⟨i, ?_, ?_⟩
      · rw [hnext, ite_eq_right (by omega), hi]
      · rw [hh' i, ite_eq_right (by omega), he]
    · have h1 := hone v (by omega)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        (fun i => (c i).2.st = 3 ∧ (c i).1 = v)).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i, ?_, ?_⟩
      · rw [hnext, ite_eq_left hi.1]
      · rw [hh' i, ite_eq_left hi.1, hi.2]
  intro i
  obtain ⟨hK, hi⟩ := hrob i
  rcases hi with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4⟩ | ⟨-, h1, h2, h3, h4, h5⟩
  · rw [hh' i, ite_eq_right (by omega)]
    by_cases hc0 : cnt w root s (home i) = 0
    · rw [stageNext_eq w c i _ _ (step_frozen _ _ _ _ _ h1 (by omega))]
      dsimp only
      exact ⟨hK, Or.inl ⟨h1, by omega, h3, h4,
        Or.inl ⟨by omega, cnt_succ_eq_zero w htree root _ s h2 hc0, h6 hc0⟩⟩⟩
    · obtain ⟨hs', hρ, hloc⟩ := h7 (by omega)
      rw [ite_eq_right (by omega)] at hloc
      rw [stageNext_eq w c i _ _ (step_live_stay _ _ _ _ _ h1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)), advance_mid (c i).2 (by omega) (by omega)]
      dsimp only
      refine ⟨hK, Or.inl ⟨h1, by omega, h3, setPorts_congr rfl rfl h4,
        Or.inr ⟨hs', by omega, Or.inl ⟨by omega, h5, by omega, hloc⟩⟩⟩⟩
  · rw [stageNext_eq w c i _ _ (step_wait _ _ _ _ _ h1 (by omega)),
      advance_mid (c i).2 (by omega) (by omega)]
    dsimp only
    exact ⟨hK, Or.inr ⟨h1, h2, by omega, h4⟩⟩
  · rw [hh' i, ite_eq_left h1]
    have hne : (c i).1 ≠ root := fun h => by
      rw [h, SimpleGraph.dist_self] at h4; omega
    have hdeg := degree_le_n w (c i).1
    have hcap : cap (c i).2.K (w.G.degree (c i).1 - 1) = cnt w root (s + 1) (c i).1 := by
      rw [← h4, cnt_succ_frontier w htree root _ hne]
      simp only [cap]
      exact Nat.min_eq_left (by omega)
    rw [stageNext_eq w c i _ _ (step_settle _ _ _ _ _ h1 (by omega)),
      advance_mid (c i).2 (by omega) (by omega), hcap]
    dsimp only
    by_cases hpos : 0 < cnt w root (s + 1) (c i).1
    · rw [ite_eq_left hpos]
      refine ⟨hK, Or.inl ⟨rfl, by omega, by omega, setPorts_congr rfl rfl h5,
        Or.inr ⟨h2, by omega, Or.inr ⟨by omega, rfl, hpos, ?_⟩⟩⟩⟩
      rw [ite_eq_left ⟨by omega, by omega⟩]
      exact moveTo_pp w root _ _ h5 (by omega)
    · rw [ite_eq_right hpos]
      exact ⟨hK, Or.inl ⟨rfl, by omega, by omega, setPorts_congr rfl rfl h5,
        Or.inl ⟨by omega, by omega, rfl⟩⟩⟩

/-- The convergecast sum: the `need` of the settled robots of depth `j + 1` at the home of
depth `j` of a live robot in its convergecast round is `cnt (s + 1)` of that home. -/
theorem upInv_convSum (w : GraphAgentInstance) (htree : w.H.IsTree) (root : Fin w.n) (s : ℕ)
    (home : Fin w.team → Fin w.n) (ρ : ℕ) (hρ1 : s + 1 ≤ ρ) (c : Fin w.team → Fin w.n × Rec)
    (hU : UpInv w root s home ρ c) (i : Fin w.team) (hi : (c i).2.st = 2)
    (hloc : (c i).1 = home i) (hconv : ρ + w.H.dist root (home i) = 2 * s) :
    ∑ j ∈ Finset.univ.filter (fun j => (j ≠ i ∧ (c j).1 = (c i).1) ∧
        ((c j).2.st = 2 ∧ (c j).2.dep = (c i).2.dep + 1)), (c j).2.need =
      cnt w root (s + 1) (home i) := by
  obtain ⟨hinj, hcov, hrob⟩ := hU
  have hdepf : ∀ j, (c j).2.st = 2 → (c j).2.dep = w.H.dist root (home j) := by
    intro j hj
    rcases (hrob j).2 with ⟨-, -, h3, -⟩ | ⟨h1, -⟩
    · exact h3
    · omega
  rw [hdepf i hi, hloc]
  have hF : ∀ j, (c j).2.st = 2 → w.H.dist root (home j) = w.H.dist root (home i) + 1 →
      (c j).2.need = cnt w root (s + 1) (home j) ∧
      ((c j).1 = home i ↔
        (0 < cnt w root (s + 1) (home j) ∧ IsParent w root (home i) (home j))) := by
    intro j hj hdj
    rcases (hrob j).2 with ⟨-, -, -, -, ⟨hn, hc0, hl⟩ | ⟨-, -, ⟨hA, -⟩ | ⟨-, hn, hpos, hl⟩⟩⟩ |
        ⟨h1, -⟩
    · refine ⟨by rw [hn, hc0], ?_, ?_⟩
      · intro he
        rw [hl] at he
        rw [he] at hdj
        omega
      · rintro ⟨hp, -⟩
        omega
    · omega
    · rw [ite_eq_left ⟨by omega, by omega⟩] at hl
      refine ⟨hn, fun he => ⟨hpos, he ▸ hl⟩, fun hp => ?_⟩
      exact tree_parent_unique htree hl.1.symm hp.2.1.symm hl.2 hp.2.2
    · omega
  have hsubs : ∀ j ∈ Finset.univ.filter (fun j => (j ≠ i ∧ (c j).1 = home i) ∧
      ((c j).2.st = 2 ∧ (c j).2.dep = w.H.dist root (home i) + 1)),
      (c j).2.st = 2 ∧ w.H.dist root (home j) = w.H.dist root (home i) + 1 ∧
        (c j).1 = home i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨hj.2.1, (hdepf j hj.2.1).symm.trans hj.2.2, hj.1.2⟩
  have hdi : w.H.dist root (home i) < s + 1 := by omega
  rw [cnt_eq_sum w htree root (home i) (s + 1) hdi]
  calc _ = ∑ j ∈ Finset.univ.filter (fun j => (j ≠ i ∧ (c j).1 = home i) ∧
        ((c j).2.st = 2 ∧ (c j).2.dep = w.H.dist root (home i) + 1)),
        cnt w root (s + 1) (home j) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          obtain ⟨a, b, -⟩ := hsubs j hj
          exact (hF j a b).1
    _ = ∑ v ∈ (Finset.univ.filter (fun j => (j ≠ i ∧ (c j).1 = home i) ∧
        ((c j).2.st = 2 ∧ (c j).2.dep = w.H.dist root (home i) + 1))).image home,
        cnt w root (s + 1) v := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          exact hinj a b (hsubs a ha).1 (hsubs b hb).1 hab
    _ = ∑ v ∈ (childPorts w root (home i)).image (w.G.nbr (home i)), cnt w root (s + 1) v := by
          apply Finset.sum_subset
          · intro v hv
            rw [Finset.mem_image] at hv ⊢
            obtain ⟨j, hj, rfl⟩ := hv
            obtain ⟨a, b, d⟩ := hsubs j hj
            obtain ⟨-, hpar⟩ := (hF j a b).2.mp d
            obtain ⟨p, hp, hpe⟩ := (w.compat (home i) (home j)).mp hpar.1.symm
            refine ⟨p, ?_, hpe⟩
            simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp, by rw [hpe]; omega⟩
          · intro v hv hvn
            rw [Finset.mem_image] at hv
            obtain ⟨p, hp, rfl⟩ := hv
            simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            by_contra hne
            have hpos : 0 < cnt w root (s + 1) (w.G.nbr (home i) p) := Nat.pos_of_ne_zero hne
            obtain ⟨j, hj, hje⟩ := hcov (w.G.nbr (home i) p) (by omega)
            have hdj : w.H.dist root (home j) = w.H.dist root (home i) + 1 := by rw [hje]; exact hp.2
            have hpar : IsParent w root (home i) (home j) := by
              rw [hje]; exact ⟨(adj_nbr w _ p hp.1).symm, hp.2.symm⟩
            have hat := (hF j hj hdj).2.mpr ⟨by rw [hje]; exact hpos, hpar⟩
            apply hvn
            rw [Finset.mem_image]
            refine ⟨j, ?_, hje⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨?_, hat⟩, hj, by rw [hdepf j hj]; exact hdj⟩
            rintro rfl
            omega
    _ = _ := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          simp only [childPorts, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at ha hb
          by_contra hne
          exact w.G.nbr_inj _ a b ha.1 hb.1 hne hab

/-- **One round of the up phase** (`s + 1 ≤ ρ ≤ 2 s`, convergecast): the live robot of depth `j`
computes `need = cnt (s + 1)` in round `2 s - j` from the children that came up (`cnt_eq_sum`),
goes up when it is positive (`j ≥ 1`) and comes back in the next round. -/
theorem upInv_succ (w : GraphAgentInstance) (htree : w.H.IsTree)
    (hlab : Function.Injective w.labels) (hkn : w.team = w.n) (root : Fin w.n) (s : ℕ)
    (hs : 1 ≤ s) (hex : ∃ u, s ≤ w.H.dist root u) (home : Fin w.team → Fin w.n) (ρ : ℕ)
    (hρ1 : s + 1 ≤ ρ) (hρ2 : ρ ≤ 2 * s) (c : Fin w.team → Fin w.n × Rec)
    (hU : UpInv w root s home ρ c) :
    UpInv w root s home (ρ + 1) (stageNext w c) := by
  have _ := hlab
  have _ := hs
  have hsum := upInv_convSum w htree root s home ρ hρ1 c hU
  obtain ⟨hinj, hcov, hrob⟩ := hU
  obtain ⟨u, hu⟩ := hex
  have hsn : s < w.n := lt_of_le_of_lt hu (dist_lt_n w htree root u)
  have hnext : ∀ i, (stageNext w c i).2.st = (c i).2.st := by
    intro i
    rcases (hrob i).2 with ⟨h1, -⟩ | ⟨h1, -, h3, -⟩
    · rw [h1]
      exact stageNext_st w c i h1
    · rw [stageNext_eq w c i _ _ (step_wait _ _ _ _ _ h1 (by omega))]
      exact (advance_fields _).1
  refine ⟨fun i j hi hj he => hinj i j (by rwa [← hnext]) (by rwa [← hnext]) he, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, he⟩ := hcov v hv
    exact ⟨i, by rw [hnext]; exact hi, he⟩
  intro i
  obtain ⟨hK, hi⟩ := hrob i
  rcases hi with ⟨h1, h2, h3, h4, ⟨hn, hc0, hl⟩ | ⟨hs', hρ, ⟨hA, hn, hpos, hl⟩ |
      ⟨hB, hn, hpos, hl⟩⟩⟩ | ⟨h1, hs', hρ, hl⟩
  · rw [stageNext_eq w c i _ _ (step_frozen _ _ _ _ _ h1 hn)]
    exact ⟨hK, Or.inl ⟨h1, h2, h3, h4, Or.inl ⟨hn, hc0, hl⟩⟩⟩
  · by_cases hconv : ρ + w.H.dist root (home i) = 2 * s
    · have hsm := hsum i h1 hl hconv
      rw [← sum_others] at hsm
      have hcl := cnt_le_n w root (s + 1) (home i)
      have hcap : cap (c i).2.K (cnt w root (s + 1) (home i)) = cnt w root (s + 1) (home i) :=
        Nat.min_eq_left (by omega)
      rw [stageNext_eq w c i _ _ (step_conv _ _ _ _ _ h1 (by omega) (by omega) (by omega)
        (by omega)), hsm, hcap, advance_mid (c i).2 (by omega) (by omega)]
      dsimp only
      by_cases hp : 0 < cnt w root (s + 1) (home i)
      · by_cases hj : 1 ≤ w.H.dist root (home i)
        · rw [ite_eq_left ⟨by omega, hp⟩]
          refine ⟨hK, Or.inl ⟨h1, h2, h3, setPorts_congr rfl rfl h4,
            Or.inr ⟨hs', by omega, Or.inr ⟨by omega, rfl, hp, ?_⟩⟩⟩⟩
          rw [ite_eq_left ⟨hj, by omega⟩, hl]
          exact moveTo_pp w root _ _ h4 (by omega)
        · rw [ite_eq_right (fun h => hj (by omega))]
          refine ⟨hK, Or.inl ⟨h1, h2, h3, setPorts_congr rfl rfl h4,
            Or.inr ⟨hs', by omega, Or.inr ⟨by omega, rfl, hp, ?_⟩⟩⟩⟩
          rw [ite_eq_right (fun h => hj h.1)]
          exact hl
      · rw [ite_eq_right (fun h => hp h.2)]
        exact ⟨hK, Or.inl ⟨h1, h2, h3, setPorts_congr rfl rfl h4,
          Or.inl ⟨by omega, by omega, hl⟩⟩⟩
    · rw [stageNext_eq w c i _ _ (step_live_stay _ _ _ _ _ h1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)), advance_mid (c i).2 (by omega) (by omega)]
      dsimp only
      exact ⟨hK, Or.inl ⟨h1, h2, h3, setPorts_congr rfl rfl h4,
        Or.inr ⟨hs', by omega, Or.inl ⟨by omega, hn, hpos, hl⟩⟩⟩⟩
  · by_cases hback : 1 ≤ w.H.dist root (home i) ∧ ρ + w.H.dist root (home i) = 2 * s + 1
    · rw [ite_eq_left hback] at hl
      rw [stageNext_eq w c i _ _ (step_back _ _ _ _ _ h1 (by omega) (by omega) (by omega)
        (by omega) (by omega)), advance_mid (c i).2 (by omega) (by omega)]
      dsimp only
      refine ⟨hK, Or.inl ⟨h1, h2, h3, setPorts_congr rfl rfl h4,
        Or.inr ⟨hs', by omega, Or.inr ⟨by omega, hn, hpos, ?_⟩⟩⟩⟩
      rw [ite_eq_right (by omega)]
      exact moveTo_pap w htree root _ _ _ h4 (by omega) hl
    · rw [ite_eq_right hback] at hl
      rw [stageNext_eq w c i _ _ (step_live_stay _ _ _ _ _ h1 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)), advance_mid (c i).2 (by omega) (by omega)]
      dsimp only
      refine ⟨hK, Or.inl ⟨h1, h2, h3, setPorts_congr rfl rfl h4,
        Or.inr ⟨hs', by omega, Or.inr ⟨by omega, hn, hpos, ?_⟩⟩⟩⟩
      rw [ite_eq_right (by omega)]
      exact hl
  · rw [stageNext_eq w c i _ _ (step_wait _ _ _ _ _ h1 (by omega)),
      advance_mid (c i).2 (by omega) (by omega)]
    dsimp only
    exact ⟨hK, Or.inr ⟨h1, hs', by omega, hl⟩⟩

end MobilityMatters.Survey.Dispersion.TreeRootedLogN
