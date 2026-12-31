module

public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Tree
public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.StageUp

@[expose] public section

/-!
# Rooted trees, `k = n`: the stage invariant of Rooted-Tree-LogN (subtask of hub task 529)

[Augustine2018Tradeoffs] Lemma 1 p. 14 (proof pp. 13-14), for the program `step` of
`Program.lean` (read its module docstring for the rounds of a stage) and any synchronous run `r`
of it (hypothesis `hr`: every robot applies `step` to the labels and records of the robots at its
node and moves through the port it chose; this is the round `absNext` of `Abstract.lean`, which
imports this file and instantiates `r := absRun w root`).  Stage `s ≥ 1` starts in round `t_s = s² + s - 1` and has the rounds
`ρ = 0, …, 2 s + 1`.  `StageInv w root s c` describes the configuration `c` at the start of stage
`s`: the settled robots sit on distinct nodes `home i`, exactly the nodes of depth `< s`; a settled
robot stores the depth of its node, its parent port and the port of the parent towards it, and
`need = cnt s (home i)` (the nodes of depth `s` below it); a settled robot with `need = 0` is at
its node (frozen); one with `need > 0` has the counters `(s, 0)` and is at its node, or at the root
when it has depth `1`; every other robot is waiting at the root with the counters `(s, 0)`.  All
robots store `K = team`.

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] Alg. 5-7, round 0 | `stageInv_one` | PROVED |
| [Augustine2018Tradeoffs] Lemma 1 p. 14, one stage (down phase, convergecast) | `stageInv_succ` | PROVED (via `StageDown.lean`, `StageUp.lean`, subtasks 543, 544) |
| round `0` of a stage, last round of a stage (Alg. 5-7) | `downInv_zero`, `stageInv_of_upInv` | PROVED |
| one round of the down phase, the settling round, one round of the up phase | `downInv_succ` (`StageDown.lean`), `upInv_settle`, `upInv_succ` (`StageUp.lean`) | PROVED (subtasks 543, 544) |

**Proof.**  `stageInv_one`: in round `0` every robot sees the `team - 1` others (`K = team`); the
smallest label (`hlab`) settles at the root with `need = cap team (deg root) = deg root =
cnt 1 root` (`cnt_one_root`, `degree_le_n`), the others wait.  `stageInv_succ`: the run is the
iteration of `stageNext` (`run_succ_eq`); `StageInv s` gives the down invariant of round `0`
(`downInv_zero`: the waiting robots are at least `cnt s root` by counting, `cnt_root`); `s` rounds
of the down phase (`downInv_succ`), the settling round (`upInv_settle`) and `s` rounds of the up
phase (`upInv_succ`) give `UpInv … (2 s + 1)`; its last round moves the live depth-`1` robots up to
the root and sets the counters to `(s + 1, 0)` (`stageInv_of_upInv`), in round
`s² + s - 1 + 2 s + 2 = (s + 1)² + (s + 1) - 1`.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- **The invariant at the start of stage `s`** (round `s² + s - 1`) of the configuration `c`. -/
def StageInv (w : GraphAgentInstance) (root : Fin w.n) (s : ℕ)
    (c : Fin w.team → Fin w.n × Rec) : Prop :=
  ∃ home : Fin w.team → Fin w.n,
    (∀ i j, (c i).2.st = 2 → (c j).2.st = 2 → home i = home j → i = j) ∧
    (∀ v, w.H.dist root v < s → ∃ i, (c i).2.st = 2 ∧ home i = v) ∧
    ∀ i, (c i).2.K = w.team ∧
      (((c i).2.st = 2 ∧ w.H.dist root (home i) < s ∧
          (c i).2.dep = w.H.dist root (home i) ∧
          (0 < w.H.dist root (home i) → ∃ p : Fin w.D, p.val = (c i).2.pp ∧
              p.val < w.G.degree (home i) ∧
              w.H.dist root (w.G.nbr (home i) p) + 1 = w.H.dist root (home i) ∧
              (w.G.rev (home i) p).val = (c i).2.pap) ∧
          (c i).2.need = cnt w root s (home i) ∧
          (cnt w root s (home i) = 0 → (c i).1 = home i) ∧
          (0 < cnt w root s (home i) → (c i).2.s = s ∧ (c i).2.ρ = 0 ∧
              (c i).1 = (if w.H.dist root (home i) = 1 then root else home i))) ∨
        ((c i).2.st = 1 ∧ (c i).2.s = s ∧ (c i).2.ρ = 0 ∧ (c i).1 = root))

/-! ### Helpers -/

/-- The run is the iteration of `stageNext`. -/
theorem run_succ_eq (w : GraphAgentInstance) (r : ℕ → Fin w.team → Fin w.n × Rec)
    (hr : ∀ t i, r (t + 1) i =
      (let out := step (w.G.degree (r t i).1)
          (fun q => if h : q < w.D then (w.G.rev (r t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (r t i).2
          ((Finset.univ.filter (fun j => j ≠ i ∧ (r t j).1 = (r t i).1)).val.map
            (fun j => (w.labels j, (r t j).2)));
        (match out.2 with
          | some q => if h : q < w.D then w.G.nbr (r t i).1 ⟨q, h⟩ else (r t i).1
          | none => (r t i).1,
        out.1))) (t : ℕ) : r (t + 1) = stageNext w (r t) := by
  funext i
  exact hr t i

/-- At the root, the count of depth `1` is the degree. -/
theorem cnt_one_root (w : GraphAgentInstance) (htree : w.H.IsTree) (root : Fin w.n) :
    cnt w root 1 root = w.G.degree root := by
  have h0 : w.H.dist root root = 0 := SimpleGraph.dist_self
  rw [cnt_eq_sum w htree root root 1 (by omega)]
  have : ∀ p ∈ childPorts w root root, cnt w root 1 (w.G.nbr root p) = 1 := by
    intro p hp
    simp only [childPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : w.H.dist root (w.G.nbr root p) = 1 := by omega
    have := cnt_self w htree root (w.G.nbr root p)
    rwa [h1] at this
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
    card_childPorts w htree root root, ite_eq_left rfl]

/-- **Round 0 of a stage**: the stage invariant gives the down invariant with the same homes
(the waiting robots are at least `cnt s root`: the settled ones occupy the nodes of depth `< s`
injectively, the team has `n` robots). -/
theorem downInv_zero (w : GraphAgentInstance) (htree : w.H.IsTree) (hkn : w.team = w.n)
    (root : Fin w.n) (s : ℕ) (c : Fin w.team → Fin w.n × Rec)
    (hI : StageInv w root s c) : ∃ home, DownInv w root s home 0 c := by
  obtain ⟨home, hinj, hcov, hrob⟩ := hI
  refine ⟨home, hinj, hcov, ?_, fun h => absurd h (by omega), ?_⟩
  · intro _
    have hA : (Finset.univ.filter (fun i => (c i).2.st = 2)).card ≤
        (Finset.univ.filter (fun v => w.H.dist root v < s)).card := by
      apply Finset.card_le_card_of_injOn home
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        rcases (hrob i).2 with ⟨_, h2, _⟩ | ⟨h1, _⟩
        · exact h2
        · omega
      · intro i hi j hj he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        exact hinj i j hi hj he
    have hB : (Finset.univ.filter (fun v => w.H.dist root v < s)).card +
        (Finset.univ.filter (fun v => w.H.dist root v = s)).card ≤ w.n := by
      rw [← Finset.card_union_of_disjoint]
      · calc _ ≤ (Finset.univ : Finset (Fin w.n)).card := Finset.card_le_univ _
          _ = w.n := by simp
      · rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
    have hC : (Finset.univ.filter (fun i => (c i).2.st = 1)).card +
        (Finset.univ.filter (fun i => (c i).2.st = 2)).card = w.team := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin w.team))) (fun i => (c i).2.st = 1)
      have he : (Finset.univ.filter (fun i => ¬ (c i).2.st = 1)) =
          Finset.univ.filter (fun i => (c i).2.st = 2) := by
        apply Finset.filter_congr
        intro i _
        rcases (hrob i).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      rw [he] at h
      simpa using h
    rw [cnt_root w htree root s]
    omega
  · intro i
    obtain ⟨hK, hi⟩ := hrob i
    refine ⟨hK, ?_⟩
    rcases hi with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨h1, h2, h3, h4, h5, h6, fun hp => ?_⟩
      obtain ⟨a, b, d⟩ := h7 hp
      refine ⟨a, b, ?_⟩
      by_cases hd : w.H.dist root (home i) = 1
      · rw [ite_eq_left (by omega), d, ite_eq_left hd]
        refine ⟨?_, by rw [hd, SimpleGraph.dist_self]⟩
        exact (SimpleGraph.dist_eq_one_iff_adj.mp hd).symm
      · rw [ite_eq_right (by omega), d, ite_eq_right hd]
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)

/-- A live robot in the last round `ρ = 2 s + 1` of a stage advances its counters and goes up
when it has depth `1`. -/
theorem step_live_last (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ) (R : Rec) (O : Multiset (ℕ × Rec))
    (h1 : R.st = 2) (h2 : 0 < R.need) (h3 : R.ρ = 2 * R.s + 1) (h4 : R.dep ≤ R.s) :
    step deg arr me R O = (advance R, if R.dep = 1 then some R.pp else none) := by
  unfold step
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hd : R.dep = 1
  · rw [ite_eq_left ⟨hd, h3⟩, ite_eq_left hd]
  · rw [ite_eq_right (fun h => hd h.1), ite_eq_right hd]

/-- The last round of a stage advances the counters to `(s + 1, 0)`. -/
theorem advance_last (R : Rec) (s : ℕ) (hs : R.s = s) (hρ : R.ρ = 2 * s + 1)
    (hK : s + 1 ≤ 3 * R.K + 3) : advance R = { R with s := s + 1, ρ := 0 } := by
  unfold advance
  rw [ite_eq_left (by omega)]
  simp only [cap, hs]
  congr 1
  omega

/-- **The last round of a stage**: the up invariant in round `ρ = 2 s + 1` gives the stage
invariant of stage `s + 1` (the live robots of depth `1` go up to the root, all counters become
`(s + 1, 0)`). -/
theorem stageInv_of_upInv (w : GraphAgentInstance) (htree : w.H.IsTree) (hkn : w.team = w.n)
    (root : Fin w.n) (s : ℕ) (hex : ∃ u, s ≤ w.H.dist root u)
    (home : Fin w.team → Fin w.n) (c : Fin w.team → Fin w.n × Rec)
    (hU : UpInv w root s home (2 * s + 1) c) : StageInv w root (s + 1) (stageNext w c) := by
  obtain ⟨hinj, hcov, hrob⟩ := hU
  obtain ⟨u, hu⟩ := hex
  have hsn : s + 1 ≤ w.n := by have := dist_lt_n w htree root u; omega
  -- the next state of each robot
  have hnext : ∀ i, (stageNext w c i).2.st = (c i).2.st := by
    intro i
    obtain ⟨hK, hi⟩ := hrob i
    rcases hi with ⟨h1, h2, h3, h4, ⟨hn, -, -⟩ | ⟨hs', hρ, ⟨hph, -⟩ | ⟨-, hn, hpos, -⟩⟩⟩ |
        ⟨h1, hs', hρ, -⟩
    · rw [stageNext_eq w c i _ _ (step_frozen _ _ _ _ _ h1 hn)]
    · omega
    · rw [stageNext_eq w c i _ _ (step_live_last _ _ _ _ _ h1 (by omega) (by omega) (by omega))]
      exact (advance_fields _).1
    · rw [stageNext_eq w c i _ _ (step_wait _ _ _ _ _ h1 (by omega))]
      exact (advance_fields _).1
  refine ⟨home, fun i j hi hj => hinj i j (by rwa [← hnext]) (by rwa [← hnext]), ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, he⟩ := hcov v (by omega)
    exact ⟨i, by rw [hnext]; exact hi, he⟩
  intro i
  obtain ⟨hK, hi⟩ := hrob i
  rcases hi with ⟨h1, h2, h3, h4, ⟨hn, hc0, hpos⟩ | ⟨hs', hρ, ⟨hph, -⟩ | ⟨-, hn, hpos, hloc⟩⟩⟩ |
      ⟨h1, hs', hρ, hloc⟩
  · rw [stageNext_eq w c i _ _ (step_frozen _ _ _ _ _ h1 hn)]
    refine ⟨hK, Or.inl ⟨h1, by omega, h3, h4, by rw [hn, hc0], fun _ => hpos, fun h => ?_⟩⟩
    omega
  · omega
  · have hadv := advance_last (c i).2 s hs' hρ (by omega)
    rw [stageNext_eq w c i _ _ (step_live_last _ _ _ _ _ h1 (by omega) (by omega) (by omega)),
      hadv]
    rw [ite_eq_right (by omega)] at hloc
    refine ⟨hK, Or.inl ⟨h1, by omega, h3, h4, hn, fun h => by omega, fun _ => ⟨rfl, rfl, ?_⟩⟩⟩
    by_cases hd : w.H.dist root (home i) = 1
    · rw [ite_eq_left (by omega), ite_eq_left hd]
      obtain ⟨p, hp1, hp2, hp3, -⟩ := h4 (by omega)
      have hpD : p.val < w.D := p.isLt
      show moveTo w (c i).1 (some (c i).2.pp) = root
      rw [hloc, ← hp1]
      simp only [moveTo, dite_eq_left hpD, Fin.eta]
      exact (dist_eq_zero_iff w htree root _).mp (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right hd]
      exact hloc
  · rw [stageNext_eq w c i _ _ (step_wait _ _ _ _ _ h1 (by omega)),
      advance_last (c i).2 s hs' hρ (by omega)]
    exact ⟨hK, Or.inr ⟨h1, rfl, rfl, hloc⟩⟩

/-- **Round 0**: the robot with the smallest label settles at the root, the others wait there;
this is the invariant of stage `1` in round `1`. -/
theorem stageInv_one (w : GraphAgentInstance) (htree : w.H.IsTree)
    (hlab : Function.Injective w.labels) (hkn : w.team = w.n) (root : Fin w.n)
    (r : ℕ → Fin w.team → Fin w.n × Rec)
    (hr : ∀ t i, r (t + 1) i =
      (let out := step (w.G.degree (r t i).1)
          (fun q => if h : q < w.D then (w.G.rev (r t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (r t i).2
          ((Finset.univ.filter (fun j => j ≠ i ∧ (r t j).1 = (r t i).1)).val.map
            (fun j => (w.labels j, (r t j).2)));
        (match out.2 with
          | some q => if h : q < w.D then w.G.nbr (r t i).1 ⟨q, h⟩ else (r t i).1
          | none => (r t i).1,
        out.1)))
    (h0 : r 0 = fun _ => (root, Rec.dec 0)) :
    StageInv w root 1 (r 1) := by
  have hstep : r 1 = stageNext w (r 0) := run_succ_eq w r hr 0
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ w.labels
    ⟨⟨0, by have := w.hteam; omega⟩, Finset.mem_univ _⟩
  have hlt : ∀ j, j ≠ i0 → w.labels i0 < w.labels j := fun j hj =>
    lt_of_le_of_ne (hi0 j (Finset.mem_univ _)) (fun h => hj (hlab h).symm)
  have hdeg : cap w.team (w.G.degree root) = w.G.degree root := by
    have := degree_le_n w root
    unfold cap; omega
  have hO : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ (r 0 j).1 = (r 0 i).1)).val.map
      (fun j => (w.labels j, (r 0 j).2)) =
      (Finset.univ.erase i).val.map (fun j => (w.labels j, (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Rec))) := by
    intro i
    have : (Finset.univ.filter (fun j => j ≠ i ∧ (r 0 j).1 = (r 0 i).1)) = Finset.univ.erase i := by
      ext j; simp [h0]
    rw [this]
    congr 1
    funext j
    simp [h0, Rec.dec_zero]
  have hcard' : ∀ i : Fin w.team, Multiset.card ((Finset.univ.erase i).val.map
      (fun j => (w.labels j, (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Rec)))) + 1 = w.team := by
    intro i
    rw [Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    have := w.hteam; omega
  have hR0 : ∀ i, r 0 i = (root, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) := by
    intro i; rw [h0, Rec.dec_zero]
  have hR : ∀ i, r 1 i = (root, if i = i0 then
      (⟨2, w.team, 1, 0, 0, 0, 0, w.G.degree root⟩ : Rec)
      else ⟨1, w.team, 1, 0, 0, 0, 0, 0⟩) := by
    intro i
    rw [hstep]
    by_cases hi : i = i0
    · subst hi
      rw [stageNext_eq w (r 0) i ⟨2, w.team, 1, 0, 0, 0, 0, w.G.degree root⟩ none]
      · simp [hR0, moveTo]
      · rw [hO, hR0]
        have hall : ∀ o ∈ (Finset.univ.erase i).val.map
            (fun j => (w.labels j, (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Rec))), w.labels i < o.1 := by
          intro o ho
          simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_erase, Finset.mem_univ,
            and_true] at ho
          obtain ⟨j, hj, rfl⟩ := ho
          exact hlt j hj
        simp only [step, ite_true, ite_eq_left hall, hcard', hdeg]
    · rw [stageNext_eq w (r 0) i ⟨1, w.team, 1, 0, 0, 0, 0, 0⟩ none]
      · simp [hR0, hi, moveTo]
      · rw [hO, hR0]
        have hall : ¬ ∀ o ∈ (Finset.univ.erase i).val.map
            (fun j => (w.labels j, (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Rec))), w.labels i < o.1 := by
          intro hall
          have h1 := hall (w.labels i0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (by
            simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_erase, Finset.mem_univ,
              and_true]
            exact ⟨i0, fun h => hi h.symm, rfl⟩)
          have h2 := hlt i hi
          simp only at h1
          omega
        simp only [step, ite_true, ite_eq_right hall, hcard']
  have key : ∀ k, (r 1 k).2.st = 2 → k = i0 := by
    intro k hk
    rw [hR] at hk
    by_contra h
    rw [ite_eq_right h] at hk
    exact absurd hk (by simp)
  refine ⟨fun _ => root, ?_, ?_, ?_⟩
  · intro i j hi hj _
    rw [key i hi, key j hj]
  · intro v hv
    refine ⟨i0, by rw [hR, ite_eq_left rfl], ?_⟩
    exact ((dist_eq_zero_iff w htree root v).mp (by omega)).symm
  · intro i
    rw [hR]
    have h00 : w.H.dist root root = 0 := SimpleGraph.dist_self
    by_cases hi : i = i0
    · rw [ite_eq_left hi]
      refine ⟨rfl, Or.inl ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [h00]; omega
      · rw [h00]
      · intro h; rw [h00] at h; omega
      · exact (cnt_one_root w htree root).symm
      · intro _; rfl
      · intro _; exact ⟨rfl, rfl, by split_ifs <;> rfl⟩
    · rw [ite_eq_right hi]
      exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩


/-- **One stage** ([Augustine2018Tradeoffs] Lemma 1 p. 14): if some node has depth at least `s`,
the invariant of stage `s` in round `s² + s - 1` gives the invariant of stage `s + 1` in round
`(s + 1)² + (s + 1) - 1`, `2 s + 2` rounds later. -/
theorem stageInv_succ (w : GraphAgentInstance) (htree : w.H.IsTree)
    (hlab : Function.Injective w.labels) (hkn : w.team = w.n) (root : Fin w.n)
    (r : ℕ → Fin w.team → Fin w.n × Rec)
    (hr : ∀ t i, r (t + 1) i =
      (let out := step (w.G.degree (r t i).1)
          (fun q => if h : q < w.D then (w.G.rev (r t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (r t i).2
          ((Finset.univ.filter (fun j => j ≠ i ∧ (r t j).1 = (r t i).1)).val.map
            (fun j => (w.labels j, (r t j).2)));
        (match out.2 with
          | some q => if h : q < w.D then w.G.nbr (r t i).1 ⟨q, h⟩ else (r t i).1
          | none => (r t i).1,
        out.1))) (s : ℕ)
    (hs : 1 ≤ s) (hex : ∃ u, s ≤ w.H.dist root u)
    (hI : StageInv w root s (r (s ^ 2 + s - 1))) :
    StageInv w root (s + 1) (r ((s + 1) ^ 2 + (s + 1) - 1)) := by
  have hstep := run_succ_eq w r hr
  obtain ⟨home, hD0⟩ := downInv_zero w htree hkn root s _ hI
  have hD : ∀ ρ, ρ ≤ s → DownInv w root s home ρ (r (s ^ 2 + s - 1 + ρ)) := by
    intro ρ
    induction ρ with
    | zero => intro _; exact hD0
    | succ ρ ih =>
      intro h
      rw [← Nat.add_assoc, hstep]
      exact downInv_succ w htree hlab hkn root s hs hex home ρ (by omega) _ (ih (by omega))
  obtain ⟨home', hU0⟩ := upInv_settle w htree hlab hkn root s hs hex home _ (hD s le_rfl)
  rw [← hstep] at hU0
  have hU : ∀ m, m ≤ s → UpInv w root s home' (s + 1 + m) (r (s ^ 2 + s - 1 + (s + 1 + m))) := by
    intro m
    induction m with
    | zero => intro _; simpa [Nat.add_assoc] using hU0
    | succ m ih =>
      intro h
      rw [show s ^ 2 + s - 1 + (s + 1 + (m + 1)) = s ^ 2 + s - 1 + (s + 1 + m) + 1 by omega,
        hstep, show s + 1 + (m + 1) = s + 1 + m + 1 by omega]
      exact upInv_succ w htree hlab hkn root s hs hex home' _ (by omega) (by omega) _
        (ih (by omega))
  have hfin := stageInv_of_upInv w htree hkn root s hex home' _
    (by simpa [show s + 1 + s = 2 * s + 1 by omega] using hU s le_rfl)
  rw [← hstep] at hfin
  have hT : s ^ 2 + s - 1 + (2 * s + 1) + 1 = (s + 1) ^ 2 + (s + 1) - 1 := by
    have : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ (by omega)
    ring_nf; omega
  rwa [hT] at hfin


end MobilityMatters.Survey.Dispersion.TreeRootedLogN
