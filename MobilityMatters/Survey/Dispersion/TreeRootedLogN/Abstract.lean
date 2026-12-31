module

public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Program
public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Stage

@[expose] public section

/-!
# Rooted trees, `k = n`: the abstract run of Rooted-Tree-LogN disperses in `d² + 3d + 1` rounds

Subtask of hub task 514.  The run of `step` (`Program.lean`) on an instance, outside the engine:
`absRun w root t i` is the node and the record of robot `i` in round `t` when all robots start at
`root` and apply `step` synchronously, seeing the labels and records of the co-located robots.

The obligation `absRun_disperses` is [Augustine2018Tradeoffs] Lemma 1 p. 14 and the round count
of Thm 6 for this program: with `t_s = s² + s - 1` the first round of stage `s` and `d` at least
the height, the robots occupy distinct nodes from round `t_{d+1} = d² + 3 d + 1` on and never move.

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] Lemma 1 p. 14, Thm 6 p. 12 (run of the program) | `absRun_disperses` | PROVED |
| round 0 and one stage `s → s + 1` (stage invariant `StageInv`) | `stageInv_one`, `stageInv_succ` (`Stage.lean`, with `StageDown.lean`, `StageUp.lean`) | PROVED (subtasks 539, 543, 544) |
| depths, parent ports, subtree counts `cnt` | `Tree.lean` | PROVED (subtask 538) |
| a frozen configuration is fixed; at stage `h + 1` (`h` the height) all robots are frozen on distinct nodes | `absNext_frozen`, `absRun_add_of_frozen`, `stageInv_final` | PROVED |

**Assembly** (split of 21 Nov 2026): `StageInv s` holds in round `s² + s - 1` for `s = 1, …, h + 1`
(`stageInv_one`, `stageInv_succ` with `r := absRun w root`, whose round is `absRun_succ_eq`, by
`rfl`); at `s = h + 1` every node has depth `< s`, so `cnt s = 0` everywhere, all `team = n` robots
are settled (counting: the homes are injective and cover the `n` nodes) with `need = 0`, hence frozen
at distinct homes; a frozen configuration is fixed by a round, and `h² + 3 h + 1 ≤ d² + 3 d + 1`.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The labels and records of the robots co-located with robot `i` in the configuration `c`. -/
def absObs (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team) :
    Multiset (ℕ × Rec) :=
  (Finset.univ.filter (fun j => j ≠ i ∧ (c j).1 = (c i).1)).val.map
    (fun j => (w.labels j, (c j).2))

/-- One synchronous round of robot `i`: it applies `step` at its node and moves through the
port it chose (it stays when there is none). -/
def absNext (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec) (i : Fin w.team) :
    Fin w.n × Rec :=
  let out := step (w.G.degree (c i).1)
    (fun q => if h : q < w.D then (w.G.rev (c i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (c i).2 (absObs w c i)
  (match out.2 with
    | some q => if h : q < w.D then w.G.nbr (c i).1 ⟨q, h⟩ else (c i).1
    | none => (c i).1,
    out.1)

/-- **The abstract run**: all robots start at `root` with the fresh record and apply `step`
synchronously in every round. -/
def absRun (w : GraphAgentInstance) (root : Fin w.n) : ℕ → Fin w.team → Fin w.n × Rec
  | 0 => fun _ => (root, Rec.dec 0)
  | t + 1 => fun i => absNext w (absRun w root t) i

/-- One round of the abstract run, unfolded (the hypothesis `hr` of `Stage.lean`). -/
theorem absRun_succ_eq (w : GraphAgentInstance) (root : Fin w.n) (t : ℕ) (i : Fin w.team) :
    absRun w root (t + 1) i =
      (let out := step (w.G.degree (absRun w root t i).1)
          (fun q => if h : q < w.D then (w.G.rev (absRun w root t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (absRun w root t i).2
          ((Finset.univ.filter (fun j => j ≠ i ∧
              (absRun w root t j).1 = (absRun w root t i).1)).val.map
            (fun j => (w.labels j, (absRun w root t j).2)));
        (match out.2 with
          | some q => if h : q < w.D then w.G.nbr (absRun w root t i).1 ⟨q, h⟩
              else (absRun w root t i).1
          | none => (absRun w root t i).1,
        out.1)) := rfl

/-- A configuration in which every robot is settled with `need = 0` is fixed by a round. -/
theorem absNext_frozen (w : GraphAgentInstance) (c : Fin w.team → Fin w.n × Rec)
    (hc : ∀ i, (c i).2.st = 2 ∧ (c i).2.need = 0) : (fun i => absNext w c i) = c := by
  funext i
  obtain ⟨h1, h2⟩ := hc i
  simp [absNext, step, h1, h2]

/-- Once every robot is frozen, the abstract run stays put. -/
theorem absRun_add_of_frozen (w : GraphAgentInstance) (root : Fin w.n) (T : ℕ)
    (hc : ∀ i, (absRun w root T i).2.st = 2 ∧ (absRun w root T i).2.need = 0) (m : ℕ) :
    absRun w root (T + m) = absRun w root T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (fun i => absNext w (absRun w root (T + m)) i) = absRun w root T
    rw [ih]; exact absNext_frozen w _ hc

/-- When every node has depth `< s`, the invariant of stage `s` says that all robots are
settled with `need = 0` at distinct nodes. -/
theorem stageInv_final (w : GraphAgentInstance) (hkn : w.team = w.n) (root : Fin w.n) (s : ℕ)
    (c : Fin w.team → Fin w.n × Rec) (hall : ∀ v, w.H.dist root v < s)
    (hI : StageInv w root s c) :
    (∀ i, (c i).2.st = 2 ∧ (c i).2.need = 0) ∧ ∀ i j, i ≠ j → (c i).1 ≠ (c j).1 := by
  obtain ⟨home, hinj, hcov, hrob⟩ := hI
  have hcnt : ∀ v, cnt w root s v = 0 := by
    intro v
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu
    exact absurd hu.1 (Nat.ne_of_lt (hall u))
  have hst : ∀ i, (c i).2.st = 2 := by
    intro i0
    by_contra hne
    choose f hf using fun v => hcov v (hall v)
    have hfi : Function.Injective (fun v => (⟨f v, fun he => hne (he ▸ (hf v).1)⟩ :
        {j // j ≠ i0})) := by
      intro a b hab
      have : f a = f b := congrArg Subtype.val hab
      rw [← (hf a).2, ← (hf b).2, this]
    have := Fintype.card_le_of_injective _ hfi
    simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_unique] at this
    have h1 := w.hteam
    omega
  have hset : ∀ i, (c i).2.need = 0 ∧ (c i).1 = home i := by
    intro i
    rcases (hrob i).2 with ⟨_, _, _, _, hn, hz, _⟩ | ⟨h1, _⟩
    · exact ⟨hn.trans (hcnt _), hz (hcnt _)⟩
    · exact absurd (hst i) (by omega)
  refine ⟨fun i => ⟨hst i, (hset i).1⟩, fun i j hij he => hij ?_⟩
  exact hinj i j (hst i) (hst j) (by rw [← (hset i).2, ← (hset j).2, he])

/-- **[Augustine2018Tradeoffs] Thm 6, abstract run** (Lemma 1 p. 14 and the round count): on a
tree with `k = n` robots with distinct labels, all starting at `root`, and every node within
distance `d` of `root`, the robots occupy distinct nodes from round `d² + 3 d + 1` on and never
move again. -/
theorem absRun_disperses (w : GraphAgentInstance) (htree : w.H.IsTree)
    (hlab : Function.Injective w.labels) (hkn : w.team = w.n) (root : Fin w.n) (d : ℕ)
    (hd : ∀ v, w.H.dist root v ≤ d) :
    (∀ i j, i ≠ j →
      (absRun w root (d ^ 2 + 3 * d + 1) i).1 ≠ (absRun w root (d ^ 2 + 3 * d + 1) j).1) ∧
    ∀ t, d ^ 2 + 3 * d + 1 ≤ t → ∀ i,
      (absRun w root t i).1 = (absRun w root (d ^ 2 + 3 * d + 1) i).1 := by
  have hr := absRun_succ_eq w root
  have hne : (Finset.univ : Finset (Fin w.n)).Nonempty := ⟨root, Finset.mem_univ _⟩
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup _ hne (fun v => w.H.dist root v)
  set h := Finset.univ.sup (fun v => w.H.dist root v) with hh
  have hle : ∀ v, w.H.dist root v ≤ h := fun v =>
    Finset.le_sup (f := fun v => w.H.dist root v) (Finset.mem_univ v)
  have hinv : ∀ s, 1 ≤ s → s ≤ h + 1 → StageInv w root s (absRun w root (s ^ 2 + s - 1)) := by
    intro s hs1 hs2
    induction s with
    | zero => omega
    | succ s ih =>
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact stageInv_one w htree hlab hkn root _ hr rfl
      · exact stageInv_succ w htree hlab hkn root _ hr s hs ⟨u, by omega⟩ (ih hs (by omega))
  have hfin := stageInv_final w hkn root (h + 1) _ (fun v => by have := hle v; omega)
    (hinv (h + 1) (by omega) le_rfl)
  set T0 := (h + 1) ^ 2 + (h + 1) - 1 with hT0
  have hdh : h ≤ d := hu ▸ hd u
  have hstay : ∀ t, T0 ≤ t → absRun w root t = absRun w root T0 := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact absRun_add_of_frozen w root T0 hfin.1 m
  have hT : T0 ≤ d ^ 2 + 3 * d + 1 := by
    rw [hT0]
    have : h ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hdh 2
    have : (h + 1) ^ 2 + (h + 1) - 1 = h ^ 2 + 3 * h + 1 := by ring_nf; omega
    omega
  refine ⟨?_, fun t ht i => ?_⟩
  · rw [hstay _ hT]; exact hfin.2
  · rw [hstay _ (hT.trans ht), hstay _ hT]


end MobilityMatters.Survey.Dispersion.TreeRootedLogN
