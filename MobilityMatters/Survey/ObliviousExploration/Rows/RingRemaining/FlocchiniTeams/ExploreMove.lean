module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMoveTower
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMoveNotTC
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMoveUnique
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMoveCap

@[expose] public section

/-!
# Exploration: a robot moves only along an unfinished walker step, and every walker player moves

Subtask of hub task 2398 (FlocchiniTeams/Explore.lean, [Flocchini2013Ring] Thm 3.3, Section 3.4
pp.17-18). The move of a robot is read through `Reading.moveOf_spec` (the move through `PlaysAt` in
global coordinates). A towers-completed configuration has a tower (`ex_has_tower`), at most two
robots per node (`ex_cap`), no uncompleted-towers reading with a remaining move (`ex_not_tc`), and
all its towers-completed readings give the same walker players (`ex_players_unique`); a walker
player's destination differs from its source (`walkerPlayers_ne`).

| Item | Lean | Status |
|---|---|---|
| a walker player's destination is a node `≠` its source | `walkerPlayers_ne` | PROVED |
| in a towers-completed configuration read through (D, done, steps), a robot's move is a walker step and every walker player moves | `ex_moveOf` | PROVED (from `ex_has_tower`, `ex_not_tc`, `ex_players_unique`, `ex_cap`, hub tasks 3039-3042) |

`#print axioms ex_moveOf`, `#print axioms walkerPlayers_ne`: `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A walker player's destination is a node `≠` its source. -/
theorem walkerPlayers_ne (n : ℕ) (hn : 1 < n) (W : List (ℕ × ℕ × Bool)) (s : List ℕ) (x y : ℕ)
    (h : (x, y) ∈ walkerPlayers n W s) : x ≠ y ∧ y < n := by
  simp only [walkerPlayers, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨⟨x0, len, d⟩, s0⟩, -, hq⟩ := h
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  refine ⟨fun he => ?_, stepFrom_lt n _ _ _ (by omega)⟩
  have hc := congrArg (fun z : ℕ => (z : ZMod n)) he
  simp only [cast_stepFrom _ _ _ _ (by omega : 0 < n)] at hc
  have h1 : (1 : ZMod n) = 0 := by
    cases d <;> simp [ringSign] at hc
  exact one_ne_zero h1

theorem ex_moveOf (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (c : Fin k → ZMod n)
    (hex : EXFrom n (cfgOf c) D done steps)
    (hsum : (∑ z ∈ Finset.range n, D z) = k) (i : Fin k) (b : Bool) :
    (moveOf (program k) n c i b = c i ∨
        ((c i).val, (moveOf (program k) n c i b).val) ∈
          walkerPlayers n (walkers n D done) steps) ∧
      ∀ y, ((c i).val, y) ∈ walkerPlayers n (walkers n D done) steps →
        moveOf (program k) n c i b ≠ c i := by
  have : NeZero n := ⟨by omega⟩
  have hg := sum_cfgOf n k (NeZero.pos n) c
  have spec := moveOf_spec n k hk hkn hc c
    (ex_cap n k hk hkn hc _ hg D done steps hex hsum) i b
  have htow := ex_has_tower n k hk hkn hc _ hg D done steps hex hsum
  refine ⟨?_, ?_⟩
  · by_cases hm : moveOf (program k) n c i b = c i
    · exact Or.inl hm
    · right
      have hp := spec.2 hm
      unfold PlaysAt at hp
      simp only [htow, ↓reduceIte] at hp
      rcases hp with ⟨D', done', htc, hmem⟩ | ⟨D', done', steps', hex', hmem⟩
      · rw [ex_not_tc n k hk hkn hc _ hg D done steps hex hsum D' done' htc] at hmem
        simp at hmem
      · exact ex_players_unique n k hk hkn hc _ hg D done steps hex hsum D' done' steps' hex'
          _ _ hmem
  · intro y hy heq
    have hD := walkerPlayers_ne n (by omega) _ _ _ _ hy
    apply (spec.1.mp heq) y hD.2
    unfold PlaysAt
    simp only [htow, ↓reduceIte]
    exact Or.inr ⟨D, done, steps, hex, hy⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
