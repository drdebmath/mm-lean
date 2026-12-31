module

public import MobilityMatters.Assemble.UniformDeployment

@[expose] public section

/-!
# A synchronous clockwise walk on a dynamic ring

A component of the selection phase of Shibata et al. (2022) [Shibata2022Almost]: if an agent
makes fewer than `n` moves in `3n` rounds while all agents try to walk clockwise, all agents
have met it (`coalesce_after_three_n`). The edge sequence is arbitrary and may depend on the
whole execution.

The algorithm and its correctness proof (Theorem 4 of [Shibata2022Almost]) are in
`DynamicSolver.lean`, which uses this lemma twice (after the selection phase and after its
gathering phase). The file also keeps a check (`split_example`) that one intermediate equality
of the paper's proof of Lemma 2 fails for some executions; `DynamicSolver` splits the agents
differently, and its splitting lemma (`DynamicSolver.split_core`) does not need it.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection

open MobilityMatters.Assemble.UniformDeployment

/-- A synchronous walk with the same missing edge for every agent in a round. -/
def walk {n : ℕ} (edges : ℕ → Option (ZMod n)) (start : ZMod n) : ℕ → ZMod n
  | 0 => start
  | t + 1 => moveResult .undirected (edges t) (walk edges start t) .cw

/-- The number of successful moves of this walker in the first `t` rounds. -/
def progress {n : ℕ} (edges : ℕ → Option (ZMod n)) (start : ZMod n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => progress edges start t + if edges t = some (walk edges start t) then 0 else 1

private theorem gap_advance {n : ℕ} [NeZero n] [Fact (1 < n)] (x : ZMod n) :
    (x + 1).val ≤ x.val + 1 := by
  simpa [ZMod.val_one] using ZMod.val_add_le x 1

private theorem gap_retreat {n : ℕ} [NeZero n] [Fact (1 < n)] (x : ZMod n)
    (hx : x ≠ 0) : (x - 1).val + 1 = x.val := by
  have hp : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by rwa [ZMod.val_eq_zero] at h))
  have heq : (x - 1 + 1 : ZMod n) = x := by ring
  have hsum := ZMod.val_add (x - 1) (1 : ZMod n)
  rw [heq, ZMod.val_one] at hsum
  have hlt := ZMod.val_lt (x - 1)
  have hcase : (x - 1).val + 1 < n := by
    by_contra h
    have he : (x - 1).val + 1 = n := by omega
    rw [he, Nat.mod_self] at hsum
    omega
  rw [Nat.mod_eq_of_lt hcase] at hsum
  omega

/-- If the walkers have not met, their clockwise gap plus elapsed time is at most the
initial gap plus twice the number of successful moves by the leading walker. -/
theorem gap_bound {n : ℕ} [NeZero n] [Fact (1 < n)] (edges : ℕ → Option (ZMod n))
    (lead follow : ZMod n) : ∀ t,
    walk edges lead t ≠ walk edges follow t →
      (walk edges lead t - walk edges follow t).val + t ≤
        (lead - follow).val + 2 * progress edges lead t := by
  intro t
  induction t with
  | zero => simp [walk, progress]
  | succ t ih =>
    intro hne
    have hp : walk edges lead t ≠ walk edges follow t := by
      intro h
      apply hne
      simp only [walk, h]
    have hi := ih hp
    have hg : walk edges lead t - walk edges follow t ≠ 0 := sub_ne_zero.mpr hp
    simp only [walk, progress] at hne ⊢
    simp only [moveResult]
    by_cases hl : edges t = some (walk edges lead t)
    · have hf : edges t ≠ some (walk edges follow t) := by
        intro hf
        have := hl.symm.trans hf
        exact hp (Option.some.inj this)
      simp only [hl, Option.some.injEq, hp, ite_true, ite_false]
      have he : walk edges lead t - (walk edges follow t + 1) =
          (walk edges lead t - walk edges follow t) - 1 := by ring
      rw [he]
      have hd := gap_retreat _ hg
      omega
    · simp only [hl, ite_false]
      by_cases hf : edges t = some (walk edges follow t)
      · simp only [hf, ite_true]
        have he : walk edges lead t + 1 - walk edges follow t =
            (walk edges lead t - walk edges follow t) + 1 := by ring
        rw [he]
        have hd := gap_advance (walk edges lead t - walk edges follow t)
        omega
      · simp only [hf, ite_false]
        have he : walk edges lead t + 1 - (walk edges follow t + 1) =
            walk edges lead t - walk edges follow t := by ring
        rw [he]
        omega

/-- The `3n` selection-phase coalescence lemma, for an arbitrary missing-edge sequence. -/
theorem coalesce_after_three_n {n : ℕ} (hn : 2 ≤ n)
    (edges : ℕ → Option (ZMod n)) (lead follow : ZMod n)
    (hprogress : progress edges lead (3 * n) < n) :
    walk edges lead (3 * n) = walk edges follow (3 * n) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  by_contra hne
  have h := gap_bound edges lead follow (3 * n) hne
  have hd := ZMod.val_lt (lead - follow)
  omega


/-- If an agent is activated, has not halted, and chooses clockwise at every preceding
step, its position in the model's run is the corresponding synchronous walk. -/
theorem run_eq_walk (alg : UAlgorithm) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary alg w.n w.k) (i : Fin w.k) (T : ℕ)
    (hact : ∀ t < T, sch t i = true)
    (hlive : ∀ t < T, alg.halted w.n w.k ((run alg .undirected w sch adv t).st i) = false)
    (hmove : ∀ t < T, (alg.step w.n w.k ((run alg .undirected w sch adv t).st i)
      (viewOf w.start (run alg .undirected w sch adv t) i)).2 = .cw) :
    (run alg .undirected w sch adv T).pos i =
      walk (fun t => adv t (run alg .undirected w sch adv t)) (w.start i) T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hprev := ih (fun t ht => hact t (by omega))
      (fun t ht => hlive t (by omega)) (fun t ht => hmove t (by omega))
    simp only [run, Conf.next, hact T (by omega), hlive T (by omega), Bool.not_false,
      Bool.true_and, ite_true, hmove T (by omega), walk, hprev]

/-- Applied to the actual run: if every agent executes the clockwise part of the selection
phase for `3n` rounds, and one has fewer than `n` successful moves, all occupy its node. -/
theorem run_coalesce_after_three_n (alg : UAlgorithm) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary alg w.n w.k) (hn : 2 ≤ w.n)
    (hact : ∀ t < 3 * w.n, ∀ i, sch t i = true)
    (hlive : ∀ t < 3 * w.n, ∀ i,
      alg.halted w.n w.k ((run alg .undirected w sch adv t).st i) = false)
    (hmove : ∀ t < 3 * w.n, ∀ i,
      (alg.step w.n w.k ((run alg .undirected w sch adv t).st i)
        (viewOf w.start (run alg .undirected w sch adv t) i)).2 = .cw)
    (i : Fin w.k)
    (hprogress : progress (fun t => adv t (run alg .undirected w sch adv t))
      (w.start i) (3 * w.n) < w.n) :
    ∀ j, (run alg .undirected w sch adv (3 * w.n)).pos i =
      (run alg .undirected w sch adv (3 * w.n)).pos j := by
  intro j
  rw [run_eq_walk alg w sch adv i _ (fun t ht => hact t ht i)
    (fun t ht => hlive t ht i) (fun t ht => hmove t ht i),
    run_eq_walk alg w sch adv j _ (fun t ht => hact t ht j)
    (fun t ht => hlive t ht j) (fun t ht => hmove t ht j)]
  exact coalesce_after_three_n hn _ _ _ hprogress



/-- The selection-phase dichotomy: if the walkers have not all gathered after `3n`
rounds, every one of them has completed at least `n` clockwise moves. -/
theorem run_separated_implies_full_tour (alg : UAlgorithm) (w : UInstance)
    (sch : USchedule w.k) (adv : UAdversary alg w.n w.k) (hn : 2 ≤ w.n)
    (hact : ∀ t < 3 * w.n, ∀ i, sch t i = true)
    (hlive : ∀ t < 3 * w.n, ∀ i,
      alg.halted w.n w.k ((run alg .undirected w sch adv t).st i) = false)
    (hmove : ∀ t < 3 * w.n, ∀ i,
      (alg.step w.n w.k ((run alg .undirected w sch adv t).st i)
        (viewOf w.start (run alg .undirected w sch adv t) i)).2 = .cw)
    (hseparate : ∃ i j, (run alg .undirected w sch adv (3 * w.n)).pos i ≠
      (run alg .undirected w sch adv (3 * w.n)).pos j) :
    ∀ i, w.n ≤ progress (fun t => adv t (run alg .undirected w sch adv t))
      (w.start i) (3 * w.n) := by
  intro i
  by_contra hnprogress
  have hgather := run_coalesce_after_three_n alg w sch adv hn hact hlive hmove i
    (Nat.lt_of_not_ge hnprogress)
  obtain ⟨j, k, hjk⟩ := hseparate
  exact hjk ((hgather j).symm.trans (hgather k))


/-! ## A check on the splitting argument

The proof of Lemma 2 in the paper asserts an equality for the numbers of moves in the
second 3n-round block. The edge may reappear after both walkers have been blocked at its
endpoints, so the equality does not hold for every execution. The following executable
example checks this local assertion; it does not refute Lemma 2 or Theorem 4.
-/

/-- Both walkers start at 4 on a 12-node ring. The edge 9--10 is missing until the
last of 36 rounds. -/
def splitExampleEdges (t : ℕ) : Option (ZMod 12) :=
  if t < 35 then some 9 else none

/-- The walk used to check the paper's second 3n-round block. -/
def splitExampleWalk (move : Move) : ℕ → ZMod 12
  | 0 => 4
  | t + 1 => moveResult .undirected (splitExampleEdges t) (splitExampleWalk move t) move

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Both walkers remain away from their respective evenly spaced destinations 3 and 6
through the block. At the end they have each traversed fewer than 12 edges, yet they have
passed the reappearing edge and exchanged its endpoints. Their numbers of moves are 6 and 7,
so `p₂ + q₂ + 1 = 12` is false for this block. -/
theorem split_example :
    splitExampleWalk .cw 36 = 10 ∧ splitExampleWalk .ccw 36 = 9 ∧
    (∀ t : Fin 37, splitExampleWalk .cw t.val ≠ 3 ∧ splitExampleWalk .ccw t.val ≠ 6) := by
  decide


/-- Successful moves in the checked block, counted directly from the walk. -/
def splitExampleProgress (move : Move) : ℕ → ℕ
  | 0 => 0
  | t + 1 => splitExampleProgress move t +
      if splitExampleWalk move (t + 1) = splitExampleWalk move t then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The move counts contradict the equality asserted at the end of the block. -/
theorem split_example_moves :
    splitExampleProgress .cw 36 = 6 ∧ splitExampleProgress .ccw 36 = 7 ∧
    splitExampleProgress .cw 36 < 12 ∧ splitExampleProgress .ccw 36 < 12 ∧
    splitExampleProgress .cw 36 + splitExampleProgress .ccw 36 + 1 ≠ 12 := by
  decide

/-! ## Arithmetic of the splitting phase

These lemmas isolate the finite halving argument (`halving_clog` is used by
`DynamicSolver.csz_final`). The dynamic statement that one of the two groups finishes is
`DynamicSolver.split_core`.
-/

/-- Splitting a nonempty interval at its midpoint leaves at most half its ranks, rounded up,
in either half. -/
theorem midpoint_halves (lo hi : ℕ) (h : lo ≤ hi) :
    let mid := (lo + hi + 1) / 2
    mid - lo ≤ (hi - lo + 2) / 2 ∧ hi + 1 - mid ≤ (hi - lo + 2) / 2 := by
  dsimp
  omega

/-- If an interval of at most `2^m` candidate ranks is halved (rounding up) in each
subphase, at most one rank remains after `m` subphases. -/
theorem halving_to_one (size : ℕ → ℕ) (m : ℕ) (hstart : size 0 ≤ 2 ^ m)
    (hstep : ∀ t < m, size (t + 1) ≤ (size t + 1) / 2) : size m ≤ 1 := by
  induction m generalizing size with
  | zero => simpa using hstart
  | succ m ih =>
    have hfirst : size 1 ≤ 2 ^ m := by
      have hs := hstep 0 (by omega)
      simp only [zero_add] at hs
      rw [pow_succ] at hstart
      omega
    have hshift : ∀ t < m, (fun t => size (t + 1)) (t + 1) ≤
        ((fun t => size (t + 1)) t + 1) / 2 := by
      intro t ht
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep (t + 1) (by omega)
    simpa [Nat.add_comm] using ih (fun t => size (t + 1)) hfirst hshift

/-- Consequently, `⌈log₂ k⌉` successful halvings leave at most one candidate. -/
theorem halving_clog (size : ℕ → ℕ) (k : ℕ) (hstart : size 0 ≤ k)
    (hstep : ∀ t < Nat.clog 2 k, size (t + 1) ≤ (size t + 1) / 2) :
    size (Nat.clog 2 k) ≤ 1 :=
  halving_to_one size _ (hstart.trans (Nat.le_pow_clog (by decide) k)) hstep

end MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSelection
