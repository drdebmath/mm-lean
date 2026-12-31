module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star stays

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1449
(`path3_bad_endOut_high_cOut`, `HypercubeUPath3EndOutHighCOut.lean`), split by the answer `T` of
the rule at the nice star reached when the centre leaves: robot at `flipR y a`, frame `1`,
occupied `flipR y a`, `flipR y b`, `flipR y f` (the centre `y` empty).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the centre leaves the square, the star view stays | `path3_bad_endOut_high_cOut_tStay` | PROVED |

**Proof.** Three single robots, round-robin order `y, x = flipR y a, z = flipR y b`, frames `1`.
Round 0: the centre sees the view of `hC` and moves to `w = flipR y f`.  From then on the occupied
nodes are `x, z, w`: `x` (frame `1`), `z` (frame `swap a b`) and `w` (frame `swap a f`) all see the
view of `hT` (`t0_flip_frame`: from `flipR y p` through `π`, `flipR y c` sits at
`e_{π⁻¹ p} ⊕ e_{π⁻¹ c}`) and stay, so `x ≠ z` stay occupied for ever.  `hA`, `hE` and `4 ≤ d` are
not needed.  Helpers of `HypercubeUPath3.lean` §1 copied under the prefix `t0`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutT0

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-! ## Helpers (copied from `HypercubeUPath3.lean` §1 under new names) -/

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def t0ActId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The round robin `0, 1, …, k - 1`. -/
def t0Sched (k : ℕ) (hk : 1 ≤ k) : MobilityMatters.Schedule.RoundSchedule (Fin k) :=
  fun t => {t0ActId k hk t}

/-- **The round robin `t0Sched k hk` is a schedule of the variant** `hypercube_rr`: the scheduler
`sequential` with the order `round-robin` admits it.  Unfolded, `Scheduler.allows .sequential
.roundRobin` is `IsSequential ∧ RoundRobin`: in round `t` exactly the robot `t0ActId k hk t` is
active (a singleton), every robot `a` is active again after any round `t` (in round
`t * k + a`, which is at least `t` as `1 ≤ k`, so the schedule is fair), and the order of the
round robin is the identity permutation `1`: in round `t` with `t % k = j` the robot `j` acts.
Used as the field `sched` of every execution built by `t0Exec`. -/
theorem t0Sched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (t0Sched k hk) := by
  show MobilityMatters.Schedule.IsSequential (t0Sched k hk) ∧
    RoundRobin (t0Sched k hk)
  refine ⟨⟨fun t => ⟨t0ActId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({t0ActId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [t0ActId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({t0ActId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [t0ActId, hj]

/-- **An execution from a recursion**, one robot per round in the order `0, 1, …, k - 1`: on
`Q_d` (`1 ≤ d`) with the team `k` (`1 ≤ k`) and the start `st`, positions `pos` and frames `F`
(the adversary's frame of each robot in each round) form an `HExecution` of the rule `u` in the
model `axes_hypercube_rr` as soon as `pos 0 = st` (`h0`) and each round moves only the active
robot `t0ActId k hk t`, to `hdest` of its answer on its view without multiplicity detection
(`hstep`).  The schedule is `t0Sched k hk`, admitted by `t0Sched_ok`; idle robots keep their node
by `Function.update_of_ne`. -/
def t0Exec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Fin d → Bool) (u : HRule)
    (pos : ℕ → Fin k → Fin d → Bool) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (t0ActId k hk t)
      (hdest (pos t (t0ActId k hk t)) (F t (t0ActId k hk t))
        (u.move d (hview .none (pos t) (pos t (t0ActId k hk t)) (F t (t0ActId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := t0Sched k hk
  frame := F
  start := h0
  sched := t0Sched_ok k hk
  step_active t j hj := by
    have hj' : j = t0ActId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ t0ActId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem t0_hview_none {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone.hview_none c p π z

/-- Two configurations with the same occupied nodes give the same view. -/
theorem t0_view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ r, c r = hframe p π z) ↔ (∃ r, c' r = hframe p' π' z)) :
    hview .none c p π = hview .none c' p' π' :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0ViewEq.view_eq c c' p p' π π' h

/-- The word with ones at `s` and `t` (zero if `s = t`). -/
def t0G {d : ℕ} (s t : Fin d) : Fin d → Bool := fun j => xor (decide (j = s)) (decide (j = t))

/-- Seen from the neighbour `flipR y p` of `y` through `π`, the neighbour `flipR y c` sits at
`e_{π⁻¹ p} ⊕ e_{π⁻¹ c}`. -/
theorem t0_flip_frame {d : ℕ} (y : Fin d → Bool) (p c : Fin d) (π : Equiv.Perm (Fin d))
    (z : Fin d → Bool) : flipR y c = hframe (flipR y p) π z ↔ z = t0G (π.symm p) (π.symm c) := by
  constructor
  · intro h
    funext j
    have := congrFun h (π j)
    simp only [flipR, hframe, Equiv.symm_apply_apply] at this
    simp only [t0G, Equiv.eq_symm_apply]
    revert this
    cases y (π j) <;> cases z j <;> cases decide (π j = c) <;> cases decide (π j = p) <;> simp
  · intro h
    subst h
    funext i
    simp only [flipR, hframe, t0G, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
    cases y i <;> cases decide (i = c) <;> cases decide (i = p) <;> simp

/-- Flipping two different coordinates `a ≠ b` of `y` gives two different nodes: the
neighbours `flipR y a` and `flipR y b` of `y` differ (they disagree at the coordinate `a`).
Used at the end of the main proof: the robots `1` and `2` stand on these two nodes in every
round, so they are never together. -/
theorem t0_flip_ne {d : ℕ} (y : Fin d → Bool) {a b : Fin d} (h : a ≠ b) : flipR y a ≠ flipR y b :=
  fun h' => by have := congrFun h' a; simp [flipR, h] at this

/-- The word `t0G s t` with ones at `s` and `t` is symmetric in `s` and `t`.  Used to match the
views computed by `t0_flip_frame` from the three robots of the star in `hT'`. -/
theorem t0G_comm {d : ℕ} (s t : Fin d) : t0G s t = t0G t s := by
  funext j; simp [t0G, Bool.xor_comm]

/-- **The robots of the nice star stay** ([Cicerone2025Gathering] Corollary 1 p.8, the case of
the subtask #1453 of #1449).  On `Q_d` take a three-node path `flipR y a, y, flipR y b`
(`a ≠ b`) and a rule `u` such that, in frame `1`, the centre `y` of the path view moves along a
coordinate `f ∉ {a, b}` (`hC`, so it leaves the square spanned by `a, b`), and a robot at
`flipR y a` seeing the star `flipR y a, flipR y b, flipR y f` (the centre `y` empty) stays
(`hT`).  Then some placement `c` of `k ≥ 1` robots on exactly the three nodes of the path is
not gathered by `u` under round robin: `¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩`.

The witness is `k = 3`, `c = ![y, flipR y a, flipR y b]` and the execution built by `t0Exec`:
in round `0` the centre moves to `flipR y f` (`hC'`), after which every robot sees the view of
`hT` in its frame (`swap a f`, `1`, `swap a b`, by `t0_flip_frame` and `t0_view_eq`) and stays
(`hT'`), so the robots `1` and `2` stay on the distinct nodes `flipR y a ≠ flipR y b`
(`t0_flip_ne`) for ever.  The hypotheses `hd4`, `e`, `hea`, `heb`, `hA` and `hE` (the answers of
the two-node view and of the endpoint, which put this case in the tree of #1449) are part of
the stub's statement and are not used by the proof. -/
theorem path3_bad_endOut_high_cOut_tStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hk : 1 ≤ 3 := by norm_num
  let x := flipR y a
  let z := flipR y b
  let w := flipR y f
  let st : Fin 3 → Fin d → Bool := ![y, x, z]
  let st' : Fin 3 → Fin d → Bool := ![w, x, z]
  have hba : b ≠ a := Ne.symm hab
  have hfa' : a ≠ f := Ne.symm hfa
  -- the star view, from each robot of `st'`
  have hT' : ∀ r : Fin 3, u.move d (hview .none st' (st' r)
      (![Equiv.swap a f, 1, Equiv.swap a b] r)) = none := by
    intro r
    rw [← hT]
    congr 1
    apply t0_view_eq
    intro q
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    fin_cases r <;>
      simp [st', x, z, w, t0_flip_frame, Equiv.swap_apply_of_ne_of_ne, hba, hfa, hfb,
        hfa', Ne.symm hfb, Equiv.swap_inv, Equiv.symm_swap, t0G_comm] <;> tauto
  -- round 0: the centre leaves
  have hC' : u.move d (hview .none st y 1) = some f := by
    rw [← hC]
    congr 1
    apply t0_view_eq
    intro q
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    simp only [st, x, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.tail_cons]
    tauto
  let pos : ℕ → Fin 3 → Fin d → Bool := fun t => if t = 0 then st else st'
  let F : ℕ → Fin 3 → Equiv.Perm (Fin d) := fun t r =>
    if t = 0 then 1 else ![Equiv.swap a f, 1, Equiv.swap a b] r
  have hstep : ∀ t, pos (t + 1) = Function.update (pos t) (t0ActId 3 hk t)
      (hdest (pos t (t0ActId 3 hk t)) (F t (t0ActId 3 hk t))
        (u.move d (hview .none (pos t) (pos t (t0ActId 3 hk t)) (F t (t0ActId 3 hk t))))) := by
    intro t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have h0 : t0ActId 3 hk 0 = 0 := rfl
      simp only [pos, F, ite_true, h0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      have : st 0 = y := rfl
      rw [this, hC']
      funext r j
      fin_cases r
      · show w j = hframe y 1 (unitW f) j
        simp [w, flipR, hframe, unitW, Equiv.symm_apply_eq] <;> exact decide_eq_decide.mpr Iff.rfl
      · rfl
      · rfl
    · have ht0 : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
      simp only [pos, F, ht0, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [hT' (t0ActId 3 hk t)]
      show st' = Function.update st' _ (st' _)
      rw [Function.update_eq_self]
  refine ⟨3, hk, st, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · intro hs
    refine not_gathers_of_forall (fun t hg => ?_) (hs.2 (t0Exec hd hk st u pos F rfl hstep))
    have := hg 1 2
    by_cases ht : t = 0
    · simp only [t0Exec, pos, ht, ite_true] at this
      exact t0_flip_ne y hab this
    · simp only [t0Exec, pos, ht, ite_false] at this
      exact t0_flip_ne y hab this

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutT0
