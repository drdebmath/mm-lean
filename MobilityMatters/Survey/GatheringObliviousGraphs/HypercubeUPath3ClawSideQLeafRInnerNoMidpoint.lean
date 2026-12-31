module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercube round robin: distance-two pair does not move to a midpoint

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_clawSide_qLeaf_rInner_noMidpoint` | PROVED |

**Proof.**  Start with three robots, one per node of the path `y + a, y, y + b`.  The
invariant `nmInv` of a configuration is: at least two nodes are occupied, and the occupied
nodes are never exactly two adjacent nodes.  It implies that the robots are not gathered.  The
adversary chooses, in each round, a frame (`nmPick`) that keeps the invariant.  A step can
break the invariant only in two ways.  (1) Three occupied nodes form a path and an endpoint
moves onto the centre: the frame that aligns the view with the canonical one (`nm_view_E`)
makes the rule stay (`hE`).  (2) Exactly two occupied nodes at distance two and one of them
moves to a common neighbour: the aligned frame (`nm_view_D`) makes the move a midpoint
direction, forbidden by `hD`.  Only `hE` and `hD` are used.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQLeafRInnerNoMidpoint

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Flip a single cube coordinate. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-! ## 1. Words, views, executions (helpers copied from `HypercubeUPath3StarOut.lean`) -/

/-- The words of `Q_d`. -/
abbrev NW (d : ℕ) := Fin d → Bool

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem nm_viewN {d k : ℕ} (c : Fin k → NW d) (p : NW d) (π : Equiv.Perm (Fin d)) (z : NW d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def nmAct (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def nmSched (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := fun t => {nmAct k hk t}

open MobilityMatters.Schedule in
/-- The round robin `nmSched k hk` is admitted by the variant `hypercube_rr`: it activates
exactly one robot per round (sequential scheduler), every robot `a` again after any round `t`
(at round `t * k + a`), and in the fixed cyclic order of the identity permutation
(`RoundRobin` with period `1`). -/
theorem nmSched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (nmSched k hk) := by
  show IsSequential (nmSched k hk) ∧ RoundRobin (nmSched k hk)
  refine ⟨⟨fun t => ⟨nmAct k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({nmAct k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [nmAct, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({nmAct k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [nmAct, hj]

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def nmExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → NW d) (u : HRule)
    (pos : ℕ → Fin k → NW d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (nmAct k hk t)
      (hdest (pos t (nmAct k hk t)) (F t (nmAct k hk t))
        (u.move d (hview .none (pos t) (pos t (nmAct k hk t)) (F t (nmAct k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := nmSched k hk
  frame := F
  start := h0
  sched := nmSched_ok k hk
  step_active t j hj := by
    have hj' : j = nmAct k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ nmAct k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- **A never-gathered execution refutes the rule.**  If `e` is an execution of the rule `u` on
the instance `⟨d, hd, k, hk, st⟩` of `hypercube_rr` (round-robin scheduler, adversary's frames)
whose positions are not gathered in any round `t`, then `u` does not solve that instance
(`hSolves` asks every execution to satisfy `Gathers`).  This is the last step of the main
theorem, applied to the execution `nmExec … nmPos …` and `nm_inv_not_gathered`. -/
theorem nm_not_solves {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → NW d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-! ## 2. Flips and frames -/

/-- Flipping the coordinate `j` twice gives the node back: `flipR` along `j` is an involution. -/
theorem nm_flipR_flipR {d : ℕ} (p : NW d) (j : Fin d) : flipR (flipR p j) j = p := by
  have key : ∀ x y : Bool, xor (xor x y) y = x := by decide
  funext l
  exact key (p l) (decide (l = j))

/-- Flipping one coordinate changes the node: `p + e_j ≠ p` (no loops in `Q_d`). -/
theorem nm_flipR_ne {d : ℕ} (p : NW d) (j : Fin d) : flipR p j ≠ p := by
  have key : ∀ x : Bool, xor x true ≠ x := by decide
  intro h
  have h1 : xor (p j) (decide (j = j)) = p j := congrFun h j
  have e : decide (j = j) = true := decide_eq_true rfl
  rw [e] at h1
  exact key _ h1

/-- The neighbours of `p` are distinct: `p + e_i = p + e_j` forces `i = j`. -/
theorem nm_flipR_inj {d : ℕ} (p : NW d) {i j : Fin d} (h : flipR p i = flipR p j) : i = j := by
  by_contra hne
  have key : ∀ x : Bool, xor x true ≠ xor x false := by decide
  have h1 : xor (p i) (decide (i = i)) = xor (p i) (decide (i = j)) := congrFun h i
  have e1 : decide (i = i) = true := decide_eq_true rfl
  have e2 : decide (i = j) = false := decide_eq_false hne
  rw [e1, e2] at h1
  exact key _ h1

/-- Two two-step words differ: if `l ≠ j`, `l ≠ m` and `j ≠ m`, then
`p + e_l + e_l' ≠ p + e_j + e_m` (comparing coordinate `l` forces `l' = l`, so the left side is
`p`, while coordinate `j` differs).  Used in `nm_step_inv` to rule out that a robot moving along a
direction other than `a`, `b` lands next to the other occupied node of a distance-two pair. -/
theorem nm_flip2_ne {d : ℕ} (p : NW d) {l l' j m : Fin d} (hlj : l ≠ j) (hlm : l ≠ m)
    (hjm : j ≠ m) : flipR (flipR p l) l' ≠ flipR (flipR p j) m := by
  intro h
  have key3 : ∀ x y : Bool, xor (xor x true) y = xor (xor x false) false → y = true := by decide
  have key4 : ∀ x : Bool, xor (xor x false) false ≠ xor (xor x true) false := by decide
  have h1 : xor (xor (p l) (decide (l = l))) (decide (l = l')) =
      xor (xor (p l) (decide (l = j))) (decide (l = m)) := congrFun h l
  have e1 : decide (l = l) = true := decide_eq_true rfl
  have e2 : decide (l = j) = false := decide_eq_false hlj
  have e3 : decide (l = m) = false := decide_eq_false hlm
  rw [e1, e2, e3] at h1
  have hll : l = l' := of_decide_eq_true (key3 _ _ h1)
  have h2 : xor (xor (p j) (decide (j = l))) (decide (j = l')) =
      xor (xor (p j) (decide (j = j))) (decide (j = m)) := congrFun h j
  rw [← hll] at h2
  have e4 : decide (j = l) = false := decide_eq_false (Ne.symm hlj)
  have e5 : decide (j = j) = true := decide_eq_true rfl
  have e6 : decide (j = m) = false := decide_eq_false hjm
  rw [e4, e5, e6] at h2
  exact key4 _ h2

/-- The adjacency of `Q_d`. -/
abbrev nmAdj {d : ℕ} (p q : NW d) : Prop := ∃ j, q = flipR p j

/-- The adjacency `nmAdj` of `Q_d` is symmetric (flip the same coordinate back). -/
theorem nm_adj_symm {d : ℕ} {p q : NW d} (h : nmAdj p q) : nmAdj q p := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨j, (nm_flipR_flipR p j).symm⟩

/-- The move `some j` read in the frame `π` takes the robot at `p` along the edge of the global
coordinate `π j`: `hdest p π (some j) = p + e_{π j}`. -/
theorem nm_hdest_some {d : ℕ} (p : NW d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  funext i
  show xor (p i) (decide (π.symm i = j)) = xor (p i) (decide (i = π j))
  have e : decide (π.symm i = j) = decide (i = π j) := by simp [Equiv.symm_apply_eq]
  rw [e]

/-- The frame map `z ↦ hframe p π z = p ⊕ π z` is injective, so each node of the cube has one
word of the view. -/
theorem nm_hframe_inj {d : ℕ} (p : NW d) (π : Equiv.Perm (Fin d)) {z z' : NW d}
    (h : hframe p π z = hframe p π z') : z = z' := by
  have bx : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
  funext i
  have h1 : xor (p (π i)) (z (π.symm (π i))) = xor (p (π i)) (z' (π.symm (π i))) :=
    congrFun h (π i)
  rw [Equiv.symm_apply_apply] at h1
  exact bx _ _ _ h1

/-- The word `e_i ⊕ e_i'` of the frame `π` at `p` is the node `p + e_{π i} + e_{π i'}`. -/
theorem nm_hframe_u2 {d : ℕ} (p : NW d) (π : Equiv.Perm (Fin d)) (i i' : Fin d) :
    hframe p π (fun l => xor (unitW i l) (unitW i' l)) = flipR (flipR p (π i)) (π i') := by
  have bx : ∀ x y w : Bool, xor x (xor y w) = xor (xor x y) w := by decide
  funext l
  have e1 : decide (π.symm l = i) = decide (l = π i) := by simp [Equiv.symm_apply_eq]
  have e2 : decide (π.symm l = i') = decide (l = π i') := by simp [Equiv.symm_apply_eq]
  show xor (p l) (xor (decide (π.symm l = i)) (decide (π.symm l = i'))) =
    xor (xor (p l) (decide (l = π i))) (decide (l = π i'))
  rw [e1, e2]
  exact bx _ _ _

/-- In the frame `π` at `p`, the word `z` names one of the three nodes `p`, `p + e_{π a}`,
`p + e_{π a} + e_{π b}` iff `z` is one of the words `0`, `e_a`, `e_a ⊕ e_b`.  So the three
nodes of such a path, read from its endpoint `p`, give a view independent of `p` and `π`. -/
theorem nm_mem3 {d : ℕ} (p : NW d) (π : Equiv.Perm (Fin d)) (a b : Fin d) (z : NW d) :
    (hframe p π z = p ∨ hframe p π z = flipR p (π a) ∨
        hframe p π z = flipR (flipR p (π a)) (π b)) ↔
      (z = (fun _ => false) ∨ z = unitW a ∨ z = (fun l => xor (unitW a l) (unitW b l))) := by
  have h0 : hframe p π (fun _ => false) = p := hframe_zero p π
  have h1 : hframe p π (unitW a) = flipR p (π a) := nm_hdest_some p π a
  have h2 := nm_hframe_u2 p π a b
  constructor
  · rintro (h | h | h)
    · exact Or.inl (nm_hframe_inj p π (h.trans h0.symm))
    · exact Or.inr (Or.inl (nm_hframe_inj p π (h.trans h1.symm)))
    · exact Or.inr (Or.inr (nm_hframe_inj p π (h.trans h2.symm)))
  · rintro (h | h | h)
    · exact Or.inl (by rw [h, h0])
    · exact Or.inr (Or.inl (by rw [h, h1]))
    · exact Or.inr (Or.inr (by rw [h, h2]))

/-- In the frame `π` at `p`, the word `z` names `p` or `p + e_{π a} + e_{π b}` iff `z` is `0` or
`e_a ⊕ e_b`: the two-node version of `nm_mem3`, for a pair at distance two. -/
theorem nm_mem2 {d : ℕ} (p : NW d) (π : Equiv.Perm (Fin d)) (a b : Fin d) (z : NW d) :
    (hframe p π z = p ∨ hframe p π z = flipR (flipR p (π a)) (π b)) ↔
      (z = (fun _ => false) ∨ z = (fun l => xor (unitW a l) (unitW b l))) := by
  have h0 : hframe p π (fun _ => false) = p := hframe_zero p π
  have h2 := nm_hframe_u2 p π a b
  constructor
  · rintro (h | h)
    · exact Or.inl (nm_hframe_inj p π (h.trans h0.symm))
    · exact Or.inr (nm_hframe_inj p π (h.trans h2.symm))
  · rintro (h | h)
    · exact Or.inl (by rw [h, h0])
    · exact Or.inr (by rw [h, h2])

/-- Two distinct directions `a ≠ b` can be sent to any two distinct directions `j ≠ m` by one
permutation of the coordinates (a composition of two swaps).  The adversary uses it to choose a
frame that aligns a configuration with the canonical one. -/
theorem nm_exists_perm {d : ℕ} {a b j m : Fin d} (hab : a ≠ b) (hjm : j ≠ m) :
    ∃ π : Equiv.Perm (Fin d), π a = j ∧ π b = m := by
  have h1 : Equiv.swap a j b ≠ j := by
    intro h
    have h2 : Equiv.swap a j b = Equiv.swap a j a := by rw [h, Equiv.swap_apply_left]
    exact hab (Equiv.injective _ h2).symm
  refine ⟨Equiv.swap (Equiv.swap a j b) m * Equiv.swap a j, ?_, ?_⟩
  · show Equiv.swap (Equiv.swap a j b) m (Equiv.swap a j a) = j
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hjm
  · show Equiv.swap (Equiv.swap a j b) m (Equiv.swap a j b) = m
    rw [Equiv.swap_apply_left]

/-- The node `v` is occupied. -/
abbrev nmOc {d k : ℕ} (c : Fin k → NW d) (v : NW d) : Prop := ∃ r, c r = v

/-- **The view of a path endpoint is canonical.**  If the occupied nodes of `c` are exactly
`p, p + e_{π a}, p + e_{π a} + e_{π b}` and those of `c'` are exactly
`p', p' + e_{π' a}, p' + e_{π' a} + e_{π' b}`, the views of the robot at `p` in frame `π` and of
the robot at `p'` in frame `π'` agree (no multiplicity detection: the view is the occupancy).
Used to transfer `hE` to case (1) of the module docstring. -/
theorem nm_view_E {d k k' : ℕ} (c : Fin k → NW d) (c' : Fin k' → NW d) (p p' : NW d)
    (π π' : Equiv.Perm (Fin d)) (a b : Fin d)
    (h : ∀ v, nmOc c v ↔ (v = p ∨ v = flipR p (π a) ∨ v = flipR (flipR p (π a)) (π b)))
    (h' : ∀ v, nmOc c' v ↔
      (v = p' ∨ v = flipR p' (π' a) ∨ v = flipR (flipR p' (π' a)) (π' b))) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  rw [nm_viewN, nm_viewN]
  refine if_congr ?_ rfl rfl
  show nmOc c (hframe p π z) ↔ nmOc c' (hframe p' π' z)
  rw [h, h', nm_mem3, nm_mem3]

/-- **The view of one end of a distance-two pair is canonical.**  If the occupied nodes of `c`
are exactly `p, p + e_{π a} + e_{π b}` and those of `c'` exactly
`p', p' + e_{π' a} + e_{π' b}`, the views of the robot at `p` in frame `π` and of the robot at
`p'` in frame `π'` agree.  Used to transfer `hD` to case (2) of the module docstring. -/
theorem nm_view_D {d k k' : ℕ} (c : Fin k → NW d) (c' : Fin k' → NW d) (p p' : NW d)
    (π π' : Equiv.Perm (Fin d)) (a b : Fin d)
    (h : ∀ v, nmOc c v ↔ (v = p ∨ v = flipR (flipR p (π a)) (π b)))
    (h' : ∀ v, nmOc c' v ↔ (v = p' ∨ v = flipR (flipR p' (π' a)) (π' b))) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  rw [nm_viewN, nm_viewN]
  refine if_congr ?_ rfl rfl
  show nmOc c (hframe p π z) ↔ nmOc c' (hframe p' π' z)
  rw [h, h', nm_mem2, nm_mem2]

/-- The occupied nodes of the three-robot configuration `![x, y, z]` are `x`, `y` and `z`. -/
theorem nm_occ3 {d : ℕ} (x y z v : NW d) :
    (∃ r : Fin 3, ![x, y, z] r = v) ↔ (v = x ∨ v = y ∨ v = z) := by
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r <;> first
      | exact Or.inl hr.symm
      | exact Or.inr (Or.inl hr.symm)
      | exact Or.inr (Or.inr hr.symm)
  · rintro (h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

/-- The occupied nodes of the two-robot configuration `![x, z]` are `x` and `z`. -/
theorem nm_occ2 {d : ℕ} (x z v : NW d) :
    (∃ r : Fin 2, ![x, z] r = v) ↔ (v = x ∨ v = z) := by
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r <;> first
      | exact Or.inl hr.symm
      | exact Or.inr hr.symm
  · rintro (h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩

/-! ## 3. The invariant -/

/-- At least two nodes are occupied, and the occupied nodes are never exactly two adjacent
nodes. -/
abbrev nmInv {d k : ℕ} (c : Fin k → NW d) : Prop :=
  (∃ u v, u ≠ v ∧ nmOc c u ∧ nmOc c v) ∧
    ∀ u v, nmAdj u v → ¬ ∀ x, nmOc c x → x = u ∨ x = v

/-- The invariant `nmInv` gives two distinct occupied nodes, so the configuration is not
gathered. -/
theorem nm_inv_not_gathered {d k : ℕ} {c : Fin k → NW d} (hI : nmInv c) : ¬ Gathered c := by
  obtain ⟨⟨u0, v0, huv, ⟨i, hi⟩, ⟨j, hj⟩⟩, -⟩ := hI
  intro hg
  exact huv (hi.symm.trans ((hg i j).trans hj))

/-- The start `![y + e_a, y, y + e_b]` with `a ≠ b` (a path on three nodes, one robot per node)
satisfies the invariant: its three occupied nodes are pairwise distinct, so they do not lie in a
pair of adjacent nodes. -/
theorem nm_inv_init {d : ℕ} (y : NW d) {a b : Fin d} (hab : a ≠ b) :
    nmInv ![flipR y a, y, flipR y b] := by
  have hxy : flipR y a ≠ y := nm_flipR_ne y a
  have hyz : y ≠ flipR y b := (nm_flipR_ne y b).symm
  have hxz : flipR y a ≠ flipR y b := fun h => hab (nm_flipR_inj y h)
  refine ⟨⟨flipR y a, y, hxy, ⟨0, rfl⟩, ⟨1, rfl⟩⟩, fun u v _ h => ?_⟩
  have hx := h (flipR y a) ⟨0, rfl⟩
  have hy := h y ⟨1, rfl⟩
  have hz := h (flipR y b) ⟨2, rfl⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    first
      | exact hxy (hx.trans hy.symm)
      | exact hxz (hx.trans hz.symm)
      | exact hyz (hy.trans hz.symm)

/-- A node `x` is occupied in `c` iff it is the node of the robot `r` or of another robot. -/
theorem nm_oc_split {d k : ℕ} (c : Fin k → NW d) (r : Fin k) (x : NW d) :
    nmOc c x ↔ (x = c r ∨ ∃ r', r' ≠ r ∧ c r' = x) := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases hsr : s = r
    · rw [hsr] at hs
      exact Or.inl hs.symm
    · exact Or.inr ⟨s, hsr, hs⟩
  · rintro (h | ⟨s, -, hs⟩)
    · exact ⟨r, h.symm⟩
    · exact ⟨s, hs⟩

/-- After the robot `r` moves to `q`, a node `x` is occupied iff `x = q` or another robot is
at `x` (the old node of `r` is free unless another robot stands there). -/
theorem nm_oc_upd {d k : ℕ} (c : Fin k → NW d) (r : Fin k) (q x : NW d) :
    nmOc (Function.update c r q) x ↔ (x = q ∨ ∃ r', r' ≠ r ∧ c r' = x) := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases hsr : s = r
    · rw [hsr, Function.update_self] at hs
      exact Or.inl hs.symm
    · rw [Function.update_of_ne hsr] at hs
      exact Or.inr ⟨s, hsr, hs⟩
  · rintro (h | ⟨s, hs, hsx⟩)
    · exact ⟨r, by rw [Function.update_self]; exact h.symm⟩
    · exact ⟨s, by rw [Function.update_of_ne hs]; exact hsx⟩

/-- A move of a robot that shares its node keeps the invariant. -/
theorem nm_inv_tower {d k : ℕ} {c : Fin k → NW d} {r : Fin k} (hI : nmInv c)
    (hpO : ∃ r', r' ≠ r ∧ c r' = c r) (q : NW d) : nmInv (Function.update c r q) := by
  obtain ⟨⟨u0, v0, huv, hu, hv⟩, hI2⟩ := hI
  obtain ⟨r', hr', hr'c⟩ := hpO
  have mono : ∀ x, nmOc c x → nmOc (Function.update c r q) x := by
    intro x hx
    rcases (nm_oc_split c r x).1 hx with e | ⟨s, hs, hsx⟩
    · exact (nm_oc_upd c r q x).2 (Or.inr ⟨r', hr', hr'c.trans e.symm⟩)
    · exact (nm_oc_upd c r q x).2 (Or.inr ⟨s, hs, hsx⟩)
  exact ⟨⟨u0, v0, huv, mono _ hu, mono _ hv⟩,
    fun u v huv' hall => hI2 u v huv' (fun x hx => hall x (mono x hx))⟩

/-- **The shape of a bad move**: a lone robot at `p` moves to the adjacent node `q ≠ p` and the
invariant breaks.  Then `p, q, w` is a path with `p` an endpoint, or `p, w` is a pair at
distance two with the common neighbour `q`. -/
theorem nm_shape {d k : ℕ} {c : Fin k → NW d} {r : Fin k} {q : NW d} (hI : nmInv c)
    (hpO : ¬ ∃ r', r' ≠ r ∧ c r' = c r) (hqp : q ≠ c r) (hpq : nmAdj (c r) q)
    (hbad : ¬ nmInv (Function.update c r q)) :
    (∃ w, nmAdj q w ∧ c r ≠ w ∧ ∀ v, nmOc c v ↔ (v = c r ∨ v = q ∨ v = w)) ∨
    (∃ w, nmAdj q w ∧ c r ≠ w ∧ ∀ v, nmOc c v ↔ (v = c r ∨ v = w)) := by
  obtain ⟨-, hI2⟩ := hI
  have hnoO : ∃ o, o ≠ q ∧ ∃ r', r' ≠ r ∧ c r' = o := by
    by_contra hno
    refine hI2 (c r) q hpq (fun x hx => ?_)
    rcases (nm_oc_split c r x).1 hx with h | ⟨s, hs, hsx⟩
    · exact Or.inl h
    · right
      by_contra hxq
      exact hno ⟨x, hxq, s, hs, hsx⟩
  obtain ⟨o, hoq, s, hsr, hso⟩ := hnoO
  have hqocc : nmOc (Function.update c r q) q := (nm_oc_upd c r q q).2 (Or.inl rfl)
  have hoocc : nmOc (Function.update c r q) o := (nm_oc_upd c r q o).2 (Or.inr ⟨s, hsr, hso⟩)
  have h1 : ∃ u v, u ≠ v ∧ nmOc (Function.update c r q) u ∧ nmOc (Function.update c r q) v :=
    ⟨q, o, hoq.symm, hqocc, hoocc⟩
  have h2 : ∃ u v, nmAdj u v ∧ ∀ x, nmOc (Function.update c r q) x → x = u ∨ x = v := by
    by_contra hh
    exact hbad ⟨h1, fun u v huv hall => hh ⟨u, v, huv, hall⟩⟩
  obtain ⟨u, v, huv, hall⟩ := h2
  obtain ⟨w, hqw, hall'⟩ : ∃ w, nmAdj q w ∧
      ∀ x, nmOc (Function.update c r q) x → x = q ∨ x = w := by
    rcases hall q hqocc with h | h
    · refine ⟨v, ?_, ?_⟩
      · rw [h]; exact huv
      · intro x hx
        rcases hall x hx with e | e
        · exact Or.inl (e.trans h.symm)
        · exact Or.inr e
    · refine ⟨u, ?_, ?_⟩
      · rw [h]; exact nm_adj_symm huv
      · intro x hx
        rcases hall x hx with e | e
        · exact Or.inr e
        · exact Or.inl (e.trans h.symm)
  have hwO : ∃ s', s' ≠ r ∧ c s' = w := by
    rcases hall' o hoocc with e | e
    · exact absurd e hoq
    · exact ⟨s, hsr, hso.trans e⟩
  have hpw : c r ≠ w := by
    intro h
    obtain ⟨s', hs', hsw⟩ := hwO
    exact hpO ⟨s', hs', hsw.trans h.symm⟩
  by_cases hqO : ∃ s', s' ≠ r ∧ c s' = q
  · left
    refine ⟨w, hqw, hpw, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · rcases (nm_oc_split c r v).1 hv with e | ⟨s2, hs2, hsv⟩
      · exact Or.inl e
      · exact Or.inr (hall' v ((nm_oc_upd c r q v).2 (Or.inr ⟨s2, hs2, hsv⟩)))
    · rcases hv with e | e | e
      · exact (nm_oc_split c r v).2 (Or.inl e)
      · obtain ⟨s', hs', hsq⟩ := hqO
        exact (nm_oc_split c r v).2 (Or.inr ⟨s', hs', hsq.trans e.symm⟩)
      · obtain ⟨s', hs', hsw⟩ := hwO
        exact (nm_oc_split c r v).2 (Or.inr ⟨s', hs', hsw.trans e.symm⟩)
  · right
    refine ⟨w, hqw, hpw, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · rcases (nm_oc_split c r v).1 hv with e | ⟨s2, hs2, hsv⟩
      · exact Or.inl e
      · rcases hall' v ((nm_oc_upd c r q v).2 (Or.inr ⟨s2, hs2, hsv⟩)) with e | e
        · exact absurd ⟨s2, hs2, hsv.trans e⟩ hqO
        · exact Or.inr e
    · rcases hv with e | e
      · exact (nm_oc_split c r v).2 (Or.inl e)
      · obtain ⟨s', hs', hsw⟩ := hwO
        exact (nm_oc_split c r v).2 (Or.inr ⟨s', hs', hsw.trans e.symm⟩)

/-! ## 4. The adversary's step -/

/-- The configuration after the robot `r` moved in the frame `π`. -/
def nmStep (u : HRule) {d k : ℕ} (c : Fin k → NW d) (r : Fin k) (π : Equiv.Perm (Fin d)) :
    Fin k → NW d :=
  Function.update c r (hdest (c r) π (u.move d (hview .none c (c r) π)))

/-- **A step that breaks the invariant.**  If the robot `r` stands alone on its node, the
invariant holds before, and the step of `u` in the frame `π` (`nmStep`) breaks it, then the rule
moves `r` to a neighbour `q ≠ c r`, and the configuration before the step has the shape of
`nm_shape`: a path `c r, q, w` (the robot is an endpoint, moving onto the centre) or a pair
`c r, w` at distance two with the common neighbour `q`.  Staying (`none`) keeps the
configuration and so cannot break the invariant. -/
theorem nm_bad_shape (u : HRule) {d k : ℕ} {c : Fin k → NW d} {r : Fin k} (hI : nmInv c)
    (hpO : ¬ ∃ r', r' ≠ r ∧ c r' = c r) (π : Equiv.Perm (Fin d))
    (hbad : ¬ nmInv (nmStep u c r π)) :
    ∃ q, q ≠ c r ∧ q = hdest (c r) π (u.move d (hview .none c (c r) π)) ∧ nmAdj (c r) q ∧
      ((∃ w, nmAdj q w ∧ c r ≠ w ∧ ∀ v, nmOc c v ↔ (v = c r ∨ v = q ∨ v = w)) ∨
       (∃ w, nmAdj q w ∧ c r ≠ w ∧ ∀ v, nmOc c v ↔ (v = c r ∨ v = w))) := by
  have hbad' : ¬ nmInv (Function.update c r
      (hdest (c r) π (u.move d (hview .none c (c r) π)))) := hbad
  generalize hq : hdest (c r) π (u.move d (hview .none c (c r) π)) = q at hbad'
  have hqp : q ≠ c r := by
    intro h
    rw [h, Function.update_eq_self] at hbad'
    exact hbad' hI
  have hadj : nmAdj (c r) q := by
    rcases hmv : u.move d (hview .none c (c r) π) with _ | i
    · rw [hmv] at hq
      exact absurd hq.symm hqp
    · rw [hmv] at hq
      exact ⟨π i, by rw [← hq]; exact nm_hdest_some _ _ _⟩
  exact ⟨q, hqp, rfl, hadj, nm_shape hI hpO hqp hadj hbad'⟩

/-- **Only `hE` and `hD` are used**: from a configuration with the invariant, the adversary has
a frame for the active robot that keeps it. -/
theorem nm_step_inv (u : HRule) {d k : ℕ} {a b : Fin d} (hab : a ≠ b) (y : NW d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hD : ¬ (u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some a ∨
      u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some b))
    {c : Fin k → NW d} (hI : nmInv c) (r : Fin k) :
    ∃ π : Equiv.Perm (Fin d), nmInv (nmStep u c r π) := by
  by_cases hpO : ∃ r', r' ≠ r ∧ c r' = c r
  · exact ⟨1, nm_inv_tower hI hpO _⟩
  by_contra H0
  have H : ∀ π : Equiv.Perm (Fin d), ¬ nmInv (nmStep u c r π) := fun π h => H0 ⟨π, h⟩
  obtain ⟨q, -, -, hpq, hsh⟩ := nm_bad_shape u hI hpO 1 (H 1)
  obtain ⟨j, hj⟩ := hpq
  subst hj
  rcases hsh with ⟨w, hqw, hpw, hocc⟩ | ⟨w, hqw, hpw, hocc⟩
  · -- the occupied nodes are a path whose endpoint is the active robot
    obtain ⟨m, hm⟩ := hqw
    subst hm
    have hjm : j ≠ m := fun h => hpw (by rw [← h, nm_flipR_flipR])
    obtain ⟨π, hπa, hπb⟩ := nm_exists_perm hab hjm
    have hv : hview .none c (c r) π = hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
      refine nm_view_E c _ (c r) (flipR y a) π 1 a b ?_ ?_
      · rw [hπa, hπb]; exact hocc
      · intro v
        refine (nm_occ3 _ _ _ v).trans ?_
        show (v = flipR y a ∨ v = y ∨ v = flipR y b) ↔
          (v = flipR y a ∨ v = flipR (flipR y a) a ∨ v = flipR (flipR (flipR y a) a) b)
        rw [nm_flipR_flipR]
    have hmv : u.move d (hview .none c (c r) π) = none := by rw [hv]; exact hE
    apply H π
    show nmInv (Function.update c r (hdest (c r) π (u.move d (hview .none c (c r) π))))
    rw [hmv]
    show nmInv (Function.update c r (c r))
    rw [Function.update_eq_self]
    exact hI
  · -- the occupied nodes are a pair at distance two
    obtain ⟨m, hm⟩ := hqw
    subst hm
    have hjm : j ≠ m := fun h => hpw (by rw [← h, nm_flipR_flipR])
    obtain ⟨π, hπa, hπb⟩ := nm_exists_perm hab hjm
    have hv : hview .none c (c r) π = hview .none ![flipR y a, flipR y b] (flipR y a) 1 := by
      refine nm_view_D c _ (c r) (flipR y a) π 1 a b ?_ ?_
      · rw [hπa, hπb]; exact hocc
      · intro v
        refine (nm_occ2 _ _ v).trans ?_
        show (v = flipR y a ∨ v = flipR y b) ↔
          (v = flipR y a ∨ v = flipR (flipR (flipR y a) a) b)
        rw [nm_flipR_flipR]
    have hD' : ¬ (u.move d (hview .none c (c r) π) = some a ∨
        u.move d (hview .none c (c r) π) = some b) := by
      rw [hv]; exact hD
    obtain ⟨q', hq'p, hq', -, hsh'⟩ := nm_bad_shape u hI hpO π (H π)
    rcases hsh' with ⟨w', hq'w', hpw', hocc'⟩ | ⟨w', hq'w', hpw', hocc'⟩
    · have h1 : q' = flipR (flipR (c r) j) m := by
        rcases (hocc q').1 ((hocc' q').2 (Or.inr (Or.inl rfl))) with e | e
        · exact absurd e hq'p
        · exact e
      have h2 : w' = flipR (flipR (c r) j) m := by
        rcases (hocc w').1 ((hocc' w').2 (Or.inr (Or.inr rfl))) with e | e
        · exact absurd e.symm hpw'
        · exact e
      obtain ⟨l, hl⟩ := hq'w'
      exact nm_flipR_ne q' l (hl.symm.trans (h2.trans h1.symm))
    · have h2 : w' = flipR (flipR (c r) j) m := by
        rcases (hocc w').1 ((hocc' w').2 (Or.inr rfl)) with e | e
        · exact absurd e.symm hpw'
        · exact e
      obtain ⟨l, hl⟩ := hq'w'
      rw [h2] at hl
      rcases hmv : u.move d (hview .none c (c r) π) with _ | i
      · rw [hmv] at hq'
        exact hq'p hq'
      · rw [hmv] at hq' hD'
        have hia : i ≠ a := fun h => hD' (Or.inl (by rw [h]))
        have hib : i ≠ b := fun h => hD' (Or.inr (by rw [h]))
        have hq'' : q' = flipR (c r) (π i) := hq'.trans (nm_hdest_some _ _ _)
        rw [hq''] at hl
        exact nm_flip2_ne (c r) (fun h => hia (π.injective (h.trans hπa.symm)))
          (fun h => hib (π.injective (h.trans hπb.symm))) hjm hl.symm

open Classical in
/-- The adversary's frame: one that keeps the invariant, when there is one. -/
noncomputable def nmPick (u : HRule) {d k : ℕ} (c : Fin k → NW d) (r : Fin k) :
    Equiv.Perm (Fin d) :=
  if h : ∃ π : Equiv.Perm (Fin d), nmInv (nmStep u c r π) then Classical.choose h else 1

/-- When some frame keeps the invariant for the move of the robot `r`, the frame `nmPick`
chosen by the adversary keeps it. -/
theorem nmPick_spec (u : HRule) {d k : ℕ} (c : Fin k → NW d) (r : Fin k)
    (h : ∃ π : Equiv.Perm (Fin d), nmInv (nmStep u c r π)) :
    nmInv (nmStep u c r (nmPick u c r)) := by
  unfold nmPick
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The positions of the execution. -/
noncomputable def nmPos (u : HRule) {d k : ℕ} (hk : 1 ≤ k) (st : Fin k → NW d) :
    ℕ → Fin k → NW d
  | 0 => st
  | t + 1 => nmStep u (nmPos u hk st t) (nmAct k hk t) (nmPick u (nmPos u hk st t) (nmAct k hk t))

/-- A three-node path has a non-gathering placement when the distance-two pair does not move to a midpoint.

Hypotheses: `a ≠ b`; `hE`: the endpoint `y + e_a` of the path `y + e_a, y, y + e_b`, in the
identity frame, stays; `hD`: the robot at `y + e_a` of the pair `y + e_a, y + e_b` (distance two),
in the identity frame, answers neither `some a` (onto `y`) nor `some b` (onto `y + e_a + e_b`),
the two directions towards a common neighbour.  Conclusion: three robots, one on each node of
the path (an occupancy of `U_H`), form an instance of `hypercube_rr` that `u` does not solve;
the adversary runs the round robin `0, 1, 2` with the frames `nmPick`, which keep `nmInv` by
`nm_step_inv`.  The direction `e` and the hypotheses `hea`, `heb` (the case split of the parent
task) are not used by the proof. -/
theorem path3_bad_clawSide_qLeaf_rInner_noMidpoint (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)

    (hD : ¬ (u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some a ∨
      u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some b)) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hk3 : 1 ≤ 3 := by norm_num
  refine ⟨3, hk3, ![flipR y a, y, flipR y b], fun j => (nm_occ3 _ _ _ _).1 ⟨j, rfl⟩,
    ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  have hall : ∀ t, nmInv (nmPos u hk3 ![flipR y a, y, flipR y b] t) := by
    intro t
    induction t with
    | zero => exact nm_inv_init y hab
    | succ t ih =>
      have := nmPick_spec u (nmPos u hk3 ![flipR y a, y, flipR y b] t) (nmAct 3 hk3 t)
        (nm_step_inv u hab y hE hD ih _)
      exact this
  exact nm_not_solves (nmExec hd hk3 _ u (nmPos u hk3 ![flipR y a, y, flipR y b])
    (fun t r => nmPick u (nmPos u hk3 ![flipR y a, y, flipR y b] t) r) rfl (fun t => rfl))
    (fun t => nm_inv_not_gathered (hall t))

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawSideQLeafRInnerNoMidpoint
