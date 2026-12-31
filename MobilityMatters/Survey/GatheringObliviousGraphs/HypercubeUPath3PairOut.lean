module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, endpoint stays, centre onto an endpoint, distance-2 pair leaves the square

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9 ("all P3 are
equivalent"), §3 p.4 (an occupancy is gatherable if one algorithm gathers all its placements).
Subtask of #1192 (`path3_bad_far`, `HypercubeUPath3Far.lean`).  Path `x = flipR y a`, `y`,
`z = flipR y b`.  Known: `hA` (a robot of two adjacent occupied nodes moves onto the other, frame
`1`), the endpoint `x` stays, the centre `y` moves onto an endpoint (`some a` or `some b`), and a robot at `x` whose only other occupied node is `z` (frame `1`) moves along `e ∉ {a, b}` (so `d ≥ 3`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_pairOut` | PROVED |

**Proof** (the last-move argument of [Cicerone2025Gathering] Theorem 3 p.7, made exact).  Three
single robots on `x, y, z`, round robin `0, 1, 2`.  The adversary's frame (`frameP`): if some frame
shows the robot the canonical endpoint view (`EV`), that frame; else if some frame shows it the
canonical distance-2 pair view (`DV`), that frame; else `1`.  Invariant (`step_ng`): the occupied
nodes never lie inside one edge (`InEdge`; a gathered configuration does).  A single move can put
them inside an edge only (i) from a `P₃`, its endpoint moving onto the centre, or (ii) from two
nodes at distance 2, one moving to a common neighbour.  In (i) the robot sees `EV` (`view_E`) and
stays (`hE`); in (ii) it sees `DV` (`view_D`) and moves along a coordinate the frame sends outside
the pair's square (`hD`, `e ∉ {a, b}`).  So the run is never gathered.  The hypotheses `hA` and
`hC` are not needed.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3PairOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-! ## Helpers (copied from `HypercubeUPath3.lean` §1 under new names) -/

/-- The words of `Q_d`. -/
abbrev W (d : ℕ) := Fin d → Bool

/-- Flipping the same coordinate twice gives the word back. -/
theorem flipR_flipR {d : ℕ} (p : W d) (i : Fin d) : flipR (flipR p i) i = p := by
  funext l; simp [flipR]

/-- Flipping one coordinate changes the word (no loop at a node of `Q_d`). -/
theorem flipR_ne {d : ℕ} (p : W d) (i : Fin d) : flipR p i ≠ p := fun h => by
  have := congrFun h i; simp [flipR] at this

/-- Flipping two coordinates of one word gives the same word only if the coordinates agree:
the `d` neighbours `flipR p i` of `p` are distinct. -/
theorem flipR_inj {d : ℕ} {p : W d} {a b : Fin d} (h : flipR p a = flipR p b) : a = b := by
  have := congrFun h a; by_contra hab; simp [flipR, hab] at this

/-- The frame `π` of a robot at `p` sends the unit word `e_j` to the neighbour `flipR p (π j)`. -/
theorem hframe_unitR {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hframe p π (unitW j) = flipR p (π j) := by
  funext l; simp [hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- The answer `some j`, read in the frame `π`, moves a robot at `p` to `flipR p (π j)`. -/
theorem hdest_someR {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := hframe_unitR p π j

/-- A frame is injective: distinct words of the frame name distinct nodes. -/
theorem hframe_injR {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) {z z' : W d}
    (h : hframe p π z = hframe p π z') : z = z' := by
  funext l; have := congrFun h (π l); simpa [hframe] using this

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_noneR {d k : ℕ} (c : Fin k → W d) (p : W d) (π : Equiv.Perm (Fin d)) (z : W d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Shared.HviewNone.hview_none c p π z

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def actIdR (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round robin `0, 1, …, k - 1`. -/
def schedIdR (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := fun t => {actIdR k hk t}

open MobilityMatters.Schedule in
/-- The round robin `schedIdR` is admitted by the scheduler of `hypercube_rr`: one robot per
round (sequential) in the fixed cyclic order `0, 1, …, k - 1` (round robin, with the
permutation `1`). -/
theorem schedIdR_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (schedIdR k hk) := by
  show IsSequential (schedIdR k hk) ∧ RoundRobin (schedIdR k hk)
  refine ⟨⟨fun t => ⟨actIdR k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({actIdR k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [actIdR, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({actIdR k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [actIdR, hj]

/-- **An execution from a recursion**: one robot per round in the order `0, 1, …, k - 1`, with
the adversary's frames `F`. -/
def mkExecR {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → W d) (u : HRule)
    (pos : ℕ → Fin k → W d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (actIdR k hk t)
      (hdest (pos t (actIdR k hk t)) (F t (actIdR k hk t))
        (u.move d (hview .none (pos t) (pos t (actIdR k hk t)) (F t (actIdR k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := schedIdR k hk
  frame := F
  start := h0
  sched := schedIdR_ok k hk
  step_active t j hj := by
    have hj' : j = actIdR k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actIdR k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- One admitted execution that is never gathered refutes `hSolves` on the instance. -/
theorem not_solves_ofR {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → W d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-! ## Canonical views -/

/-- The canonical endpoint view: a robot at `flipR y a` of the path `flipR y a, y, flipR y b`,
frame `1`. -/
def EV {d : ℕ} (y : W d) (a b : Fin d) : W d → ℕ :=
  hview .none ![flipR y a, y, flipR y b] (flipR y a) 1

/-- The canonical distance-2 pair view: a robot at `flipR y a`, the other node `flipR y b`,
frame `1`. -/
def DV {d : ℕ} (y : W d) (a b : Fin d) : W d → ℕ :=
  hview .none ![flipR y a, flipR y b] (flipR y a) 1

/-- The word `e_a ⊕ e_b`. -/
def u2 {d : ℕ} (a b : Fin d) : W d := fun s => xor (decide (s = a)) (decide (s = b))

/-- The frame `π` of a robot at `p` sends `e_a ⊕ e_b` to the node `flipR (flipR p (π a)) (π b)`. -/
theorem hframe_u2 {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (a b : Fin d) :
    hframe p π (u2 a b) = flipR (flipR p (π a)) (π b) := by
  funext s; simp [hframe, u2, flipR, Equiv.symm_apply_eq]

/-- For `a ≠ b` and `l ≠ i` some permutation of the coordinates sends `a ↦ l` and `b ↦ i`. -/
theorem exists_perm2 {d : ℕ} (a b l i : Fin d) (hab : a ≠ b) (hli : l ≠ i) :
    ∃ π : Equiv.Perm (Fin d), π a = l ∧ π b = i := by
  refine ⟨(Equiv.swap a l).trans (Equiv.swap (Equiv.swap a l b) i), ?_, ?_⟩
  · have hne : Equiv.swap a l b ≠ l := fun h =>
      hab ((Equiv.swap a l).injective (h.trans (Equiv.swap_apply_left a l).symm)).symm
    rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hli
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Through the frame `π` of a robot at `p`, the three nodes `p`, `flipR p (π a)`,
`flipR (flipR p (π a)) (π b)` are named by exactly the words `0`, `e_a`, `e_a ⊕ e_b`. -/
theorem frame3_iff {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (a b : Fin d) (z : W d) :
    (hframe p π z = p ∨ hframe p π z = flipR p (π a) ∨
      hframe p π z = flipR (flipR p (π a)) (π b)) ↔
      ((z = fun _ => false) ∨ z = unitW a ∨ z = u2 a b) := by
  have e0 : hframe p π z = p ↔ z = fun _ => false :=
    ⟨fun h => hframe_injR _ _ (h.trans (hframe_zero p _).symm), fun h => h ▸ hframe_zero p _⟩
  have e1 : hframe p π z = flipR p (π a) ↔ z = unitW a := by
    rw [← hframe_unitR]; exact ⟨hframe_injR _ _, fun h => h ▸ rfl⟩
  have e2 : hframe p π z = flipR (flipR p (π a)) (π b) ↔ z = u2 a b := by
    rw [← hframe_u2]; exact ⟨hframe_injR _ _, fun h => h ▸ rfl⟩
  rw [e0, e1, e2]

/-- Through the frame `π` of a robot at `p`, the two nodes `p` and
`flipR (flipR p (π a)) (π b)` are named by exactly the words `0` and `e_a ⊕ e_b`. -/
theorem frame2_iff {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (a b : Fin d) (z : W d) :
    (hframe p π z = p ∨ hframe p π z = flipR (flipR p (π a)) (π b)) ↔
      ((z = fun _ => false) ∨ z = u2 a b) := by
  have e0 : hframe p π z = p ↔ z = fun _ => false :=
    ⟨fun h => hframe_injR _ _ (h.trans (hframe_zero p _).symm), fun h => h ▸ hframe_zero p _⟩
  have e2 : hframe p π z = flipR (flipR p (π a)) (π b) ↔ z = u2 a b := by
    rw [← hframe_u2]; exact ⟨hframe_injR _ _, fun h => h ▸ rfl⟩
  rw [e0, e2]

/-- The occupied nodes of the three-robot configuration `![u, v, w]` are `u`, `v`, `w`. -/
theorem occ3 {d : ℕ} (u v w q : W d) :
    (∃ r, (![u, v, w] : Fin 3 → W d) r = q) ↔ (q = u ∨ q = v ∨ q = w) := by
  constructor
  · rintro ⟨r, rfl⟩
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The occupied nodes of the two-robot configuration `![u, v]` are `u` and `v`. -/
theorem occ2 {d : ℕ} (u v q : W d) :
    (∃ r, (![u, v] : Fin 2 → W d) r = q) ↔ (q = u ∨ q = v) := by
  constructor
  · rintro ⟨r, rfl⟩
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- A robot at the endpoint `p` of a `P₃` `p, flipR p l, flipR (flipR p l) i` sees `EV` through
a frame sending `a ↦ l`, `b ↦ i`. -/
theorem view_E {d k : ℕ} (c : Fin k → W d) (p y : W d) (a b l i : Fin d) (hab : a ≠ b)
    (hli : l ≠ i)
    (hocc : ∀ q, (∃ r, c r = q) ↔ (q = p ∨ q = flipR p l ∨ q = flipR (flipR p l) i)) :
    ∃ π, hview .none c p π = EV y a b := by
  obtain ⟨π, hπa, hπb⟩ := exists_perm2 a b l i hab hli
  refine ⟨π, funext fun z => ?_⟩
  unfold EV
  rw [hview_noneR, hview_noneR]
  have h1 : (∃ r, c r = hframe p π z) ↔ ((z = fun _ => false) ∨ z = unitW a ∨ z = u2 a b) := by
    rw [hocc, ← hπa, ← hπb]; exact frame3_iff p π a b z
  have h2 : (∃ r, (![flipR y a, y, flipR y b] : Fin 3 → W d) r = hframe (flipR y a) 1 z) ↔
      ((z = fun _ => false) ∨ z = unitW a ∨ z = u2 a b) := by
    have := frame3_iff (flipR y a) 1 a b z
    rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, flipR_flipR] at this
    rw [occ3]; exact this
  by_cases hz : (z = fun _ => false) ∨ z = unitW a ∨ z = u2 a b
  · rw [if_pos (h1.mpr hz), if_pos (h2.mpr hz)]
  · rw [if_neg (fun h => hz (h1.mp h)), if_neg (fun h => hz (h2.mp h))]

/-- A robot at `p` of two nodes `p, flipR (flipR p l) i` at distance 2 sees `DV` through a frame
sending `a ↦ l`, `b ↦ i`. -/
theorem view_D {d k : ℕ} (c : Fin k → W d) (p y : W d) (a b l i : Fin d) (hab : a ≠ b)
    (hli : l ≠ i) (hocc : ∀ q, (∃ r, c r = q) ↔ (q = p ∨ q = flipR (flipR p l) i)) :
    ∃ π, hview .none c p π = DV y a b := by
  obtain ⟨π, hπa, hπb⟩ := exists_perm2 a b l i hab hli
  refine ⟨π, funext fun z => ?_⟩
  unfold DV
  rw [hview_noneR, hview_noneR]
  have h1 : (∃ r, c r = hframe p π z) ↔ ((z = fun _ => false) ∨ z = u2 a b) := by
    rw [hocc, ← hπa, ← hπb]; exact frame2_iff p π a b z
  have h2 : (∃ r, (![flipR y a, flipR y b] : Fin 2 → W d) r = hframe (flipR y a) 1 z) ↔
      ((z = fun _ => false) ∨ z = u2 a b) := by
    have := frame2_iff (flipR y a) 1 a b z
    rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, flipR_flipR] at this
    rw [occ2]; exact this
  by_cases hz : (z = fun _ => false) ∨ z = u2 a b
  · rw [if_pos (h1.mpr hz), if_pos (h2.mpr hz)]
  · rw [if_neg (fun h => hz (h1.mp h)), if_neg (fun h => hz (h2.mp h))]

/-! ## The adversary and the invariant -/

/-- The adversary's frame of a robot at `p`: one showing `E` if any, else one showing `D` if any,
else `1`. -/
noncomputable def frameP {d k : ℕ} (E D : W d → ℕ) (c : Fin k → W d) (p : W d) :
    Equiv.Perm (Fin d) :=
  if h : ∃ π, hview .none c p π = E then h.choose
  else if h' : ∃ π, hview .none c p π = D then h'.choose else 1

/-- If some frame shows the robot at `p` the view `E`, the adversary's frame `frameP` does. -/
theorem frameP_E {d k : ℕ} {E D : W d → ℕ} {c : Fin k → W d} {p : W d}
    (h : ∃ π, hview .none c p π = E) : hview .none c p (frameP E D c p) = E := by
  unfold frameP; rw [dif_pos h]; exact h.choose_spec

/-- If no frame shows the robot at `p` the view `E` and some frame shows it `D`, the
adversary's frame `frameP` shows it `D`. -/
theorem frameP_D {d k : ℕ} {E D : W d → ℕ} {c : Fin k → W d} {p : W d}
    (h1 : ¬ ∃ π, hview .none c p π = E) (h : ∃ π, hview .none c p π = D) :
    hview .none c p (frameP E D c p) = D := by
  unfold frameP; rw [dif_neg h1, dif_pos h]; exact h.choose_spec

/-- One round: the robot `r` moves by the rule in the adversary's frame. -/
noncomputable def stepP {d k : ℕ} (u : HRule) (E D : W d → ℕ) (c : Fin k → W d) (r : Fin k) :
    Fin k → W d :=
  Function.update c r (hdest (c r) (frameP E D c (c r))
    (u.move d (hview .none c (c r) (frameP E D c (c r)))))

/-- The occupied nodes lie inside one edge (or on one node). -/
def InEdge {d k : ℕ} (c : Fin k → W d) : Prop :=
  ∃ u i, ∀ r, c r = u ∨ c r = flipR u i

/-- A gathered configuration lies inside one edge (on one node). -/
theorem inEdge_of_gathered {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (c : Fin k → W d)
    (h : Gathered c) : InEdge c :=
  ⟨c ⟨0, hk⟩, ⟨0, hd⟩, fun r => Or.inl (h r _)⟩

/-- The start: the three nodes `flipR y a`, `y`, `flipR y b` of the `P₃` (`a ≠ b`) do not lie
inside one edge. -/
theorem init_ng {d : ℕ} (y : W d) (a b : Fin d) (hab : a ≠ b) :
    ¬ InEdge (![flipR y a, y, flipR y b] : Fin 3 → W d) := by
  rintro ⟨u0, i, h⟩
  have hxy : flipR y a ≠ y := flipR_ne y a
  have hyz : y ≠ flipR y b := (flipR_ne y b).symm
  have hxz : flipR y a ≠ flipR y b := fun h => hab (flipR_inj h)
  have h0 : flipR y a = u0 ∨ flipR y a = flipR u0 i := h 0
  have h1 : y = u0 ∨ y = flipR u0 i := h 1
  have h2 : flipR y b = u0 ∨ flipR y b = flipR u0 i := h 2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first
    | exact hxy (h0.trans h1.symm)
    | exact hyz (h1.trans h2.symm)
    | exact hxz (h0.trans h2.symm)

/-- **The invariant step**: one round never brings the occupied nodes inside one edge. -/
theorem step_ng {d k : ℕ} (u : HRule) (y : W d) (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (hE : u.move d (EV y a b) = none) (hD : u.move d (DV y a b) = some e)
    (c : Fin k → W d) (r : Fin k) (hng : ¬ InEdge c) :
    ¬ InEdge (stepP u (EV y a b) (DV y a b) c r) := by
  rintro ⟨u0, i, hin⟩
  unfold stepP at hin
  generalize hF : frameP (EV y a b) (DV y a b) c (c r) = π at hin
  generalize hm : u.move d (hview .none c (c r) π) = m at hin
  have hoth : ∀ r', r' ≠ r → c r' = u0 ∨ c r' = flipR u0 i := fun r' h => by
    have := hin r'; rwa [Function.update_of_ne h] at this
  have hp' := hin r
  rw [Function.update_self] at hp'
  have noE : (∃ π', hview .none c (c r) π' = EV y a b) → m = none := fun h => by
    rw [← hm, ← hF, frameP_E h, hE]
  cases m with
  | none =>
    exact hng ⟨u0, i, fun r' => by
      by_cases h : r' = r
      · subst h; exact hp'
      · exact hoth r' h⟩
  | some j =>
    rw [hdest_someR] at hp'
    have hoth' : ∀ r', r' ≠ r →
        c r' = flipR (c r) (π j) ∨ c r' = flipR (flipR (c r) (π j)) i := by
      intro r' h
      rcases hp' with h1 | h1 <;> rcases hoth r' h with h2 | h2
      · exact Or.inl (h2.trans h1.symm)
      · right; rw [h2, h1]
      · right; rw [h2, h1, flipR_flipR]
      · exact Or.inl (h2.trans h1.symm)
    have hli : π j ≠ i := by
      intro hji
      apply hng
      refine ⟨c r, π j, fun r' => ?_⟩
      by_cases h : r' = r
      · subst h; exact Or.inl rfl
      · rcases hoth' r' h with h2 | h2
        · exact Or.inr h2
        · left; rw [h2, hji, flipR_flipR]
    by_cases h2 : ∃ r2, r2 ≠ r ∧ c r2 = flipR (flipR (c r) (π j)) i
    swap
    · push_neg at h2
      apply hng
      refine ⟨c r, π j, fun r' => ?_⟩
      by_cases h : r' = r
      · subst h; exact Or.inl rfl
      · rcases hoth' r' h with h3 | h3
        · exact Or.inr h3
        · exact absurd h3 (h2 r' h)
    obtain ⟨r2, hr2, hc2⟩ := h2
    by_cases h1 : ∃ r1, r1 ≠ r ∧ c r1 = flipR (c r) (π j)
    · obtain ⟨r1, hr1, hc1⟩ := h1
      have hocc : ∀ q, (∃ r', c r' = q) ↔
          (q = c r ∨ q = flipR (c r) (π j) ∨ q = flipR (flipR (c r) (π j)) i) := fun q =>
        ⟨fun ⟨r', hr'⟩ => by
          by_cases h : r' = r
          · subst h; exact Or.inl hr'.symm
          · rcases hoth' r' h with h3 | h3
            · exact Or.inr (Or.inl (hr'.symm.trans h3))
            · exact Or.inr (Or.inr (hr'.symm.trans h3)),
         fun h => by
          rcases h with h | h | h
          · exact ⟨r, h.symm⟩
          · exact ⟨r1, hc1.trans h.symm⟩
          · exact ⟨r2, hc2.trans h.symm⟩⟩
      cases noE (view_E c (c r) y a b (π j) i hab hli hocc)
    · push_neg at h1
      have hocc : ∀ q, (∃ r', c r' = q) ↔
          (q = c r ∨ q = flipR (flipR (c r) (π j)) i) := fun q =>
        ⟨fun ⟨r', hr'⟩ => by
          by_cases h : r' = r
          · subst h; exact Or.inl hr'.symm
          · rcases hoth' r' h with h3 | h3
            · exact absurd h3 (h1 r' h)
            · exact Or.inr (hr'.symm.trans h3),
         fun h => by
          rcases h with h | h
          · exact ⟨r, h.symm⟩
          · exact ⟨r2, hc2.trans h.symm⟩⟩
      by_cases hEx : ∃ π', hview .none c (c r) π' = EV y a b
      · cases noE hEx
      have hv : hview .none c (c r) π = DV y a b :=
        hF ▸ frameP_D hEx (view_D c (c r) y a b (π j) i hab hli hocc)
      rw [hv, hD] at hm
      have hje : j = e := (Option.some_injective _ hm).symm
      have hli' : π e ≠ i := hje ▸ hli
      let w : W d := fun s => xor (decide (π s = π j)) (decide (π s = i))
      have hw : hframe (c r) π w = flipR (flipR (c r) (π j)) i := by
        funext s; simp [w, hframe, flipR, Bool.xor_assoc, Equiv.symm_apply_eq]
      have h1e : (Equiv.symm (1 : Equiv.Perm (Fin d))) e = e := rfl
      have h1v := congrFun hv w
      rw [hview_noneR, if_pos ⟨r2, hc2.trans hw.symm⟩] at h1v
      unfold DV at h1v
      rw [hview_noneR] at h1v
      by_cases hx : ∃ r0, (![flipR y a, flipR y b] : Fin 2 → W d) r0 = hframe (flipR y a) 1 w
      · rw [occ2] at hx
        rcases hx with hx | hx
        · have := congrFun hx e
          simp [w, hframe, flipR, hje, hea, heb, hli', h1e] at this
        · have := congrFun hx e
          simp [w, hframe, flipR, hje, hea, heb, hli', h1e] at this
      · rw [if_neg hx] at h1v
        exact absurd h1v (by norm_num)

/-- The run with the frames `frameP`, one robot per round in the order `0, 1, …, k - 1`. -/
noncomputable def posP {d k : ℕ} (hk : 1 ≤ k) (u : HRule) (E D : W d → ℕ) (st : Fin k → W d) :
    ℕ → Fin k → W d
  | 0 => st
  | t + 1 => stepP u E D (posP hk u E D st t) (actIdR k hk t)

/-- **[Cicerone2025Gathering] Corollary 1 p.8, one case of the rule**: if the endpoint of the
`P₃` `flipR y a, y, flipR y b` stays (`hE`) and a robot of a distance-2 pair moves along a
coordinate `e ∉ {a, b}` (`hD`), some placement of this occupancy (three robots, one per node)
is not gathered by `u` under round robin. The hypotheses `hA` (a robot of two adjacent occupied
nodes moves onto the other) and `hC` (the centre moves onto an endpoint) fix the case of the
parent split (#1192) and are not used by the proof. -/
theorem path3_bad_pairOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some a ∨
      u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some b)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some e) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  refine ⟨3, by norm_num, ![flipR y a, y, flipR y b], fun j => ?_, ⟨0, rfl⟩, ⟨1, rfl⟩,
    ⟨2, rfl⟩, ?_⟩
  · fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have hk : 1 ≤ 3 := by norm_num
    have hinv : ∀ t, ¬ InEdge (posP hk u (EV y a b) (DV y a b) ![flipR y a, y, flipR y b] t) := by
      intro t
      induction t with
      | zero => exact init_ng y a b hab
      | succ t ih => exact step_ng u y a b e hab hea heb hE hD _ _ ih
    exact not_solves_ofR
      (mkExecR hd hk _ u (posP hk u (EV y a b) (DV y a b) ![flipR y a, y, flipR y b])
        (fun t j => frameP (EV y a b) (DV y a b)
          (posP hk u (EV y a b) (DV y a b) ![flipR y a, y, flipR y b] t)
          (posP hk u (EV y a b) (DV y a b) ![flipR y a, y, flipR y b] t j))
        rfl (fun t => rfl))
      (fun t hg => hinv t (inEdge_of_gathered hd hk _ hg))

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3PairOut
