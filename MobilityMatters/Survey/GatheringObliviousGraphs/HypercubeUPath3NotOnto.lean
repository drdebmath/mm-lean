module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HypercubeRrSched
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone

@[expose] public section

/-!
# Hypercubes, round robin: shared helpers and the three-node path when the pair rule does not merge

Source: [Cicerone2025Gathering] Corollary 1 p.8, §3 p.4.  Moved verbatim (hub task #3355) from
`HypercubeUPath3.lean` (§1, hub task #1170), so that `path3_bad_notOnto` can be imported without
the subtasks of `cube_path3_bad`; same namespace `HypercubeUQuestion`, so `HypercubeUPath3.lean`
imports this file and keeps `cube_path3_bad`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8: the rule does not move a robot of two adjacent occupied nodes onto the other, every `Q_d` | `path3_bad_notOnto` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUQuestion

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. Shared helpers -/

/-- The words of `Q_d`. -/
abbrev W (d : ℕ) := Fin d → Bool

/-- The word `p` with the coordinate `i` flipped. -/
def flipW {d : ℕ} (p : W d) (i : Fin d) : W d := fun l => xor (p l) (decide (l = i))

/-- Flipping one coordinate twice gives the word back, `flipW (flipW p i) i = p`: the move along
an edge is its own inverse. -/
theorem flipW_flipW {d : ℕ} (p : W d) (i : Fin d) : flipW (flipW p i) i = p := by
  funext l; simp [flipW]

/-- A flip changes the word, `flipW p i ≠ p`: the robot moves to the other end of the edge, it
does not stay. -/
theorem flipW_ne {d : ℕ} (p : W d) (i : Fin d) : flipW p i ≠ p := fun h => by
  have := congrFun h i; simp [flipW] at this

/-- For a fixed word `p` the map `i ↦ flipW p i` is injective, so the `d` words `flipW p i` are
the `d` distinct neighbours of `p`. -/
theorem flipW_inj {d : ℕ} {p : W d} {a b : Fin d} (h : flipW p a = flipW p b) : a = b := by
  have := congrFun h a; by_contra hab; simp [flipW, hab] at this

/-- The frame `hframe p π` sends the unit word `e_j` to `flipW p (π j)`: in the view of a robot at
`p` the coordinate `j` names the coordinate `π j` of the cube. -/
theorem hframe_unit {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hframe p π (unitW j) = flipW p (π j) := by
  funext l; simp [hframe, unitW, flipW, Equiv.symm_apply_eq]

/-- A robot at `p` whose answer is `some j` in the frame `π` moves to the neighbour
`flipW p (π j)`: `hdest` reads the answer as a view coordinate and flips the corresponding
coordinate of the cube. -/
theorem hdest_some {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipW p (π j) := hframe_unit p π j

/-- The frame `hframe p π` is injective in the view word (a translation composed with a
coordinate permutation), so two view words naming the same node are equal. -/
theorem hframe_inj {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) {z z' : W d}
    (h : hframe p π z = hframe p π z') : z = z' := by
  funext l; have := congrFun h (π l); simpa [hframe] using this

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_none {d k : ℕ} (c : Fin k → W d) (p : W d) (π : Equiv.Perm (Fin d)) (z : W d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Shared.HviewNone.hview_none c p π z

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := Shared.HypercubeRrSched.actId k hk t

/-- The round robin `0, 1, …, k - 1`. -/
def schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := Shared.HypercubeRrSched.schedId k hk

/-- The round robin `0, 1, …, k - 1` is a schedule the axes of `hypercube_rr` admit: `sequential`
and `roundRobin` ask for `IsSequential` (one robot a round, fairly) and `RoundRobin` (a fixed
cyclic order of period `k`). -/
theorem schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (schedId k hk) :=
  Shared.HypercubeRrSched.schedId_ok k hk

/-- **An execution from a recursion**: positions that follow the rule, one robot per round in
the order `0, 1, …, k - 1`, with the adversary's frames `F`. -/
def mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → W d) (u : HRule)
    (pos : ℕ → Fin k → W d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (actId k hk t)
      (hdest (pos t (actId k hk t)) (F t (actId k hk t))
        (u.move d (hview .none (pos t) (pos t (actId k hk t)) (F t (actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := schedId k hk
  frame := F
  start := h0
  sched := schedId_ok k hk
  step_active t j hj := by
    have hj' : j = actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- A never-gathered execution refutes the rule: `hSolves` asks `Gathers` of every admitted
execution, so an execution whose every configuration has two robots on different nodes means
that the rule does not solve the instance. -/
theorem not_solves_of {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → W d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-- Adjacent words of `Q_d` differ in exactly one coordinate, so every edge of the cube is a flip:
`cubeAdj x y` gives `y = flipW x i` for the coordinate `i` in which they differ. -/
theorem adj_flip {d : ℕ} {x y : W d} (h : Models.cubeAdj x y) : ∃ i, y = flipW x i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun l => ?_⟩
  have hl := Finset.ext_iff.mp hi l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hl
  by_cases hli : l = i
  · subst hli; have := hl.2 rfl
    cases hx : x l <;> cases hy : y l <;> simp_all [flipW]
  · have := mt hl.1 hli
    simp only [ne_eq, not_not] at this
    simp [flipW, hli, this]

/-! ## Status (this file)

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 2 p.5 (last move of a gathering), rule not moving onto the other of two adjacent nodes | `path3_bad_notOnto` | PROVED |

`cube_path3_bad` (Corollary 1 p.8, on `Q_d`) is not declared here; it stays in
`HypercubeUPath3.lean` (hub task #1170), which uses `path3_bad_notOnto` for its `A ≠ some a` case.

**Proof outline of `cube_path3_bad` (in `HypercubeUPath3.lean`).**  Write the path as `flipW y a – y – flipW y b`.  Let `A` be the rule's answer for a robot
at `y` whose only other occupied node is `flipW y a`, in the frame `1`.  If `A ≠ some a`
(`path3_bad_notOnto`): three single robots; the adversary gives a robot of two adjacent occupied
nodes `p, flipW p i` the frame `swap a i` (`frameNO`), so its view is the canonical one
(`view_can`) and it does not land on the other node.  The last move of a gathering run is such a
move (every other robot already on the target), so the run is never gathered (`stepA_ng`).  If
`A = some a`, the case on the endpoint's answer goes to the subtasks `path3_bad_near` (to the
centre or the fourth corner of the square) and `path3_bad_far` (stay, or leave the square).
-/

/-! ## 1b. The rule does not move onto the other of two adjacent occupied nodes -/

/-- **The two occupied nodes as view words**, with `hπ : π j = i` (the unit word `e_j` names the node
`flipW p i` in the frame): a view word `z` names one of the adjacent nodes `p`, `flipW p i` exactly
when it is `0` or `e_j`. -/
theorem frame_pair_iff {d : ℕ} (p : W d) (π : Equiv.Perm (Fin d)) (i j : Fin d) (hπ : π j = i)
    (z : W d) : (hframe p π z = p ∨ hframe p π z = flipW p i) ↔
      ((z = fun _ => false) ∨ z = unitW j) := by
  have e1 : hframe p π z = p ↔ z = fun _ => false :=
    ⟨fun h => hframe_inj _ _ (h.trans (hframe_zero p _).symm), fun h => h ▸ hframe_zero p _⟩
  have e2 : hframe p π z = flipW p i ↔ z = unitW j := by
    have : flipW p i = hframe p π (unitW j) := by rw [hframe_unit, hπ]
    rw [this]; exact ⟨hframe_inj _ _, fun h => h ▸ rfl⟩
  rw [e1, e2]

/-- Through a frame sending `a` to `i`, a robot of two adjacent occupied nodes `p, flipW p i`
sees the canonical view (robot at `y`, other node `flipW y a`, frame `1`). -/
theorem view_can {d k : ℕ} (c : Fin k → W d) (p y : W d) (i a : Fin d)
    (π : Equiv.Perm (Fin d)) (hπ : π a = i)
    (hocc : ∀ q, (∃ r, c r = q) ↔ (q = p ∨ q = flipW p i)) :
    hview .none c p π = hview .none ![y, flipW y a] y 1 := by
  funext z
  rw [hview_none, hview_none]
  have h1 : (∃ r, c r = hframe p π z) ↔ ((z = fun _ => false) ∨ z = unitW a) := by
    rw [hocc]; exact frame_pair_iff p π i a hπ z
  have h2 : (∃ r, (![y, flipW y a] : Fin 2 → W d) r = hframe y 1 z) ↔
      ((z = fun _ => false) ∨ z = unitW a) := by
    rw [Fin.exists_fin_two]
    show (y = hframe y 1 z ∨ flipW y a = hframe y 1 z) ↔ _
    rw [@eq_comm _ y, @eq_comm _ (flipW y a)]
    exact frame_pair_iff y 1 a a rfl z
  by_cases hz : (z = fun _ => false) ∨ z = unitW a
  · rw [if_pos (h1.mpr hz), if_pos (h2.mpr hz)]
  · rw [if_neg (fun h => hz (h1.mp h)), if_neg (fun h => hz (h2.mp h))]

/-- The adversary's frame of a robot at `p`: if exactly `p` and `flipW p i` are occupied,
`swap a i`. -/
noncomputable def frameNO {d k : ℕ} (a : Fin d) (c : Fin k → W d) (p : W d) :
    Equiv.Perm (Fin d) :=
  if h : ∃ i, ∀ q, (∃ r, c r = q) ↔ (q = p ∨ q = flipW p i) then Equiv.swap a h.choose else 1

/-- **The last move of a gathering** ([Cicerone2025Gathering] Lemma 2, adjacent case): if the
rule does not answer `a` at the canonical view, one move never gathers a configuration that is
not gathered. -/
theorem stepA_ng {d k : ℕ} (u : HRule) (y : W d) (a : Fin d)
    (hA : u.move d (hview .none ![y, flipW y a] y 1) ≠ some a) (c : Fin k → W d) (r : Fin k)
    (hng : ¬ Gathered c) :
    ¬ Gathered (Function.update c r (hdest (c r) (frameNO a c (c r))
      (u.move d (hview .none c (c r) (frameNO a c (c r)))))) := by
  intro hg
  generalize hm : u.move d (hview .none c (c r) (frameNO a c (c r))) = m at hg
  have hall : ∀ r', r' ≠ r → c r' = hdest (c r) (frameNO a c (c r)) m := fun r' hr' => by
    have := hg r' r
    rwa [Function.update_of_ne hr', Function.update_self] at this
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 ≠ r := by
    by_contra h
    push_neg at h
    exact hng fun i j => by rw [h i, h j]
  cases m with
  | none =>
    apply hng
    have e : ∀ i, c i = c r := fun i => by
      by_cases hi : i = r
      · rw [hi]
      · exact hall i hi
    intro i j
    rw [e i, e j]
  | some j =>
    rw [hdest_some] at hall
    have hocc : ∀ q, (∃ r', c r' = q) ↔
        (q = c r ∨ q = flipW (c r) (frameNO a c (c r) j)) := fun q =>
      ⟨fun ⟨r', hr'⟩ => by
        by_cases h : r' = r
        · left; rw [← hr', h]
        · right; rw [← hr', hall r' h],
       fun h => h.elim (fun h => ⟨r, h.symm⟩) (fun h => ⟨r1, (hall r1 hr1).trans h.symm⟩)⟩
    have hex : ∃ i, ∀ q, (∃ r', c r' = q) ↔ (q = c r ∨ q = flipW (c r) i) :=
      ⟨_, hocc⟩
    have hπ : frameNO a c (c r) = Equiv.swap a hex.choose := by
      unfold frameNO; rw [dif_pos hex]
    have hi := hex.choose_spec
    have hi0 : hex.choose = frameNO a c (c r) j := by
      have h1 := (hi (flipW (c r) (frameNO a c (c r) j))).mp ((hocc _).mpr (Or.inr rfl))
      rcases h1 with h1 | h1
      · exact absurd h1 (flipW_ne _ _)
      · exact (flipW_inj h1).symm
    have hv : hview .none c (c r) (frameNO a c (c r)) = hview .none ![y, flipW y a] y 1 := by
      rw [hπ]; exact view_can c (c r) y hex.choose a _ (Equiv.swap_apply_left a _) hi
    rw [hv] at hm
    have hja : j ≠ a := fun h => by subst h; exact hA hm
    rw [hπ] at hi0
    have h2 := Equiv.swap_apply_eq_iff.mp hi0.symm
    rw [Equiv.swap_apply_right] at h2
    exact hja h2

/-- The run with the frames `frameNO`, one robot per round in the order `0, 1, …, k - 1`. -/
noncomputable def posNO {d k : ℕ} (hk : 1 ≤ k) (u : HRule) (a : Fin d) (st : Fin k → W d) :
    ℕ → Fin k → W d
  | 0 => st
  | t + 1 => Function.update (posNO hk u a st t) (actId k hk t)
      (hdest (posNO hk u a st t (actId k hk t))
        (frameNO a (posNO hk u a st t) (posNO hk u a st t (actId k hk t)))
        (u.move d (hview .none (posNO hk u a st t) (posNO hk u a st t (actId k hk t))
          (frameNO a (posNO hk u a st t) (posNO hk u a st t (actId k hk t))))))

/-- The run `posNO` is never gathered: by induction on the round, following `stepA_ng`; with
`mkExec` it is an execution of the rule whose every configuration is not gathered. -/
theorem posNO_ng {d k : ℕ} (hk : 1 ≤ k) (u : HRule) (y : W d) (a : Fin d)
    (hA : u.move d (hview .none ![y, flipW y a] y 1) ≠ some a) (st : Fin k → W d)
    (h0 : ¬ Gathered st) : ∀ t, ¬ Gathered (posNO hk u a st t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [posNO]
    exact stepA_ng u y a hA _ _ ih

/-- **The path is ungatherable when the rule does not move onto the other of two adjacent
occupied nodes**: three single robots on the path are never gathered. -/
theorem path3_bad_notOnto (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : W d) (a b : Fin d)
    (hA : u.move d (hview .none ![y, flipW y a] y 1) ≠ some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipW y a ∨ c j = y ∨ c j = flipW y b) ∧ (∃ j, c j = flipW y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipW y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  have hk : 1 ≤ 3 := by norm_num
  let st : Fin 3 → W d := ![flipW y a, y, flipW y b]
  refine ⟨3, hk, st, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · have h0 : ¬ Gathered st := fun h => flipW_ne y a (h 0 1)
    exact not_solves_of
      (mkExec hd hk st u (posNO hk u a st) (fun t r => frameNO a (posNO hk u a st t)
        (posNO hk u a st t r)) rfl (fun t => rfl))
      (posNO_ng hk u y a hA st h0)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUQuestion
