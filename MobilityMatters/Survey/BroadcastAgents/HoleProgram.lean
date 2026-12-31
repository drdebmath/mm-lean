module

public import MobilityMatters.Survey.BroadcastAgents.TeamShapes

@[expose] public section

/-!
# The hole program: `n - 1` agents on every graph, `n - 3` agents on bipartite graphs

[Das2026Broadcast], Observation 3.4 (`n - 1` agents, every graph) and Lemma 6.2 with
Observation 3.3 (`n - 3` agents, bipartite graphs, hence hypercubes and grids), as **one uniform
program** (`holeProgram`) of the input-team model `assembleT`.

The nodes without an agent are the **holes**.  The program has three kinds of rounds.

* **Shift** (some node holds two agents): the second agent of the pair walks along a shortest
  path of the snapshot to the nearest hole, and every agent on the path steps forward with it, so
  the agents are on distinct nodes again (`shift_injective`).
* **Meet** (the agents are on distinct nodes, and an informed and an ignorant agent are within
  two edges of the snapshot): the closest such pair meets (`meet_progress`).
* **Flip** (the agents are on distinct nodes and the closest informed–ignorant pair is three or
  four edges apart): the interior of a shortest path between the pair is made of holes; one or two
  agents step into holes at the ends of that path, so that afterwards every hole has the same
  colour in a proper 2-colouring of `G` (`flip_progress`).  In the next snapshot no path can
  have two consecutive holes, so the closest pair is within two edges and meets.

With at most one hole (`n - 1` agents) no flip is ever needed; with at most three holes on a
bipartite graph (`n - 3` agents) a flip is needed at most once per meeting.  The source's proof
of Lemma 6.2 is a case analysis over the positions of the holes; the flip is a uniform version
of its cases (2) and (3).
-/

namespace MobilityMatters.Survey.BroadcastAgents.HoleProgram

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core

/-! ## Shortest paths in a connected snapshot -/

/-- A step from `v` towards `t`: a neighbour of `v` strictly closer to `t`, or `v` itself. -/
noncomputable def toward {n : ℕ} (H : SimpleGraph (Fin n)) (t v : Fin n) : Fin n := by
  classical
  exact if h : ∃ w, H.Adj v w ∧ H.dist w t < H.dist v t then h.choose else v

/-- The node `i` steps along the path from `v` towards `t`. -/
noncomputable def pathPt {n : ℕ} (H : SimpleGraph (Fin n)) (t v : Fin n) (i : ℕ) : Fin n :=
  (toward H t)^[i] v

theorem toward_spec {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) {t v : Fin n}
    (hv : v ≠ t) : H.Adj v (toward H t v) ∧ H.dist (toward H t v) t + 1 = H.dist v t := by
  classical
  have hw := exists_closer hH hv
  have hdef : toward H t v = hw.choose := by unfold toward; rw [dite_eq_left hw]
  rw [hdef]
  refine ⟨hw.choose_spec.1, ?_⟩
  have h1 := hw.choose_spec.2
  have h2 : H.dist v t ≤ H.dist v hw.choose + H.dist hw.choose t := hH.dist_triangle
  have h3 : H.dist v hw.choose = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw.choose_spec.1
  omega

theorem pathPt_zero {n : ℕ} (H : SimpleGraph (Fin n)) (t v : Fin n) : pathPt H t v 0 = v := rfl

theorem pathPt_succ {n : ℕ} (H : SimpleGraph (Fin n)) (t v : Fin n) (i : ℕ) :
    pathPt H t v (i + 1) = toward H t (pathPt H t v i) :=
  Function.iterate_succ_apply' _ _ _

/-- Along the path the distance to `t` drops by one per step. -/
theorem pathPt_dist {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) (t v : Fin n) :
    ∀ i, i ≤ H.dist v t → H.dist (pathPt H t v i) t + i = H.dist v t
  | 0, _ => by simp [pathPt_zero]
  | i + 1, hi => by
    have ih := pathPt_dist hH t v i (by omega)
    have hne : pathPt H t v i ≠ t := by
      intro h; rw [h, SimpleGraph.dist_self] at ih; omega
    rw [pathPt_succ]
    have := (toward_spec hH hne).2
    omega

/-- Consecutive nodes of the path are adjacent. -/
theorem pathPt_adj {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) (t v : Fin n) (i : ℕ)
    (hi : i < H.dist v t) : H.Adj (pathPt H t v i) (pathPt H t v (i + 1)) := by
  have h := pathPt_dist hH t v i hi.le
  have hne : pathPt H t v i ≠ t := by
    intro he; rw [he, SimpleGraph.dist_self] at h; omega
  rw [pathPt_succ]
  exact (toward_spec hH hne).1

/-- The path ends at `t`. -/
theorem pathPt_end {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) (t v : Fin n) :
    pathPt H t v (H.dist v t) = t := by
  have h := pathPt_dist hH t v (H.dist v t) le_rfl
  exact (hH.dist_eq_zero_iff).mp (by omega)

/-- The node `i` steps along the path is at most `i` from its start. -/
theorem pathPt_dist_start {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) (t v : Fin n) :
    ∀ i, i ≤ H.dist v t → H.dist v (pathPt H t v i) ≤ i
  | 0, _ => by simp [pathPt_zero]
  | i + 1, hi => by
    have ih := pathPt_dist_start hH t v i (by omega)
    have hadj := pathPt_adj hH t v i (by omega)
    have h1 : H.dist (pathPt H t v i) (pathPt H t v (i + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have := hH.dist_triangle (u := v) (v := pathPt H t v i) (w := pathPt H t v (i + 1))
    omega

/-- The nodes of the path are distinct. -/
theorem pathPt_inj {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected) (t v : Fin n) {i j : ℕ}
    (hi : i ≤ H.dist v t) (hj : j ≤ H.dist v t) (h : pathPt H t v i = pathPt H t v j) : i = j := by
  have h1 := pathPt_dist hH t v i hi
  have h2 := pathPt_dist hH t v j hj
  rw [h] at h1
  omega

/-! ## A least element -/

theorem exists_argmin {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have hm : ∃ m, ∃ a, P a ∧ f a = m := by obtain ⟨a, ha⟩ := h; exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hm
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hm ⟨b, hb, rfl⟩

/-- A least element of `f` among the elements with `P`. -/
noncomputable def argminOf {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) : α :=
  (exists_argmin P f h).choose

theorem argminOf_spec {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    P (argminOf P f h) ∧ ∀ b, P b → f (argminOf P f h) ≤ f b :=
  (exists_argmin P f h).choose_spec


/-! ## Holes, and the bound on their number -/

/-- A **hole**: a node with no agent. -/
def IsHole {n k : ℕ} (pos : Fin k → Fin n) (v : Fin n) : Prop := ∀ j, pos j ≠ v

/-- At most `h` holes. -/
def HoleBound {n k : ℕ} (pos : Fin k → Fin n) (h : ℕ) : Prop :=
  ∀ T : Finset (Fin n), (∀ v ∈ T, IsHole pos v) → T.card ≤ h

/-- Agents on distinct nodes leave `n - k` holes. -/
theorem holeBound_of_inj {n k h : ℕ} {pos : Fin k → Fin n} (hinj : Function.Injective pos)
    (hk : n ≤ k + h) : HoleBound pos h := by
  classical
  intro T hT
  have hdisj : Disjoint T (Finset.univ.image pos) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hv'
    exact hT v hv j hj
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 : (T ∪ Finset.univ.image pos).card ≤ n := by
    simpa using Finset.card_le_univ (T ∪ Finset.univ.image pos)
  have h3 : (Finset.univ.image pos).card = k := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  omega

theorem two_holes_false {n k : ℕ} {pos : Fin k → Fin n} (hb : HoleBound pos 1) {a b : Fin n}
    (ha : IsHole pos a) (hbh : IsHole pos b) (hab : a ≠ b) : False := by
  classical
  have := hb {a, b} (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
  rw [Finset.card_insert_of_notMem (by simpa using hab)] at this
  simp at this

theorem four_holes_false {n k : ℕ} {pos : Fin k → Fin n} (hb : HoleBound pos 3) {a b c d : Fin n}
    (ha : IsHole pos a) (hbh : IsHole pos b) (hc : IsHole pos c) (hd : IsHole pos d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  classical
  have := hb {a, b, c, d} (by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simpa using hcd)] at this
  simp at this

/-! ## The program -/

/-- The colouring the program uses: a proper 2-colouring of `G` when there is one. -/
noncomputable def colourOf {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → Bool := by
  classical
  exact if h : ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v then h.choose else fun _ => false

theorem colourOf_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ u v, G.Adj u v → colourOf G u ≠ colourOf G v := by
  classical
  have hdef : colourOf G = h.choose := by unfold colourOf; rw [dite_eq_left h]
  rw [hdef]
  exact h.choose_spec

/-- The nearest hole to `d` in the snapshot. -/
noncomputable def nearestHole {n k : ℕ} (H : SimpleGraph (Fin n)) (pos : Fin k → Fin n)
    (d : Fin n) (he : ∃ e, IsHole pos e) : Fin n :=
  argminOf (IsHole pos) (fun e => H.dist d e) he

/-- **Shift**: the agents `a ≠ b` share the node `d`; `b` and every agent on a shortest path
from `d` to the nearest hole step forward along the path. -/
noncomputable def shiftTarget {n k : ℕ} (H : SimpleGraph (Fin n)) (pos : Fin k → Fin n)
    (a b : Fin k) (i : Fin k) : Fin n := by
  classical
  exact if he : ∃ e, IsHole pos e then
      if (∃ m < H.dist (pos a) (nearestHole H pos (pos a) he),
            pathPt H (nearestHole H pos (pos a) he) (pos a) m = pos i) ∧
          (pos i ≠ pos a ∨ i = b)
        then toward H (nearestHole H pos (pos a) he) (pos i) else pos i
    else pos i

/-- **Meet or flip**, for the closest pair of an informed agent `x` and an ignorant agent `y`
at distance `D` (the path `r` from `x` to `y`). -/
noncomputable def meetTarget {n k : ℕ} (c : Fin n → Bool) (H : SimpleGraph (Fin n))
    (pos : Fin k → Fin n) (x y : Fin k) (i : Fin k) : Fin n := by
  classical
  exact
    if H.dist (pos x) (pos y) ≤ 1 then (if i = y then pos x else pos i)
    else if H.dist (pos x) (pos y) = 2 then
      (if i = x ∨ i = y then pathPt H (pos y) (pos x) 1 else pos i)
    else if H.dist (pos x) (pos y) = 3 then
      (if ∃ q, IsHole pos q ∧ q ≠ pathPt H (pos y) (pos x) 1 ∧
            q ≠ pathPt H (pos y) (pos x) 2 ∧ c q = c (pathPt H (pos y) (pos x) 1)
        then (if i = y then pathPt H (pos y) (pos x) 2 else pos i)
        else (if i = x then pathPt H (pos y) (pos x) 1 else pos i))
    else
      (if i = x then pathPt H (pos y) (pos x) 1
       else if i = y then pathPt H (pos y) (pos x) (H.dist (pos x) (pos y) - 1) else pos i)

/-- The closest informed–ignorant pair of the snapshot. -/
noncomputable def closestPair {n k : ℕ} (H : SimpleGraph (Fin n)) (pos : Fin k → Fin n)
    (inf : Fin k → Prop) (hp : ∃ p : Fin k × Fin k, inf p.1 ∧ ¬ inf p.2) : Fin k × Fin k :=
  argminOf (fun p : Fin k × Fin k => inf p.1 ∧ ¬ inf p.2) (fun p => H.dist (pos p.1) (pos p.2)) hp

/-- The step of `holeProgram`. -/
noncomputable def holeStep (n k : ℕ) (G : SimpleGraph (Fin n)) (o : Obs n k)
    (_past : List (Obs n k)) (i : Fin k) : Fin n := by
  classical
  exact
    if hdup : ∃ p : Fin k × Fin k, p.1 ≠ p.2 ∧ o.pos p.1 = o.pos p.2 then
      shiftTarget o.snap o.pos hdup.choose.1 hdup.choose.2 i
    else if hp : ∃ p : Fin k × Fin k, o.informed p.1 ∧ ¬ o.informed p.2 then
      meetTarget (colourOf G) o.snap o.pos (closestPair o.snap o.pos o.informed hp).1
        (closestPair o.snap o.pos o.informed hp).2 i
    else o.pos i

/-- **The program `holeProgram`.** -/
noncomputable def holeProgram : BUniformProgram := ⟨holeStep⟩

/-- `holeProgram` run by a team of `m ≥ 2` agents. -/
@[reducible] noncomputable def holeAlg (m : ℕ) (hm : 2 ≤ m) : BAlgorithm where
  agents := m
  two_le := hm
  step := fun n G o h i => holeStep n m G o h i

theorem holeProgram_run (k : ℕ) :
    holeProgram.runAlgorithm k = holeAlg (max 2 k) (Nat.le_max_left 2 k) := rfl

/-- The positions after the moves to the targets `tgt`. -/
noncomputable def newPos {n k : ℕ} (H : SimpleGraph (Fin n)) (pos : Fin k → Fin n)
    (tgt : Fin k → Fin n) (i : Fin k) : Fin n :=
  moveTo H (pos i) (tgt i)


/-! ## Shift rounds -/

/-- A mover moves to its target, the others stay. -/
theorem newPos_of_adj {n k : ℕ} {H : SimpleGraph (Fin n)} {pos tgt : Fin k → Fin n} {i : Fin k}
    (h : H.Adj (pos i) (tgt i)) : newPos H pos tgt i = tgt i := moveTo_of_adj h

theorem newPos_of_eq {n k : ℕ} {H : SimpleGraph (Fin n)} {pos tgt : Fin k → Fin n} {i : Fin k}
    (h : tgt i = pos i) : newPos H pos tgt i = pos i := by
  unfold newPos; rw [h, moveTo_self]

/-- **A shift round puts the agents on distinct nodes again.** -/
theorem shift_injective {n k : ℕ} {H : SimpleGraph (Fin n)} (hH : H.Connected)
    {pos : Fin k → Fin n} {a b : Fin k} (hab : a ≠ b) (hpos : pos a = pos b)
    (huniq : ∀ i j, i ≠ j → pos i = pos j → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (he : ∃ e, IsHole pos e) :
    Function.Injective (newPos H pos (shiftTarget H pos a b)) := by
  classical
  have heH : IsHole pos (nearestHole H pos (pos a) he) := (argminOf_spec _ _ he).1
  set e := nearestHole H pos (pos a) he with he_def
  set d := pos a with hd
  set L := H.dist d e with hL_def
  have hde : d ≠ e := heH a
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exact absurd ((hH.dist_eq_zero_iff).mp h) hde
    · exact h
  let Mv : Fin k → Prop := fun i => (∃ m < L, pathPt H e d m = pos i) ∧ (pos i ≠ d ∨ i = b)
  have htgt : ∀ i, shiftTarget H pos a b i = if Mv i then toward H e (pos i) else pos i := by
    intro i
    unfold shiftTarget
    rw [dite_eq_left he]
  have hmove : ∀ i, Mv i → ∃ m < L, pos i = pathPt H e d m ∧
      newPos H pos (shiftTarget H pos a b) i = pathPt H e d (m + 1) := by
    intro i hi
    obtain ⟨⟨m, hm, hq⟩, -⟩ := id hi
    refine ⟨m, hm, hq.symm, ?_⟩
    have ht : shiftTarget H pos a b i = pathPt H e d (m + 1) := by
      rw [htgt, ite_eq_left hi, ← hq, pathPt_succ]
    rw [newPos_of_adj (by rw [ht, ← hq]; exact pathPt_adj hH e d m hm), ht]
  have hstay : ∀ i, ¬ Mv i → newPos H pos (shiftTarget H pos a b) i = pos i := by
    intro i hi
    exact newPos_of_eq (by rw [htgt, ite_eq_right hi])
  have hbM : Mv b := ⟨⟨0, hL, by rw [pathPt_zero, hpos]⟩, Or.inr rfl⟩
  have haM : ¬ Mv a := by
    rintro ⟨-, h | h⟩
    · exact h rfl
    · exact hab h
  -- a moved agent never lands on a staying agent
  have hms : ∀ i j, Mv i → ¬ Mv j →
      newPos H pos (shiftTarget H pos a b) i ≠ newPos H pos (shiftTarget H pos a b) j := by
    intro i j hi hj heq
    obtain ⟨m, hm, -, hni⟩ := hmove i hi
    rw [hni, hstay j hj] at heq
    rcases Nat.lt_or_ge (m + 1) L with hlt | hge
    · apply hj
      refine ⟨⟨m + 1, hlt, heq⟩, Or.inl ?_⟩
      intro h0
      rw [← heq] at h0
      have := pathPt_inj hH e d (i := m + 1) (j := 0) (by omega) (by omega)
        (by rw [h0, pathPt_zero])
      omega
    · have hmL : m + 1 = L := by omega
      rw [hmL, hL_def, pathPt_end hH] at heq
      exact heH j heq.symm
  intro i j hij
  by_contra hne
  by_cases hi : Mv i <;> by_cases hj : Mv j
  · obtain ⟨m1, hm1, hp1, hn1⟩ := hmove i hi
    obtain ⟨m2, hm2, hp2, hn2⟩ := hmove j hj
    rw [hn1, hn2] at hij
    have := pathPt_inj hH e d (by omega) (by omega) hij
    have hpp : pos i = pos j := by rw [hp1, hp2]; congr 1; omega
    rcases huniq i j hne hpp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact haM hi
    · exact haM hj
  · exact hms i j hi hj hij
  · exact hms j i hj hi hij.symm
  · rw [hstay i hi, hstay j hj] at hij
    rcases huniq i j hne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hj hbM
    · exact hi hbM


/-! ## Meet and flip rounds -/

theorem bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

section MeetFlip

variable {n k : ℕ} {H : SimpleGraph (Fin n)} {pos : Fin k → Fin n} {inf : Fin k → Prop}
  {x y : Fin k}

/-- The closest pair: no informed–ignorant pair is closer. -/
def Closest (H : SimpleGraph (Fin n)) (pos : Fin k → Fin n) (inf : Fin k → Prop) (x y : Fin k) :
    Prop :=
  inf x ∧ ¬ inf y ∧ ∀ x' y', inf x' → ¬ inf y' → H.dist (pos x) (pos y) ≤ H.dist (pos x') (pos y')

/-- **The interior of a shortest path between the closest pair is made of holes.** -/
theorem interior_hole (hH : H.Connected) (hcl : Closest H pos inf x y) {i : ℕ} (hi0 : 0 < i)
    (hiD : i < H.dist (pos x) (pos y)) : IsHole pos (pathPt H (pos y) (pos x) i) := by
  obtain ⟨hx, hy, hmin⟩ := hcl
  intro j hj
  by_cases hinf : inf j
  · have h1 := hmin j y hinf hy
    have h2 := pathPt_dist hH (pos y) (pos x) i hiD.le
    rw [← hj] at h2; omega
  · have h1 := hmin x j hx hinf
    have h2 := pathPt_dist_start hH (pos y) (pos x) i hiD.le
    rw [← hj] at h2; omega

theorem closest_dist_pos (hH : H.Connected) (hinj : Function.Injective pos)
    (hcl : Closest H pos inf x y) : 0 < H.dist (pos x) (pos y) := by
  have hxy : x ≠ y := by rintro rfl; exact hcl.2.1 hcl.1
  rcases Nat.eq_zero_or_pos (H.dist (pos x) (pos y)) with h | h
  · exact absurd (hinj ((hH.dist_eq_zero_iff).mp h)) hxy
  · exact h

/-- The node `i` of the path is adjacent to the end when it is one step before it. -/
theorem pathPt_adj_end (hH : H.Connected) {i : ℕ} (hi : i + 1 = H.dist (pos x) (pos y)) :
    H.Adj (pathPt H (pos y) (pos x) i) (pos y) := by
  have h := pathPt_dist hH (pos y) (pos x) i (by omega)
  exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)

/-- With all holes of one colour, or with at most one hole, the closest pair is within two
edges. -/
theorem closest_le_two (hH : H.Connected) (hcl : Closest H pos inf x y)
    (h : (∃ c : Fin n → Bool, (∀ u v, H.Adj u v → c u ≠ c v) ∧
        ∃ col, ∀ v, IsHole pos v → c v = col) ∨ HoleBound pos 1) :
    H.dist (pos x) (pos y) ≤ 2 := by
  by_contra hD
  push Not at hD
  have h1 := interior_hole hH hcl (i := 1) (by omega) (by omega)
  have h2 := interior_hole hH hcl (i := 2) (by omega) (by omega)
  have hadj := pathPt_adj hH (pos y) (pos x) 1 (by omega)
  rcases h with ⟨c, hc, col, hcol⟩ | hb
  · exact hc _ _ hadj (by rw [hcol _ h1, hcol _ h2])
  · exact two_holes_false hb h1 h2 hadj.ne

/-- **A meet round**: the closest pair, within two edges, ends on one node, and no other two
agents share a node. -/
theorem meet_progress (hH : H.Connected) (hinj : Function.Injective pos)
    (hcl : Closest H pos inf x y) (hD : H.dist (pos x) (pos y) ≤ 2) (c : Fin n → Bool) :
    newPos H pos (meetTarget c H pos x y) y = newPos H pos (meetTarget c H pos x y) x ∧
      ∀ i j, i ≠ j → newPos H pos (meetTarget c H pos x y) i =
        newPos H pos (meetTarget c H pos x y) j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  classical
  have hxy : x ≠ y := by rintro rfl; exact hcl.2.1 hcl.1
  have hD0 := closest_dist_pos hH hinj hcl
  rcases (show H.dist (pos x) (pos y) = 1 ∨ H.dist (pos x) (pos y) = 2 by omega) with h1 | h2
  · have hadj : H.Adj (pos x) (pos y) := SimpleGraph.dist_eq_one_iff_adj.mp h1
    have ht : ∀ i, meetTarget c H pos x y i = if i = y then pos x else pos i := by
      intro i; unfold meetTarget; rw [ite_eq_left (by omega)]
    have hpy : newPos H pos (meetTarget c H pos x y) y = pos x :=
      by rw [newPos_of_adj (by rw [ht, ite_eq_left rfl]; exact hadj.symm), ht, ite_eq_left rfl]
    have hpo : ∀ i, i ≠ y → newPos H pos (meetTarget c H pos x y) i = pos i :=
      fun i hi => newPos_of_eq (by rw [ht, ite_eq_right hi])
    refine ⟨by rw [hpy, hpo x hxy], fun i j hij heq => ?_⟩
    by_cases hi : i = y <;> by_cases hj : j = y
    · exact absurd (hi.trans hj.symm) hij
    · subst hi; rw [hpy, hpo j hj] at heq; exact Or.inr ⟨rfl, hinj heq.symm ▸ rfl⟩
    · subst hj; rw [hpy, hpo i hi] at heq; exact Or.inl ⟨hinj heq, rfl⟩
    · rw [hpo i hi, hpo j hj] at heq; exact absurd (hinj heq) hij
  · have hr1 := interior_hole hH hcl (i := 1) (by omega) (by omega)
    have hadj0 : H.Adj (pos x) (pathPt H (pos y) (pos x) 1) := by
      have := pathPt_adj hH (pos y) (pos x) 0 (by omega)
      rwa [pathPt_zero] at this
    have hadj1 : H.Adj (pathPt H (pos y) (pos x) 1) (pos y) := pathPt_adj_end hH (by omega)
    have ht : ∀ i, meetTarget c H pos x y i =
        if i = x ∨ i = y then pathPt H (pos y) (pos x) 1 else pos i := by
      intro i; unfold meetTarget; rw [ite_eq_right (by omega), ite_eq_left h2]
    have hpx : newPos H pos (meetTarget c H pos x y) x = pathPt H (pos y) (pos x) 1 := by
      rw [newPos_of_adj (by rw [ht, ite_eq_left (Or.inl rfl)]; exact hadj0), ht, ite_eq_left (Or.inl rfl)]
    have hpy : newPos H pos (meetTarget c H pos x y) y = pathPt H (pos y) (pos x) 1 := by
      rw [newPos_of_adj (by rw [ht, ite_eq_left (Or.inr rfl)]; exact hadj1.symm), ht,
        ite_eq_left (Or.inr rfl)]
    have hpo : ∀ i, i ≠ x → i ≠ y → newPos H pos (meetTarget c H pos x y) i = pos i :=
      fun i hix hiy => newPos_of_eq (by rw [ht, ite_eq_right (by tauto)])
    refine ⟨by rw [hpx, hpy], fun i j hij heq => ?_⟩
    have hxy' : ∀ z, z = x ∨ z = y → newPos H pos (meetTarget c H pos x y) z =
        pathPt H (pos y) (pos x) 1 := by
      rintro z (rfl | rfl)
      · exact hpx
      · exact hpy
    by_cases hi : i = x ∨ i = y <;> by_cases hj : j = x ∨ j = y
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hij
    · push Not at hj
      rw [hxy' i hi, hpo j hj.1 hj.2] at heq
      exact absurd heq.symm (hr1 j)
    · push Not at hi
      rw [hxy' j hj, hpo i hi.1 hi.2] at heq
      exact absurd heq (hr1 i)
    · push Not at hi hj
      rw [hpo i hi.1 hi.2, hpo j hj.1 hj.2] at heq
      exact absurd (hinj heq) hij

/-- After the moves, a hole is a vacated node or an old hole that no agent entered. -/
theorem newHole_cases {tgt : Fin k → Fin n} {v : Fin n}
    (hv : IsHole (newPos H pos tgt) v) :
    (∃ j, pos j = v ∧ newPos H pos tgt j ≠ pos j) ∨ IsHole pos v := by
  by_cases h : ∃ j, pos j = v
  · obtain ⟨j, hj⟩ := h
    left
    refine ⟨j, hj, fun heq => hv j (heq.trans hj)⟩
  · right
    intro j hj
    exact h ⟨j, hj⟩

/-- **A flip round**: when the closest pair is three or more edges apart, at most three holes
and a proper 2-colouring of the snapshot, one or two agents step into holes; afterwards the
agents are on distinct nodes and every hole has the same colour. -/
theorem flip_progress (hH : H.Connected) (hinj : Function.Injective pos)
    (hcl : Closest H pos inf x y) (hD : 3 ≤ H.dist (pos x) (pos y)) (hb : HoleBound pos 3)
    {c : Fin n → Bool} (hc : ∀ u v, H.Adj u v → c u ≠ c v) :
    Function.Injective (newPos H pos (meetTarget c H pos x y)) ∧
      ∃ col, ∀ v, IsHole (newPos H pos (meetTarget c H pos x y)) v → c v = col := by
  classical
  have hxy : x ≠ y := by rintro rfl; exact hcl.2.1 hcl.1
  set D := H.dist (pos x) (pos y) with hD_def
  set r := pathPt H (pos y) (pos x) with hr_def
  have hr1 : IsHole pos (r 1) := interior_hole hH hcl (by omega) (by omega)
  have hr2 : IsHole pos (r 2) := interior_hole hH hcl (by omega) (by omega)
  have hadj0 : H.Adj (pos x) (r 1) := by
    have := pathPt_adj hH (pos y) (pos x) 0 (by omega)
    rwa [pathPt_zero] at this
  have hadj12 : H.Adj (r 1) (r 2) := pathPt_adj hH (pos y) (pos x) 1 (by omega)
  have hrinj : ∀ i j, i ≤ D → j ≤ D → r i = r j → i = j :=
    fun i j hi hj h => pathPt_inj hH (pos y) (pos x) hi hj h
  have hc01 := hc _ _ hadj0
  have hc12 := hc _ _ hadj12
  -- moving agents: the agents that stay keep their node
  have hstay : ∀ i, meetTarget c H pos x y i = pos i →
      newPos H pos (meetTarget c H pos x y) i = pos i := fun i h => newPos_of_eq h
  rcases (show D = 3 ∨ D = 4 ∨ 5 ≤ D by omega) with h3 | h4 | h5
  · have hadj2 : H.Adj (r 2) (pos y) := pathPt_adj_end hH (by omega)
    have hc2y := hc _ _ hadj2
    by_cases hQ : ∃ q, IsHole pos q ∧ q ≠ r 1 ∧ q ≠ r 2 ∧ c q = c (r 1)
    · have ht : ∀ i, meetTarget c H pos x y i = if i = y then r 2 else pos i := by
        intro i; unfold meetTarget
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3, ite_eq_left hQ]
      have hpy : newPos H pos (meetTarget c H pos x y) y = r 2 := by
        rw [newPos_of_adj (by rw [ht, ite_eq_left rfl]; exact hadj2.symm), ht, ite_eq_left rfl]
      have hpo : ∀ i, i ≠ y → newPos H pos (meetTarget c H pos x y) i = pos i :=
        fun i hi => hstay i (by rw [ht, ite_eq_right hi])
      refine ⟨fun i j heq => ?_, c (r 1), fun v hv => ?_⟩
      · by_contra hij
        by_cases hi : i = y <;> by_cases hj : j = y
        · exact hij (hi.trans hj.symm)
        · subst hi; rw [hpy, hpo j hj] at heq; exact hr2 j heq.symm
        · subst hj; rw [hpy, hpo i hi] at heq; exact hr2 i heq
        · rw [hpo i hi, hpo j hj] at heq; exact hij (hinj heq)
      · rcases newHole_cases hv with ⟨j, hj, hmv⟩ | hold
        · have hjy : j = y := by
            by_contra hjy; exact hmv (hpo j hjy)
          subst hjy
          rw [← hj]
          exact bool_eq_of_ne_ne (fun h => hc2y h.symm) (fun h => hc12 h)
        · have hv2 : v ≠ r 2 := fun h => hv y (by rw [hpy, h])
          by_cases hv1 : v = r 1
          · rw [hv1]
          · obtain ⟨q, hq, hq1, hq2, hqc⟩ := hQ
            by_cases hvq : v = q
            · rw [hvq, hqc]
            · exact (four_holes_false hb hr1 hr2 hq hold (fun h => hadj12.ne h)
                (fun h => hq1 h.symm) (fun h => hv1 h.symm) (fun h => hq2 h.symm)
                (fun h => hv2 h.symm) (fun h => hvq h.symm)).elim
    · have ht : ∀ i, meetTarget c H pos x y i = if i = x then r 1 else pos i := by
        intro i; unfold meetTarget
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3, ite_eq_right hQ]
      have hpx : newPos H pos (meetTarget c H pos x y) x = r 1 := by
        rw [newPos_of_adj (by rw [ht, ite_eq_left rfl]; exact hadj0), ht, ite_eq_left rfl]
      have hpo : ∀ i, i ≠ x → newPos H pos (meetTarget c H pos x y) i = pos i :=
        fun i hi => hstay i (by rw [ht, ite_eq_right hi])
      refine ⟨fun i j heq => ?_, c (r 2), fun v hv => ?_⟩
      · by_contra hij
        by_cases hi : i = x <;> by_cases hj : j = x
        · exact hij (hi.trans hj.symm)
        · subst hi; rw [hpx, hpo j hj] at heq; exact hr1 j heq.symm
        · subst hj; rw [hpx, hpo i hi] at heq; exact hr1 i heq
        · rw [hpo i hi, hpo j hj] at heq; exact hij (hinj heq)
      · rcases newHole_cases hv with ⟨j, hj, hmv⟩ | hold
        · have hjx : j = x := by
            by_contra hjx; exact hmv (hpo j hjx)
          subst hjx
          rw [← hj]
          exact bool_eq_of_ne_ne hc01 (fun h => hc12 h.symm)
        · have hv1 : v ≠ r 1 := fun h => hv x (by rw [hpx, h])
          by_cases hv2 : v = r 2
          · rw [hv2]
          · have hnc : c v ≠ c (r 1) := fun h => hQ ⟨v, hold, hv1, hv2, h⟩
            exact bool_eq_of_ne_ne hnc (fun h => hc12 h.symm)
  · have hr3 : IsHole pos (r 3) := interior_hole hH hcl (by omega) (by omega)
    have hadj23 : H.Adj (r 2) (r 3) := pathPt_adj hH (pos y) (pos x) 2 (by omega)
    have hadj3 : H.Adj (r 3) (pos y) := pathPt_adj_end hH (by omega)
    have hc23 := hc _ _ hadj23
    have hc3y := hc _ _ hadj3
    have h13 : r 1 ≠ r 3 := fun h => by have := hrinj 1 3 (by omega) (by omega) h; omega
    have ht : ∀ i, meetTarget c H pos x y i =
        if i = x then r 1 else if i = y then r 3 else pos i := by
      intro i; unfold meetTarget
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [show H.dist (pos x) (pos y) - 1 = 3 by omega]
    have hpx : newPos H pos (meetTarget c H pos x y) x = r 1 := by
      rw [newPos_of_adj (by rw [ht, ite_eq_left rfl]; exact hadj0), ht, ite_eq_left rfl]
    have hpy : newPos H pos (meetTarget c H pos x y) y = r 3 := by
      rw [newPos_of_adj (by rw [ht, ite_eq_right (Ne.symm hxy), ite_eq_left rfl]; exact hadj3.symm),
        ht, ite_eq_right (Ne.symm hxy), ite_eq_left rfl]
    have hpo : ∀ i, i ≠ x → i ≠ y → newPos H pos (meetTarget c H pos x y) i = pos i :=
      fun i hix hiy => hstay i (by rw [ht, ite_eq_right hix, ite_eq_right hiy])
    have hval : ∀ i, (i = x ∧ newPos H pos (meetTarget c H pos x y) i = r 1) ∨
        (i = y ∧ newPos H pos (meetTarget c H pos x y) i = r 3) ∨
        (i ≠ x ∧ i ≠ y ∧ newPos H pos (meetTarget c H pos x y) i = pos i) := by
      intro i
      by_cases hix : i = x
      · subst hix; exact Or.inl ⟨rfl, hpx⟩
      · by_cases hiy : i = y
        · subst hiy; exact Or.inr (Or.inl ⟨rfl, hpy⟩)
        · exact Or.inr (Or.inr ⟨hix, hiy, hpo i hix hiy⟩)
    refine ⟨fun i j heq => ?_, c (r 2), fun v hv => ?_⟩
    · by_contra hij
      rcases hval i with ⟨hix, hi⟩ | ⟨hiy, hi⟩ | ⟨hix, hiy, hi⟩ <;>
        rcases hval j with ⟨hjx, hj⟩ | ⟨hjy, hj⟩ | ⟨hjx, hjy, hj⟩ <;>
        rw [hi, hj] at heq
      all_goals first
        | exact hij (hix.trans hjx.symm)
        | exact hij (hiy.trans hjy.symm)
        | exact h13 heq
        | exact h13 heq.symm
        | exact hr1 _ heq.symm
        | exact hr1 _ heq
        | exact hr3 _ heq.symm
        | exact hr3 _ heq
        | exact hij (hinj heq)
    · rcases newHole_cases hv with ⟨j, hj, hmv⟩ | hold
      · rcases hval j with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, hj'⟩
        · rw [← hj]; exact bool_eq_of_ne_ne hc01 (fun h => hc12 h.symm)
        · rw [← hj]; exact bool_eq_of_ne_ne (fun h => hc3y h.symm) hc23
        · exact absurd hj' hmv
      · have hv1 : v ≠ r 1 := fun h => hv x (by rw [hpx, h])
        have hv3 : v ≠ r 3 := fun h => hv y (by rw [hpy, h])
        by_cases hv2 : v = r 2
        · rw [hv2]
        · exact (four_holes_false hb hr1 hr2 hr3 hold (fun h => hadj12.ne h) h13
            (fun h => hv1 h.symm) (fun h => hadj23.ne h) (fun h => hv2 h.symm)
            (fun h => hv3 h.symm)).elim
  · have hr3 : IsHole pos (r 3) := interior_hole hH hcl (by omega) (by omega)
    have hr4 : IsHole pos (r 4) := interior_hole hH hcl (by omega) (by omega)
    have hne : ∀ i j, i ≤ 4 → j ≤ 4 → i ≠ j → r i ≠ r j :=
      fun i j hi hj hij h => hij (hrinj i j (by omega) (by omega) h)
    exact (four_holes_false hb hr1 hr2 hr3 hr4 (hne 1 2 (by omega) (by omega) (by omega))
      (hne 1 3 (by omega) (by omega) (by omega)) (hne 1 4 (by omega) (by omega) (by omega))
      (hne 2 3 (by omega) (by omega) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
      (hne 3 4 (by omega) (by omega) (by omega))).elim

end MeetFlip


/-! ## The rounds of `holeAlg` -/

/-- At most one pair of agents shares a node. -/
def OnePair {n k : ℕ} (pos : Fin k → Fin n) : Prop :=
  ∀ i j i' j', i ≠ j → pos i = pos j → i' ≠ j' → pos i' = pos j' →
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)

theorem onePair_of_inj {n k : ℕ} {pos : Fin k → Fin n} (h : Function.Injective pos) :
    OnePair pos := fun _ _ _ _ hij heq => absurd (h heq) hij

/-- The number of ignorant agents. -/
noncomputable def ign {n k : ℕ} (s : BState n k) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => ¬ s.informed i).card

theorem ign_le {n k : ℕ} {s s' : BState n k} (h : ∀ i, s.informed i → s'.informed i) :
    ign s' ≤ ign s := by
  classical
  unfold ign
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hi h' => hi (h i h')

theorem ign_lt {n k : ℕ} {s s' : BState n k} (h : ∀ i, s.informed i → s'.informed i)
    {y : Fin k} (hy : ¬ s.informed y) (hy' : s'.informed y) : ign s' < ign s := by
  classical
  unfold ign
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun i => ?_) |>.mpr ⟨y, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hi h' => hi (h i h')
  · simpa using hy
  · simpa using hy'

theorem broadcast_of_ign {n k : ℕ} {s : BState n k} (h : ign s = 0) : Broadcast s := by
  classical
  intro i
  by_contra hi
  unfold ign at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h (Finset.mem_univ i) hi

variable {m : ℕ} (hm : 2 ≤ m) {n : ℕ}

theorem next_pos_eq (G H : SimpleGraph (Fin n)) (s : BState n m) :
    (s.next (holeAlg m hm) G H).pos =
      newPos H s.pos (holeStep n m G ⟨H, s.pos, s.informed⟩ s.hist) := rfl

/-- **The shift round of `holeAlg`.** -/
theorem hole_shift (G : SimpleGraph (Fin n)) {H : SimpleGraph (Fin n)} (hH : H.Connected)
    (s : BState n m) (hmn : m ≤ n) (hni : ¬ Function.Injective s.pos) (hop : OnePair s.pos) :
    Function.Injective (s.next (holeAlg m hm) G H).pos := by
  classical
  have hdup : ∃ p : Fin m × Fin m, p.1 ≠ p.2 ∧ s.pos p.1 = s.pos p.2 := by
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    exact ⟨(a, b), hne, hab⟩
  have hstep : holeStep n m G ⟨H, s.pos, s.informed⟩ s.hist =
      shiftTarget H s.pos hdup.choose.1 hdup.choose.2 := by
    funext i; unfold holeStep; dsimp only; rw [dite_eq_left hdup]
  rw [next_pos_eq, hstep]
  obtain ⟨hne, heq⟩ := hdup.choose_spec
  refine shift_injective hH hne heq (fun i j hij hpij => ?_) ?_
  · rcases hop _ _ i j hne heq hij hpij with h | h
    · exact Or.inl h
    · exact Or.inr h
  · by_contra hno
    push Not at hno
    have hsurj : Function.Surjective s.pos := by
      intro v
      by_contra hv
      push Not at hv
      exact (hno v) (fun j => hv j)
    have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin m) := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at hcard
    have hbij := (Fintype.bijective_iff_surjective_and_card s.pos).mpr
      ⟨hsurj, by simp only [Fintype.card_fin]; omega⟩
    exact hni hbij.1

/-- The closest pair of the program is closest. -/
theorem closestPair_closest {H : SimpleGraph (Fin n)} (pos : Fin m → Fin n) (inf : Fin m → Prop)
    (hp : ∃ p : Fin m × Fin m, inf p.1 ∧ ¬ inf p.2) :
    Closest H pos inf (closestPair H pos inf hp).1 (closestPair H pos inf hp).2 := by
  obtain ⟨⟨h1, h2⟩, hmin⟩ := argminOf_spec (fun p : Fin m × Fin m => inf p.1 ∧ ¬ inf p.2)
    (fun p => H.dist (pos p.1) (pos p.2)) hp
  exact ⟨h1, h2, fun x' y' hx' hy' => hmin (x', y') ⟨hx', hy'⟩⟩

theorem hole_meet_step (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin n)) (s : BState n m)
    (hinj : Function.Injective s.pos) (hp : ∃ p : Fin m × Fin m, s.informed p.1 ∧ ¬ s.informed p.2) :
    (s.next (holeAlg m hm) G H).pos = newPos H s.pos (meetTarget (colourOf G) H s.pos
      (closestPair H s.pos s.informed hp).1 (closestPair H s.pos s.informed hp).2) := by
  classical
  have hdup : ¬ ∃ p : Fin m × Fin m, p.1 ≠ p.2 ∧ s.pos p.1 = s.pos p.2 := by
    rintro ⟨p, hne, heq⟩; exact hne (hinj heq)
  have hstep : holeStep n m G ⟨H, s.pos, s.informed⟩ s.hist = meetTarget (colourOf G) H s.pos
      (closestPair H s.pos s.informed hp).1 (closestPair H s.pos s.informed hp).2 := by
    funext i; unfold holeStep; dsimp only; rw [dite_eq_right hdup, dite_eq_left hp]
  rw [next_pos_eq, hstep]

/-- **The meet round of `holeAlg`**: one more agent is informed, and at most one pair shares a
node. -/
theorem hole_meet (G : SimpleGraph (Fin n)) {H : SimpleGraph (Fin n)} (hH : H.Connected)
    (s : BState n m) (hinj : Function.Injective s.pos)
    (hp : ∃ p : Fin m × Fin m, s.informed p.1 ∧ ¬ s.informed p.2)
    (hD : H.dist (s.pos (closestPair H s.pos s.informed hp).1)
      (s.pos (closestPair H s.pos s.informed hp).2) ≤ 2) :
    OnePair (s.next (holeAlg m hm) G H).pos ∧ ign (s.next (holeAlg m hm) G H) < ign s := by
  have hcl := closestPair_closest (H := H) s.pos s.informed hp
  set x := (closestPair H s.pos s.informed hp).1
  set y := (closestPair H s.pos s.informed hp).2
  obtain ⟨hmeet, huniq⟩ := meet_progress hH hinj hcl hD (colourOf G)
  have hpos := hole_meet_step hm G H s hinj hp
  refine ⟨?_, ?_⟩
  · rw [hpos]
    intro i j i' j' hij heq hij' heq'
    rcases huniq i j hij heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases huniq i' j' hij' heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · apply ign_lt (fun i hi => informed_next hi) hcl.2.1
    right
    refine ⟨x, hcl.1, ?_⟩
    change (s.next (holeAlg m hm) G H).pos x = (s.next (holeAlg m hm) G H).pos y
    rw [hpos, hmeet]

/-- **The flip round of `holeAlg`.** -/
theorem hole_flip (G : SimpleGraph (Fin n)) {H : SimpleGraph (Fin n)} (hH : H.Connected)
    (hHG : H ≤ G) (hbip : ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v)
    (s : BState n m) (hinj : Function.Injective s.pos) (hb : HoleBound s.pos 3)
    (hp : ∃ p : Fin m × Fin m, s.informed p.1 ∧ ¬ s.informed p.2)
    (hD : 3 ≤ H.dist (s.pos (closestPair H s.pos s.informed hp).1)
      (s.pos (closestPair H s.pos s.informed hp).2)) :
    Function.Injective (s.next (holeAlg m hm) G H).pos ∧
      ∃ col, ∀ v, IsHole (s.next (holeAlg m hm) G H).pos v → colourOf G v = col := by
  have hcl := closestPair_closest (H := H) s.pos s.informed hp
  have hc : ∀ u v, H.Adj u v → colourOf G u ≠ colourOf G v :=
    fun u v h => colourOf_spec hbip u v (hHG h)
  rw [hole_meet_step hm G H s hinj hp]
  exact flip_progress hH hinj hcl hD hb hc

/-- **`holeAlg` broadcasts** with `n - 1` agents on every graph, and with `n - 3` agents on
every bipartite graph, against every adversary with connected snapshots. -/
theorem hole_broadcast (G : SimpleGraph (Fin n)) (start : Fin m → Fin n)
    (hstart : Function.Injective start) (adv : BAdversary n m)
    (hadv : ∀ s, adv s ≤ G ∧ (adv s).Connected)
    (hcase : n ≤ m + 1 ∨ (n ≤ m + 3 ∧ ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v)) :
    ∃ r, Broadcast (run (holeAlg m hm) G start adv r) := by
  classical
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective _ hstart
  set S := run (holeAlg m hm) G start adv with hS
  have hsucc : ∀ t, S (t + 1) = (S t).next (holeAlg m hm) G (adv (S t)) := fun t => rfl
  have hsrc : ∀ t, (S t).informed ((⟨0, by omega⟩ : Fin m)) :=
    run_informed_zero (holeAlg m hm) G start adv _ rfl
  have hpair : ∀ t, ¬ Broadcast (S t) →
      ∃ p : Fin m × Fin m, (S t).informed p.1 ∧ ¬ (S t).informed p.2 := by
    intro t hb
    unfold Broadcast at hb
    push Not at hb
    obtain ⟨y, hy⟩ := hb
    exact ⟨((⟨0, by omega⟩ : Fin m), y), hsrc t, hy⟩
  have hmono : ∀ t, ign (S (t + 1)) ≤ ign (S t) := fun t =>
    ign_le (fun i hi => by rw [hsucc]; exact informed_next hi)
  have key : ∀ N t, OnePair (S t).pos → ign (S t) ≤ N → ∃ r, Broadcast (S r) := by
    intro N
    induction N with
    | zero => intro t _ h; exact ⟨t, broadcast_of_ign (by omega)⟩
    | succ N ih =>
      intro t hop hign
      obtain ⟨t1, hinj1, hign1⟩ : ∃ t1, Function.Injective (S t1).pos ∧ ign (S t1) ≤ ign (S t) := by
        by_cases hi : Function.Injective (S t).pos
        · exact ⟨t, hi, le_rfl⟩
        · refine ⟨t + 1, ?_, hmono t⟩
          rw [hsucc]
          exact hole_shift hm G (hadv (S t)).2 (S t) hmn hi hop
      by_cases hb1 : Broadcast (S t1)
      · exact ⟨t1, hb1⟩
      have hp1 := hpair t1 hb1
      by_cases hD1 : (adv (S t1)).dist (S t1 |>.pos (closestPair (adv (S t1)) (S t1).pos
          (S t1).informed hp1).1) ((S t1).pos (closestPair (adv (S t1)) (S t1).pos
          (S t1).informed hp1).2) ≤ 2
      · obtain ⟨hop2, hlt⟩ := hole_meet hm G (hadv (S t1)).2 (S t1) hinj1 hp1 hD1
        rw [← hsucc] at hop2 hlt
        exact ih (t1 + 1) hop2 (by omega)
      · push Not at hD1
        have hcl1 := closestPair_closest (H := adv (S t1)) (S t1).pos (S t1).informed hp1
        rcases hcase with h1 | ⟨h3, hbip⟩
        · have := closest_le_two (hadv (S t1)).2 hcl1 (Or.inr (holeBound_of_inj hinj1 h1))
          omega
        · obtain ⟨hinj2, col, hcol⟩ := hole_flip hm G (hadv (S t1)).2 (hadv (S t1)).1 hbip (S t1) hinj1
            (holeBound_of_inj hinj1 h3) hp1 (by omega)
          rw [← hsucc] at hinj2 hcol
          by_cases hb2 : Broadcast (S (t1 + 1))
          · exact ⟨t1 + 1, hb2⟩
          have hp2 := hpair (t1 + 1) hb2
          have hcl2 := closestPair_closest (H := adv (S (t1 + 1))) (S (t1 + 1)).pos
            (S (t1 + 1)).informed hp2
          have hD2 := closest_le_two (hadv (S (t1 + 1))).2 hcl2 (Or.inl ⟨colourOf G,
            fun u v h => colourOf_spec hbip u v ((hadv _).1 h), col, hcol⟩)
          obtain ⟨hop3, hlt⟩ := hole_meet hm G (hadv (S (t1 + 1))).2 (S (t1 + 1)) hinj2 hp2 hD2
          rw [← hsucc] at hop3 hlt
          have := hmono t1
          exact ih (t1 + 1 + 1) hop3 (by omega)
  exact key (ign (S 0)) 0 (onePair_of_inj hstart) le_rfl


/-! ## Hypercubes and grids are bipartite -/

/-- **A hypercube is bipartite**: colour a word by the parity of its number of ones. -/
theorem isHypercube_bipartite {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsHypercube G) :
    ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  obtain ⟨j, f, hf⟩ := h
  let w : Fin n → ZMod 2 := fun u => ∑ i, (if f u i then 1 else 0)
  refine ⟨fun u => decide (w u = 0), fun u v huv => ?_⟩
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp ((hf u v).mp huv)
  have hmem : ∀ i, f u i ≠ f v i ↔ i = i0 := by
    intro i
    have := congrArg (i ∈ ·) hi0
    simpa using this
  have hsub : w u - w v = 1 := by
    simp only [w, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i0]
    · have h0 := (hmem i0).mpr rfl
      cases hu : f u i0 <;> cases hv : f v i0 <;> simp_all
    · intro i _ hi
      have : f u i = f v i := by
        by_contra hne; exact hi ((hmem i).mp hne)
      simp [this]
    · simp
  have hdiff : w u = w v + 1 := by rw [← hsub]; ring
  simp only [hdiff]
  generalize w v = z
  fin_cases z <;> decide

/-- **A grid is bipartite**: colour a node by the parity of the sum of its coordinates. -/
theorem isGrid_bipartite {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsGrid G) :
    ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  obtain ⟨a, b, -, -, f, hf⟩ := h
  refine ⟨fun u => decide (((f u).1.val + (f u).2.val) % 2 = 0), fun u v huv => ?_⟩
  have h := (hf u v).mp huv
  simp only [ne_eq, decide_eq_decide]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [Fin.ext_iff] at h1 <;> omega

/-! ## The generated rows -/

/-- **`holeProgram` solves every well-formed instance** with at most one hole, and every
well-formed instance on a bipartite graph with at most three holes. -/
theorem hole_solves (ax : BroadcastAxes) (w : BInstance) (hw : InstanceOk ax w)
    (hcase : w.n ≤ w.team + 1 ∨
      (w.n ≤ w.team + 3 ∧ ∃ c : Fin w.n → Bool, ∀ u v, w.G.Adj u v → c u ≠ c v)) :
    BSolves ax (holeProgram.runAlgorithm w.team) w := by
  have ht : max 2 w.team = w.team := Nat.max_eq_right hw.2.2.1
  refine ⟨hw, ht, fun adv hadv => ?_⟩
  have hinj : Function.Injective (startOf (holeProgram.runAlgorithm w.team) w ht) := by
    intro i j hij
    have h2 := congrArg Fin.val (hw.2.2.2 hij)
    exact Fin.ext h2
  exact hole_broadcast (Nat.le_max_left 2 w.team) w.G _ hinj adv
    (fun s => ⟨(hadv s).1, (hadv s).2.1⟩) (by rw [ht]; exact hcase)

/-- **The upper bound with `n - c` agents**, for every axes value: `holeProgram` solves every
admitted instance whose team is at least `n - c`, provided such an instance exists and every
such instance has at most one hole, or at most three holes on a bipartite graph. -/
theorem hole_claim (ax : BroadcastAxes) (c : ℕ)
    (hinh : ∃ w, InstanceOk ax w ∧ w.n - c ≤ w.team)
    (hcase : ∀ w, InstanceOk ax w → w.n - c ≤ w.team → (w.n ≤ w.team + 1 ∨
      (w.n ≤ w.team + 3 ∧ ∃ c : Fin w.n → Bool, ∀ u v, w.G.Adj u v → c u ≠ c v))) :
    ClaimT (assembleT ax broadcastGoal)
      (.atLeast fun w => (assembleT ax broadcastGoal).size w - c) .finite .finite .finite := by
  obtain ⟨w₀, hw₀, hc₀⟩ := hinh
  refine ⟨holeProgram, 0, ⟨w₀, (assembleT_admits _ _ _ _).2 hw₀, hc₀⟩, trivial, trivial,
    trivial, fun w hw => ?_⟩
  have hi : InstanceOk ax w := (assembleT_admits _ _ _ w).1 hw.1
  exact hole_solves ax w hi (hcase w hi hw.2)

/-- The two-node instance `K₂`, both nodes occupied. -/
def k2Instance : BInstance := ⟨2, ⊤, 2, id⟩

theorem k2_ok (ax : BroadcastAxes) (htop : ax.topology.holds (⊤ : SimpleGraph (Fin 2))) :
    InstanceOk ax k2Instance :=
  ⟨SimpleGraph.connected_top (V := Fin 2), htop, le_rfl, Function.injective_id⟩

theorem k2_bipartite : ∃ c : Fin 2 → Bool, ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → c u ≠ c v :=
  ⟨fun u => decide (u = 0), by decide⟩

theorem k2_hypercube : IsHypercube (⊤ : SimpleGraph (Fin 2)) :=
  ⟨1, finTwoEquiv.trans (Equiv.funUnique (Fin 1) Bool).symm, by decide⟩

theorem k2_grid : IsGrid (⊤ : SimpleGraph (Fin 2)) :=
  ⟨1, 2, le_rfl, by norm_num, (Equiv.uniqueProd (Fin 2) (Fin 1)).symm, by decide⟩

end MobilityMatters.Survey.BroadcastAgents.HoleProgram
