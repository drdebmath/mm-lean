module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FweExecCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# Three consecutive occupied nodes: the case `Four` of the rule's answers

Piece of hub task 1370 (`RingRRUC.threeConsecutive_never`, [Navarra2025Oblivious] Theorem III.2 ii)
p.3-4).  Views named below (frame `z`, orientation `o`, node `p + sign o * z`): `S = {-1,0,1}`
(the centre robot), `E = {0,1,2}`, `E' = {0,-1,-2}` (an end robot facing the centre / away),
`T = {0,1}`, `T' = {0,-1}` (a robot on two adjacent occupied nodes).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.2 ii), rule case Four | `threeConsecutive_four` | PROVED |

Proof (hub task 1388).  The ring has four nodes; no end robot moves in (`hin`).  Two adversaries:

* **an end can stay** (`E` or `E'` answers stay): then the centre moves (`hfr`).  Any round-robin
  order (the identity).  Invariant (`fr_invS`): the occupied nodes are three consecutive ones, or
  two opposite ones and either the rule stays on the view `D = {0,2}` or the robot to be
  activated shares its node.  End robots get the orientation in which they stay; a centre robot
  moves to the end where the next robot of the order stands; on two opposite nodes a robot of a
  tower steps beside it, which makes three consecutive nodes again (`fr_stay_step`).
* **the ends always move out** (`E = bwd`, `E' = fwd`): the order sorts the robots by start node
  (`x − 1`, then `x`, then `x + 1`), and every activated robot steps back by one node: an end robot
  of three consecutive nodes moves out, a robot of a full ring is oriented so; if the rule stays on
  the full ring the robots freeze there.  The positions are explicit (`fr_invO`: robot `j` stands
  at `y + key j − [place j < t mod k]`), and the occupied nodes are always three consecutive ones
  (with the activated robot at the back end) or all four (`fr_out_occ`).

So two robots stand on different nodes in every round.  Executions are built from an invariant by
`fr_exec` (the orientation is chosen round by round).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Executions from an invariant -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def fr_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem fr_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (fr_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos :=
  fec_exec axes hm hs ho alg w hk π Inv h0 hstep hng

/-- For `1 < k`, the successor of `t` modulo `k` either increments the residue: `(t + 1) % k = t % k + 1` with `t % k + 1 < k`, or wraps around: `(t + 1) % k = 0` with `t % k + 1 = k`. -/
theorem fr_succ_mod {k : ℕ} (hk : 1 < k) (t : ℕ) :
    ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) ∨ ((t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have hlt := Nat.mod_lt t (by omega : 0 < k)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk]
  by_cases h : t % k + 1 < k
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have e : t % k + 1 = k := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

/-- If `alg` answers `.stay` to the no-multiplicity view `view .none c (c r) o` seen by robot `r` in configuration `c` with orientation `o`, then one activation, `fr_step alg c r o`, leaves the configuration unchanged. -/
theorem fr_step_stay (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (r : Fin alg.robots) (o : Bool) (h : alg.move n (view .none c (c r) o) = .stay) :
    fr_step alg c r o = c := by
  unfold fr_step dest
  rw [h]
  show Function.update c r (c r + sign o * 0) = c
  rw [mul_zero, add_zero, Function.update_eq_self]

/-- If some robot is at `z` (`hz`) and `z` is not the node `c r` of robot `r` (`hne`), then some robot `l` different from `r` is at `z`. -/
theorem fr_other {n k : ℕ} {c : Fin k → ZMod n} {r : Fin k} {z : ZMod n}
    (hz : ∃ l, c l = z) (hne : z ≠ c r) : ∃ l, l ≠ r ∧ c l = z := by
  obtain ⟨l, hl⟩ := hz
  exact ⟨l, fun h => hne (by rw [← hl, h]), hl⟩

/-- If some robot `i` different from `r` shares `r`'s node `c r` (`hi`) and some robot is at `z` (`hz`), then some robot different from `r` is at `z`: when `z = c r` the witness from `hi` is used, and otherwise the witness from `hz` is already different from `r` by `fr_other`. -/
theorem fr_other' {n k : ℕ} {c : Fin k → ZMod n} {r : Fin k} {z : ZMod n}
    (hi : ∃ i, i ≠ r ∧ c i = c r) (hz : ∃ l, c l = z) : ∃ l, l ≠ r ∧ c l = z := by
  by_cases h : z = c r
  · obtain ⟨i, hir, hi⟩ := hi
    exact ⟨i, hir, hi.trans h.symm⟩
  · exact fr_other hz h

/-- A configuration `c` occupying two distinct nodes `a ≠ b` (some robot at each, by `ha` and `hb`) is not gathered: gathering would force every two robots to share a node, hence `a = b`. -/
theorem fr_ng_two {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n) (hab : a ≠ b)
    (ha : ∃ l, c l = a) (hb : ∃ l, c l = b) : ¬ Gathered c := fun hg => by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact hab (hi.symm.trans ((hg i j).trans hj))

/-! ## The ring of four nodes: occupancies and views -/

/-- On the ring `ZMod 4`, for every node `x`: `x - 1`, `x` and `x + 1` are pairwise distinct, `x + 2` differs from `x`, and shifting `x - 1` by `2` gives `x + 1`. -/
theorem fr_z4 : ∀ x : ZMod 4,
    x - 1 ≠ x ∧ x + 1 ≠ x ∧ x - 1 ≠ x + 1 ∧ x + 2 ≠ x ∧ x - 1 + 2 = x + 1 := by decide

/-- Exactly the three consecutive nodes `x − 1, x, x + 1` are occupied. -/
def fr_occ3 {k : ℕ} (c : Fin k → ZMod 4) (x : ZMod 4) : Prop :=
  ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)

/-- Exactly the two opposite nodes `x, x + 2` are occupied. -/
def fr_opp {k : ℕ} (c : Fin k → ZMod 4) (x : ZMod 4) : Prop :=
  ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 2)

/-- Every node is occupied. -/
def fr_full {k : ℕ} (c : Fin k → ZMod 4) : Prop := ∀ y, ∃ l, c l = y

/-- The view `S` of the centre of three consecutive nodes. -/
def fr_S : ZMod 4 → ℕ := fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0
/-- The view `E` (an end robot facing the centre). -/
def fr_E : ZMod 4 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0
/-- The view `E'` (an end robot facing away). -/
def fr_E' : ZMod 4 → ℕ := fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0
/-- The view `D` of two opposite nodes. -/
def fr_D : ZMod 4 → ℕ := fun z => if z = 0 ∨ z = 2 then 1 else 0
/-- The view of the full ring. -/
def fr_F : ZMod 4 → ℕ := fun _ => if True then 1 else 0

/-- For any orientation `o` and nodes `x z` in `ZMod 4`, the node `x + sign o * z` is one of the three consecutive nodes `x - 1, x, x + 1` exactly when the relative offset `z` is one of `-1, 0, 1`. -/
theorem fr_kS : ∀ (o : Bool) (x z : ZMod 4),
    (x + sign o * z = x - 1 ∨ x + sign o * z = x ∨ x + sign o * z = x + 1) ↔
      (z = -1 ∨ z = 0 ∨ z = 1) := by decide

/-- For nodes `x z` in `ZMod 4`, the four end views of the three consecutive nodes are characterised: from `x - 1` with orientation `true` the reachable nodes `x - 1, x, x + 1` correspond to `z ∈ {0, 1, 2}`, with orientation `false` to `z ∈ {0, -1, -2}`; from `x + 1` with orientation `false` to `z ∈ {0, 1, 2}` and with orientation `true` to `z ∈ {0, -1, -2}`. -/
theorem fr_kE : ∀ x z : ZMod 4,
    ((x - 1 + sign true * z = x - 1 ∨ x - 1 + sign true * z = x ∨ x - 1 + sign true * z = x + 1) ↔
      (z = 0 ∨ z = 1 ∨ z = 2)) ∧
    ((x - 1 + sign false * z = x - 1 ∨ x - 1 + sign false * z = x ∨
        x - 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = -1 ∨ z = -2)) ∧
    ((x + 1 + sign false * z = x - 1 ∨ x + 1 + sign false * z = x ∨
        x + 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = 1 ∨ z = 2)) ∧
    ((x + 1 + sign true * z = x - 1 ∨ x + 1 + sign true * z = x ∨ x + 1 + sign true * z = x + 1) ↔
      (z = 0 ∨ z = -1 ∨ z = -2)) := by decide

/-- For an orientation `o` and a node `p` that is one of the two opposite nodes `x, x + 2` in `ZMod 4`, the node `p + sign o * z` is one of `x, x + 2` exactly when the relative offset `z` is `0` or `2`. -/
theorem fr_kD : ∀ (o : Bool) (x p z : ZMod 4), (p = x ∨ p = x + 2) →
    ((p + sign o * z = x ∨ p + sign o * z = x + 2) ↔ (z = 0 ∨ z = 2)) := by decide

/-- For a step `δ` of size `1` (`δ = 1 ∨ δ = -1`) and a node `p` that is one of the opposite nodes `x, x + 2` in `ZMod 4`, `z` is one of `p + δ - 1, p + δ, p + δ + 1` exactly when `z = p + δ` or `z` is one of the opposite nodes `x, x + 2`. -/
theorem fr_kOpp : ∀ p δ z x : ZMod 4, (δ = 1 ∨ δ = -1) → (p = x ∨ p = x + 2) →
    ((z = p + δ - 1 ∨ z = p + δ ∨ z = p + δ + 1) ↔ (z = p + δ ∨ z = x ∨ z = x + 2)) := by decide

/-- If exactly the three consecutive nodes `x - 1, x, x + 1` are occupied (`fr_occ3 c x`), then the centre robot at `x` sees the view `fr_S` under no multiplicity detection, for either orientation `o`. -/
theorem fr_vS {k : ℕ} {c : Fin k → ZMod 4} {x : ZMod 4} (h : fr_occ3 c x) (o : Bool) :
    view .none c x o = fr_S :=
  view_eq_ite_of_iff c x o (fun z => z = -1 ∨ z = 0 ∨ z = 1) fun z => (h _).trans (fr_kS o x z)

/-- If exactly the three consecutive nodes `x - 1, x, x + 1` are occupied (`fr_occ3 c x`), then the robot at the left end `x - 1` with orientation `true` sees the view `fr_E` under no multiplicity detection. -/
theorem fr_vL {k : ℕ} {c : Fin k → ZMod 4} {x : ZMod 4} (h : fr_occ3 c x) :
    view .none c (x - 1) true = fr_E :=
  view_eq_ite_of_iff c _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2) fun z => (h _).trans (fr_kE x z).1

theorem fr_vL' {k : ℕ} {c : Fin k → ZMod 4} {x : ZMod 4} (h : fr_occ3 c x) :
    view .none c (x - 1) false = fr_E' :=
  view_eq_ite_of_iff c _ false (fun z => z = 0 ∨ z = -1 ∨ z = -2) fun z => (h _).trans (fr_kE x z).2.1

theorem fr_vR {k : ℕ} {c : Fin k → ZMod 4} {x : ZMod 4} (h : fr_occ3 c x) :
    view .none c (x + 1) false = fr_E :=
  view_eq_ite_of_iff c _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2) fun z => (h _).trans (fr_kE x z).2.2.1

theorem fr_vR' {k : ℕ} {c : Fin k → ZMod 4} {x : ZMod 4} (h : fr_occ3 c x) :
    view .none c (x + 1) true = fr_E' :=
  view_eq_ite_of_iff c _ true (fun z => z = 0 ∨ z = -1 ∨ z = -2) fun z => (h _).trans (fr_kE x z).2.2.2

theorem fr_vD {k : ℕ} {c : Fin k → ZMod 4} {x p : ZMod 4} (h : fr_opp c x) (hp : p = x ∨ p = x + 2)
    (o : Bool) : view .none c p o = fr_D :=
  view_eq_ite_of_iff c p o (fun z => z = 0 ∨ z = 2) fun z => (h _).trans (fr_kD o x p z hp)

theorem fr_vF {k : ℕ} {c : Fin k → ZMod 4} (h : fr_full c) (p : ZMod 4) (o : Bool) :
    view .none c p o = fr_F :=
  view_eq_ite_of_iff c p o (fun _ => True) fun _ => ⟨fun _ => trivial, fun _ => h _⟩

theorem fr_ng3 {k : ℕ} {c : Fin k → ZMod 4} {x : ZMod 4} (h : fr_occ3 c x) : ¬ Gathered c :=
  fr_ng_two c (x - 1) x (fr_z4 x).1 ((h _).2 (Or.inl rfl)) ((h _).2 (Or.inr (Or.inl rfl)))

/-! ## An end can stay: the token adversary -/

/-- The invariant of the adversary when an end can stay (`r` is the robot to be activated). -/
def fr_invS (alg : RingProgram) (c : Fin alg.robots → ZMod 4) (r : Fin alg.robots) : Prop :=
  (∃ x, fr_occ3 c x) ∨
    (∃ x, fr_opp c x ∧ (alg.move 4 fr_D = .stay ∨ ∃ i, i ≠ r ∧ c i = c r))

theorem fr_stay_step (alg : RingProgram) (hS : alg.move 4 fr_S ≠ .stay)
    (hE : alg.move 4 fr_E = .stay ∨ alg.move 4 fr_E' = .stay)
    (c : Fin alg.robots → ZMod 4) (r r' : Fin alg.robots) (hrr : r' ≠ r)
    (h : fr_invS alg c r) : ∃ o, fr_invS alg (fr_step alg c r o) r' := by
  rcases h with ⟨x, h3⟩ | ⟨x, hop, hD⟩
  · rcases (h3 (c r)).1 ⟨r, rfl⟩ with hr | hr | hr
    · obtain ⟨o, ho⟩ : ∃ o, alg.move 4 (view .none c (c r) o) = .stay := by
        rw [hr]
        rcases hE with hE | hE
        · exact ⟨true, by rw [fr_vL h3]; exact hE⟩
        · exact ⟨false, by rw [fr_vL' h3]; exact hE⟩
      exact ⟨o, Or.inl ⟨x, by rw [fr_step_stay alg c r o ho]; exact h3⟩⟩
    · obtain ⟨y, hy, hyr'⟩ : ∃ y : ZMod 4, (y = x - 1 ∨ y = x + 1) ∧ (c r' ≠ x → y = c r') := by
        by_cases h : c r' = x + 1
        · exact ⟨x + 1, Or.inr rfl, fun _ => h.symm⟩
        · refine ⟨x - 1, Or.inl rfl, fun h' => ?_⟩
          rcases (h3 (c r')).1 ⟨r', rfl⟩ with h1 | h1 | h1
          · exact h1.symm
          · exact absurd h1 h'
          · exact absurd h1 h
      obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ hS x y hy
      have hstep : fr_step alg c r o = Function.update c r y := by
        unfold fr_step dest
        rw [hr, fr_vS h3 o, ho]
      refine ⟨o, ?_⟩
      rw [hstep]
      by_cases hx : ∃ i, i ≠ r ∧ c i = x
      · refine Or.inl ⟨x, fun z => ?_⟩
        rw [exists_update_eq_iff]
        constructor
        · rintro (rfl | ⟨l, -, hl⟩)
          · rcases hy with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
          · exact (h3 z).1 ⟨l, hl⟩
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (fr_other ((h3 _).2 (Or.inl rfl)) (by rw [hr]; exact (fr_z4 x).1))
          · exact Or.inr hx
          · exact Or.inr (fr_other ((h3 _).2 (Or.inr (Or.inr rfl)))
              (by rw [hr]; exact (fr_z4 x).2.1))
      · refine Or.inr ⟨x - 1, fun z => ?_, Or.inr ⟨r, hrr.symm, ?_⟩⟩
        · rw [exists_update_eq_iff]
          constructor
          · rintro (rfl | ⟨l, hlr, hl⟩)
            · rcases hy with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (fr_z4 x).2.2.2.2.symm
            · rcases (h3 z).1 ⟨l, hl⟩ with h | h | h
              · exact Or.inl h
              · exact absurd ⟨l, hlr, hl.trans h⟩ hx
              · exact Or.inr (by rw [h]; exact (fr_z4 x).2.2.2.2.symm)
          · rintro (rfl | rfl)
            · exact Or.inr (fr_other ((h3 _).2 (Or.inl rfl)) (by rw [hr]; exact (fr_z4 x).1))
            · rw [(fr_z4 x).2.2.2.2]
              exact Or.inr (fr_other ((h3 _).2 (Or.inr (Or.inr rfl)))
                (by rw [hr]; exact (fr_z4 x).2.1))
        · rw [Function.update_self, Function.update_of_ne hrr]
          exact hyr' fun h => hx ⟨r', hrr, h⟩
    · obtain ⟨o, ho⟩ : ∃ o, alg.move 4 (view .none c (c r) o) = .stay := by
        rw [hr]
        rcases hE with hE | hE
        · exact ⟨false, by rw [fr_vR h3]; exact hE⟩
        · exact ⟨true, by rw [fr_vR' h3]; exact hE⟩
      exact ⟨o, Or.inl ⟨x, by rw [fr_step_stay alg c r o ho]; exact h3⟩⟩
  · have hp := (hop (c r)).1 ⟨r, rfl⟩
    have hv : ∀ o, view .none c (c r) o = fr_D := fun o => fr_vD hop hp o
    by_cases hDs : alg.move 4 fr_D = .stay
    · exact ⟨true, Or.inr ⟨x, by
        rw [fr_step_stay alg c r true (by rw [hv]; exact hDs)]; exact hop, Or.inl hDs⟩⟩
    · have hi := hD.resolve_left hDs
      refine ⟨true, Or.inl ⟨c r + sign true * (alg.move 4 fr_D).delta, fun z => ?_⟩⟩
      have hstep : fr_step alg c r true =
          Function.update c r (c r + sign true * (alg.move 4 fr_D).delta) := by
        unfold fr_step dest
        rw [hv]
      have hδ : (sign true * (alg.move 4 fr_D).delta : ZMod 4) = 1 ∨
          (sign true * (alg.move 4 fr_D).delta : ZMod 4) = -1 := by
        rcases hmv : alg.move 4 fr_D with _ | _ | _
        · exact absurd hmv hDs
        · exact Or.inl (by show (1 : ZMod 4) * 1 = 1; ring)
        · exact Or.inr (by show (1 : ZMod 4) * -1 = -1; ring)
      rw [hstep, exists_update_eq_iff, fr_kOpp _ _ z x hδ hp]
      constructor
      · rintro (h | ⟨l, -, hl⟩)
        · exact Or.inl h
        · exact Or.inr ((hop z).1 ⟨l, hl⟩)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (fr_other' hi ((hop z).2 h))

/-! ## The ends always move out: the rolling adversary -/

/-- The start node of a robot as `0, 1, 2` (for `x − 1, x, x + 1`). -/
def fr_key {k : ℕ} (s : Fin k → ZMod 4) (x : ZMod 4) (j : Fin k) : ℕ :=
  if s j = x - 1 then 0 else if s j = x then 1 else 2

/-- **The occupancy of the rolling positions**: with the activated robot `r` (place `i`), all
four nodes are occupied if an earlier robot of the order had `r`'s key, and otherwise exactly
`c r, c r + 1, c r + 2`. -/
theorem fr_out_occ {k : ℕ} (c : Fin k → ZMod 4) (y : ZMod 4) (g place : Fin k → ℕ) (i : ℕ)
    (r : Fin k) (hy : ∀ j, c j - y = (g j : ZMod 4) - if place j < i then 1 else 0)
    (hg : ∀ j, g j ≤ 2) (wit : ∀ v, v ≤ 2 → ∃ j, g j = v)
    (mono : ∀ a b, g a < g b → place a < place b) (hpr : place r = i) :
    ((∃ j, place j < i ∧ g j = g r) → fr_full c) ∧
      ((¬ ∃ j, place j < i ∧ g j = g r) → fr_occ3 c (c r + 1)) := by
  have hr : c r - y = (g r : ZMod 4) := by rw [hy r, ite_eq_right (by omega), sub_zero]
  have hlow : ∀ u, u < g r → ∃ j, c j - y = (u : ZMod 4) - 1 := fun u hu => by
    obtain ⟨j, hj⟩ := wit u (by have := hg r; omega)
    exact ⟨j, by rw [hy j, ite_eq_left (by have := mono j r (by omega); omega), hj]⟩
  have hhigh : ∀ u, g r < u → u ≤ 2 → ∃ j, c j - y = (u : ZMod 4) := fun u hu hu2 => by
    obtain ⟨j, hj⟩ := wit u hu2
    exact ⟨j, by rw [hy j, ite_eq_right (by have := mono r j (by omega); omega), hj, sub_zero]⟩
  have hit : ∀ {z : ZMod 4} {j : Fin k} {e d : ZMod 4}, c j - y = e → z - y = d → d = e →
      ∃ l, c l = z := fun hj hz hde => ⟨_, sub_left_inj.mp (hj.trans (hz.trans hde).symm)⟩
  have hit2 : ∀ {z : ZMod 4} {j : Fin k} {e : ZMod 4} (d : ZMod 4), c j - y = e → z = c r + d →
      e - (g r : ZMod 4) = d → ∃ l, c l = z := fun {z j e} d hj hz hde =>
    ⟨j, by linear_combination hj - hr + hde - hz⟩
  have hv : g r = 0 ∨ g r = 1 ∨ g r = 2 := by have := hg r; omega
  constructor
  · rintro ⟨j0, hp0, hg0⟩ z
    have h0 : c j0 - y = (g r : ZMod 4) - 1 := by rw [hy j0, ite_eq_left hp0, hg0]
    have hd : z - y = 0 ∨ z - y = 1 ∨ z - y = 2 ∨ z - y = 3 := by
      generalize z - y = d
      revert d
      decide
    rcases hv with hv | hv | hv <;> rw [hv] at hr h0 <;> rcases hd with hd | hd | hd | hd
    · exact hit hr hd (by decide)
    · obtain ⟨j, hj⟩ := hhigh 1 (by omega) (by omega)
      exact hit hj hd (by decide)
    · obtain ⟨j, hj⟩ := hhigh 2 (by omega) (by omega)
      exact hit hj hd (by decide)
    · exact hit h0 hd (by decide)
    · exact hit h0 hd (by decide)
    · exact hit hr hd (by decide)
    · obtain ⟨j, hj⟩ := hhigh 2 (by omega) (by omega)
      exact hit hj hd (by decide)
    · obtain ⟨j, hj⟩ := hlow 0 (by omega)
      exact hit hj hd (by decide)
    · obtain ⟨j, hj⟩ := hlow 1 (by omega)
      exact hit hj hd (by decide)
    · exact hit h0 hd (by decide)
    · exact hit hr hd (by decide)
    · obtain ⟨j, hj⟩ := hlow 0 (by omega)
      exact hit hj hd (by decide)
  · intro hna z
    constructor
    · rintro ⟨j, rfl⟩
      have hd : c j - c r = 0 ∨ c j - c r = 1 ∨ c j - c r = 2 := by
        have e : c j - c r = (c j - y) - (c r - y) := by ring
        rw [e, hy j, hr]
        have hgj : g j = 0 ∨ g j = 1 ∨ g j = 2 := by have := hg j; omega
        by_cases hp : place j < i
        · have h1 : g j ≤ g r := by
            by_contra h
            have := mono r j (by omega)
            omega
          have h2 : g j ≠ g r := fun h => hna ⟨j, hp, h⟩
          rw [ite_eq_left hp]
          rcases hv with hv | hv | hv <;> rcases hgj with hj' | hj' | hj' <;>
            first | omega | (rw [hv, hj']; decide)
        · have h1 : g r ≤ g j := by
            by_contra h
            have := mono j r (by omega)
            omega
          rw [ite_eq_right hp]
          rcases hv with hv | hv | hv <;> rcases hgj with hj' | hj' | hj' <;>
            first | omega | (rw [hv, hj']; decide)
      rcases hd with h | h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (by linear_combination h))
    · rintro (h | h | h)
      · exact ⟨r, by rw [h]; ring⟩
      · rcases hv with hv | hv | hv
        · obtain ⟨j, hj⟩ := hhigh 1 (by omega) (by omega)
          exact hit2 1 hj h (by rw [hv]; decide)
        · obtain ⟨j, hj⟩ := hhigh 2 (by omega) (by omega)
          exact hit2 1 hj h (by rw [hv]; decide)
        · obtain ⟨j, hj⟩ := hlow 0 (by omega)
          exact hit2 1 hj h (by rw [hv]; decide)
      · rcases hv with hv | hv | hv
        · obtain ⟨j, hj⟩ := hhigh 2 (by omega) (by omega)
          exact hit2 (1 + 1) hj (h.trans (add_assoc _ _ _)) (by rw [hv]; decide)
        · obtain ⟨j, hj⟩ := hlow 0 (by omega)
          exact hit2 (1 + 1) hj (h.trans (add_assoc _ _ _)) (by rw [hv]; decide)
        · obtain ⟨j, hj⟩ := hlow 1 (by omega)
          exact hit2 (1 + 1) hj (h.trans (add_assoc _ _ _)) (by rw [hv]; decide)

/-- **The rolling positions advance**: the activated robot steps back by one node. -/
theorem fr_roll_next {k : ℕ} (hk1 : 1 < k) (π : Equiv.Perm (Fin k)) (g : Fin k → ℕ)
    (c : Fin k → ZMod 4) (y : ZMod 4) (t : ℕ) (r : Fin k) (hpr : (π.symm r).val = t % k)
    (hy : ∀ j, c j - y = (g j : ZMod 4) - if (π.symm j).val < t % k then 1 else 0) :
    ∃ y' : ZMod 4, ∀ j, Function.update c r (c r - 1) j - y' =
      (g j : ZMod 4) - if (π.symm j).val < (t + 1) % k then 1 else 0 := by
  have hne : ∀ j, j ≠ r → (π.symm j).val ≠ t % k := fun j hj h =>
    hj (π.symm.injective (Fin.ext (h.trans hpr.symm)))
  have hyr := hy r
  rw [hpr, ite_eq_right (lt_irrefl _), sub_zero] at hyr
  rcases fr_succ_mod hk1 t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨y, fun j => ?_⟩
    rw [h1]
    by_cases hj : j = r
    · subst hj
      rw [Function.update_self, hpr, ite_eq_left (by omega : t % k < t % k + 1)]
      linear_combination hyr
    · rw [Function.update_of_ne hj, hy j]
      have := hne j hj
      by_cases hp : (π.symm j).val < t % k
      · rw [ite_eq_left hp, ite_eq_left (by omega)]
      · rw [ite_eq_right hp, ite_eq_right (by omega)]
  · refine ⟨y - 1, fun j => ?_⟩
    rw [h1, ite_eq_right (Nat.not_lt_zero _)]
    by_cases hj : j = r
    · subst hj
      rw [Function.update_self]
      linear_combination hyr
    · rw [Function.update_of_ne hj]
      have := hne j hj
      have hlt := (π.symm j).isLt
      have hp : (π.symm j).val < t % k := by omega
      have hyj := hy j
      rw [ite_eq_left hp] at hyj
      linear_combination hyj

/-- The invariant of the rolling adversary. -/
def fr_invO (alg : RingProgram) (g : Fin alg.robots → ℕ) (π : Equiv.Perm (Fin alg.robots))
    (t : ℕ) (c : Fin alg.robots → ZMod 4) : Prop :=
  (fr_full c ∧ alg.move 4 fr_F = .stay) ∨
    ∃ y : ZMod 4, ∀ j, c j - y = (g j : ZMod 4) - if (π.symm j).val < t % alg.robots then 1 else 0

theorem fr_out_step (alg : RingProgram) (hEb : alg.move 4 fr_E = .bwd) (hk1 : 1 < alg.robots)
    (g : Fin alg.robots → ℕ) (π : Equiv.Perm (Fin alg.robots)) (hg : ∀ j, g j ≤ 2)
    (wit : ∀ v, v ≤ 2 → ∃ j, g j = v)
    (mono : ∀ a b, g a < g b → (π.symm a).val < (π.symm b).val)
    (hk : 0 < alg.robots) (t : ℕ) (c : Fin alg.robots → ZMod 4) (h : fr_invO alg g π t c) :
    ∃ o, fr_invO alg g π (t + 1) (fr_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o) := by
  have hpr : (π.symm (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)).val = t % alg.robots := by simp
  generalize π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ = r at hpr ⊢
  rcases h with ⟨hf, hF⟩ | ⟨y, hy⟩
  · exact ⟨true, Or.inl (by
      rw [fr_step_stay alg c r true (by rw [fr_vF hf]; exact hF)]; exact ⟨hf, hF⟩)⟩
  · have hocc := fr_out_occ c y g (fun j => (π.symm j).val) (t % alg.robots) r hy hg wit mono hpr
    have hmv : (∃ o, fr_step alg c r o = Function.update c r (c r - 1)) ∨
        (fr_full c ∧ alg.move 4 fr_F = .stay) := by
      by_cases ha : ∃ j, (π.symm j).val < t % alg.robots ∧ g j = g r
      · have hf := hocc.1 ha
        by_cases hF : alg.move 4 fr_F = .stay
        · exact Or.inr ⟨hf, hF⟩
        · obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ hF (c r) (c r - 1) (Or.inl rfl)
          exact Or.inl ⟨o, by unfold fr_step dest; rw [fr_vF hf, ho]⟩
      · have h3 := hocc.2 ha
        have hv : view .none c (c r) true = fr_E := by
          have := fr_vL h3
          rwa [add_sub_cancel_right] at this
        refine Or.inl ⟨true, ?_⟩
        unfold fr_step dest
        rw [hv, hEb]
        congr 1
        show c r + 1 * -1 = c r - 1
        ring
    rcases hmv with ⟨o, ho⟩ | hfs
    · exact ⟨o, Or.inr (by rw [ho]; exact fr_roll_next hk1 π g c y t r hpr hy)⟩
    · exact ⟨true, Or.inl (by
        rw [fr_step_stay alg c r true (by rw [fr_vF hfs.1]; exact hfs.2)]; exact hfs)⟩

/-- **Three consecutive occupied nodes, case `Four`** ([Navarra2025Oblivious] Theorem III.2 ii)). -/
theorem threeConsecutive_four (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (hn : w.n = 4) (hc : Models.onThreeConsecutive (w.start alg.robots))
    (hin : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd))
    (hfr : ¬ (alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay ∧
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay))) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, h3n, st⟩ := w
  change n = 4 at hn
  subst hn
  dsimp only at hc hin hfr
  obtain ⟨x, hall, ⟨j1, hj1⟩, ⟨j0, hj0⟩, ⟨j2, hj2⟩⟩ := hc
  have hk1 : 1 < alg.robots := by
    have hne : j1 ≠ j0 := fun h => (fr_z4 x).1 (by rw [← hj1, ← hj0, h])
    have := j1.isLt
    have := j0.isLt
    have : j1.val ≠ j0.val := fun h => hne (Fin.ext h)
    omega
  have hk : 0 < alg.robots := by omega
  have h3 : fr_occ3 (st alg.robots) x := cv_occ3 hall ⟨j1, hj1⟩ ⟨j0, hj0⟩ ⟨j2, hj2⟩
  by_cases hst : alg.move 4 fr_E = .stay ∨ alg.move 4 fr_E' = .stay
  · have hS : alg.move 4 fr_S ≠ .stay := fun h => hfr ⟨h, hst⟩
    refine fr_exec axes hm hs ho alg _ hk (Equiv.refl _)
      (fun t c => fr_invS alg c ⟨t % alg.robots, Nat.mod_lt _ hk⟩) (Or.inl ⟨x, h3⟩)
      (fun t c h => ?_) (fun t c h => ?_)
    · have hne : (⟨(t + 1) % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) ≠
          ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := fun h => by
        have := congrArg Fin.val h
        simp only at this
        rcases fr_succ_mod hk1 t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      exact fr_stay_step alg hS hst c _ _ hne h
    · rcases h with ⟨x, h3⟩ | ⟨x, hop, -⟩
      · exact fr_ng3 h3
      · exact fr_ng_two c x (x + 2) (fr_z4 x).2.2.2.1.symm ((hop _).2 (Or.inl rfl))
          ((hop _).2 (Or.inr rfl))
  · have hEb : alg.move 4 fr_E = .bwd := by
      rcases hmv : alg.move 4 fr_E with _ | _ | _
      · exact absurd (Or.inl hmv) hst
      · exact absurd (Or.inl hmv) hin
      · rfl
    have hg : ∀ j, fr_key (st alg.robots) x j ≤ 2 := fun j => by
      unfold fr_key
      split_ifs <;> omega
    have wit : ∀ v, v ≤ 2 → ∃ j, fr_key (st alg.robots) x j = v := fun v hv => by
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
      · exact ⟨j1, by unfold fr_key; rw [ite_eq_left hj1]⟩
      · exact ⟨j0, by
          unfold fr_key
          rw [ite_eq_right (by rw [hj0]; exact (fr_z4 x).1.symm), ite_eq_left hj0]⟩
      · exact ⟨j2, by
          unfold fr_key
          rw [ite_eq_right (by rw [hj2]; exact (fr_z4 x).2.2.1.symm),
            ite_eq_right (by rw [hj2]; exact (fr_z4 x).2.1)]⟩
    have mono := cv_place_lt (fr_key (st alg.robots) x)
    refine fr_exec axes hm hs ho alg _ hk (Tuple.sort (fr_key (st alg.robots) x))
      (fr_invO alg (fr_key (st alg.robots) x) (Tuple.sort (fr_key (st alg.robots) x)))
      (Or.inr ⟨x - 1, fun j => ?_⟩)
      (fun t c h => fr_out_step alg hEb hk1 _ _ hg wit mono hk t c h) (fun t c h => ?_)
    · rw [Nat.zero_mod, ite_eq_right (Nat.not_lt_zero _), sub_zero]
      dsimp only
      unfold fr_key
      rcases hall j with h | h | h
      · rw [ite_eq_left h, h]
        simp
      · rw [ite_eq_right (by rw [h]; exact (fr_z4 x).1.symm), ite_eq_left h, h]
        push_cast
        ring
      · rw [ite_eq_right (by rw [h]; exact (fr_z4 x).2.2.1.symm), ite_eq_right (by rw [h]; exact (fr_z4 x).2.1),
          h]
        push_cast
        ring
    · rcases h with ⟨hf, -⟩ | ⟨y, hy⟩
      · exact fr_ng_two c 0 1 (show (0 : ZMod 4) ≠ 1 by decide) (hf 0) (hf 1)
      · have hocc := fr_out_occ c y _ (fun j => ((Tuple.sort (fr_key (st alg.robots) x)).symm j).val)
          (t % alg.robots) _ hy hg wit mono
          (show ((Tuple.sort (fr_key (st alg.robots) x)).symm
            ((Tuple.sort (fr_key (st alg.robots) x)) ⟨t % alg.robots, Nat.mod_lt _ hk⟩)).val =
              t % alg.robots by simp)
        by_cases ha : ∃ j, ((Tuple.sort (fr_key (st alg.robots) x)).symm j).val < t % alg.robots ∧
            fr_key (st alg.robots) x j = fr_key (st alg.robots) x
              ((Tuple.sort (fr_key (st alg.robots) x)) ⟨t % alg.robots, Nat.mod_lt _ hk⟩)
        · have hf := hocc.1 ha
          exact fr_ng_two c 0 1 (show (0 : ZMod 4) ≠ 1 by decide) (hf 0) (hf 1)
        · exact fr_ng3 (hocc.2 ha)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
