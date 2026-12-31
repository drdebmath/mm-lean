module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveStay

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: one robot on `3`; a centre robot moves (`S` not stay); an end robot can be made to stay.
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
## Status and proof (hub task 1427)

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, rule case OneSMoveStay (one robot on `3`, `V3` and `S` move, a pair robot and an end robot can be made to stay) | `fiveTowerMoveS_oneSMoveStay` | PROVED |

Any round-robin order works (the identity).  Split on the rule's answer on `D = {0,2}` (two
occupied nodes at distance two):

* `D` stays or moves away (`oms_invA`): a robot `L` stands alone on its node `l` (at the start
  the robot on `3`), and the occupied nodes are `{l, l+2, l+3}` (the pair robots stay, `L` steps
  to `l-1`), or three consecutive nodes with `L` at an end (the ends stay, a centre robot steps to
  the end away from `L`), or `{l, l±2}` (everyone stays if `D` stays; otherwise `L` steps away
  and two nodes at distance two remain, or a robot of the other node steps away, which gives
  `{l, l+2, l+3}` again).
* `D` moves toward (`oms_invT`): three consecutive nodes (the ends stay; a centre robot steps
  to the end where the next robot of the order stands), or two nodes at distance two where the
  robot about to be activated shares its node (it steps to the middle).

Executions are built from an invariant (`oms_exec`, the pattern of `fr_exec`).
-/

/-! ### Executions from an invariant -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def oms_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- The configurations of a run that keeps an invariant, choosing the orientation each round. -/
noncomputable def oms_seq (alg : RingProgram) {n : ℕ}
    (Inv : ℕ → (Fin alg.robots → ZMod n) → Prop) (act : ℕ → Fin alg.robots)
    (c0 : Fin alg.robots → ZMod n) (h0 : Inv 0 c0)
    (hstep : ∀ t c, Inv t c → ∃ o, Inv (t + 1) (oms_step alg c (act t) o)) :
    (t : ℕ) → {c // Inv t c}
  | 0 => ⟨c0, h0⟩
  | t + 1 => ⟨oms_step alg (oms_seq alg Inv act c0 h0 hstep t).1 (act t)
      (Classical.choose (hstep t _ (oms_seq alg Inv act c0 h0 hstep t).2)),
      Classical.choose_spec (hstep t _ (oms_seq alg Inv act c0 h0 hstep t).2)⟩

/-- Round robin in the order `π`. -/
def oms_sched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

/-- The round-robin schedule `oms_sched k hk π`, which activates only the single robot `π ⟨t % k, Nat.mod_lt t hk⟩` at round `t`, is allowed by `axes` when `hs` says the scheduler is sequential and `ho` says the order is round-robin. -/
theorem oms_sched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (oms_sched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [oms_sched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [oms_sched, hj]

/-- **An invariant kept round by round under the round robin of `π` gives an execution.** -/
theorem oms_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (oms_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  let S := oms_seq alg Inv (fun t => π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) _ h0 hstep
  refine ⟨{ pos := fun t => (S t).1
            active := oms_sched alg.robots hk π
            orient := fun t _ => Classical.choose (hstep t _ (S t).2)
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := oms_sched_allows axes hs ho _ hk π }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    show Function.update (S t).1 _ _ _ = _
    rw [Function.update_self]
  · have hj' : j ≠ π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := fun h =>
      hj (Set.mem_singleton_iff.mpr h)
    show Function.update (S t).1 _ _ j = _
    rw [Function.update_of_ne hj']
  · exact not_gathers_of_forall fun t => hng t _ (S t).2

/-- Consecutive robots of a round robin differ. -/
theorem oms_next {k : ℕ} (hk1 : 1 < k) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    π ⟨(t + 1) % k, Nat.mod_lt _ hk⟩ ≠ π ⟨t % k, Nat.mod_lt _ hk⟩ := by
  intro h
  have hv : (t + 1) % k = t % k := congrArg Fin.val (π.injective h)
  have hlt := Nat.mod_lt t hk
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk1] at hv
  by_cases hc : t % k + 1 < k
  · rw [Nat.mod_eq_of_lt hc] at hv
    omega
  · have e : t % k + 1 = k := by omega
    rw [e, Nat.mod_self] at hv
    omega

/-- Three distinct robots: for any two robots there is a third one. -/
theorem oms_third {k : ℕ} {x y z : Fin k} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a b : Fin k) : ∃ i, i ≠ a ∧ i ≠ b := by
  by_contra hc
  have ex : ∀ i, i = a ∨ i = b := fun i => (em (i = a)).elim Or.inl fun h =>
    Or.inr (by
      by_contra hb
      exact hc ⟨i, h, hb⟩)
  rcases ex x with hx | hx <;> rcases ex y with hy | hy <;> rcases ex z with hz | hz <;>
    first
    | exact hxy (hx.trans hy.symm)
    | exact hxz (hx.trans hz.symm)
    | exact hyz (hy.trans hz.symm)

/-! ### Views, moves, occupancies -/

/-- Without multiplicity detection the view is the indicator of the occupied nodes. -/
theorem oms_view {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) (Q : ZMod n → Prop)
    [DecidablePred Q] (h : ∀ z, (∃ j, c j = p + sign o * z) ↔ Q z) :
    view .none c p o = fun z => if Q z then 1 else 0 := by
  funext z
  simp only [view, cap]
  by_cases hq : Q z
  · obtain ⟨j, hj⟩ := (h z).2 hq
    have hpos : 0 < count c (p + sign o * z) := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    simp only [hq, ↓reduceIte]
    exact Nat.min_eq_right hpos
  · have h0 : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      intro j hj
      exact hq ((h z).1 ⟨j, hj⟩)
    simp only [hq, h0, ↓reduceIte]
    rfl

/-- If `alg` answers `.stay` to the no-multiplicity-detection view `view .none c (c r) o` seen by robot `r` at node `c r` with orientation `o`, then one `oms_step` leaves the configuration `c` unchanged. -/
theorem oms_stay (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (r : Fin alg.robots) (o : Bool) (h : alg.move n (view .none c (c r) o) = .stay) :
    oms_step alg c r o = c := by
  unfold oms_step dest
  rw [h]
  show Function.update c r (c r + sign o * 0) = c
  rw [mul_zero, add_zero, Function.update_eq_self]

/-- If `alg` answers the move `m` to the no-multiplicity-detection view `view .none c (c r) o` seen by robot `r` at node `c r` with orientation `o`, then one `oms_step` updates only `r`, to `c r + sign o * m.delta`. -/
theorem oms_mv (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (r : Fin alg.robots) (o : Bool) (m : Move) (h : alg.move n (view .none c (c r) o) = m) :
    oms_step alg c r o = Function.update c r (c r + sign o * m.delta) := by
  unfold oms_step dest
  rw [h]

/-- A robot whose view is the same symmetric moving view in both frames can be sent to either
neighbour. -/
theorem oms_go (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (V : ZMod 5 → ℕ) (hv : ∀ o, view .none c (c r) o = V) (hm : alg.move 5 V ≠ .stay)
    (y : ZMod 5) (hy : y = c r - 1 ∨ y = c r + 1) :
    ∃ o, oms_step alg c r o = Function.update c r y := by
  obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ hm (c r) y hy
  exact ⟨o, by rw [oms_mv alg c r o (alg.move 5 V) (by rw [hv o]), ho]⟩

/-- The occupied nodes after a move from a node that stays occupied. -/
theorem oms_keep {n k : ℕ} {c : Fin k → ZMod n} {r : Fin k} (P : ZMod n → Prop)
    (hocc : ∀ z, (∃ l, c l = z) ↔ P z) (hp : ∃ i, i ≠ r ∧ c i = c r) (y : ZMod n) :
    ∀ z, (∃ l, Function.update c r y l = z) ↔ (z = y ∨ P z) := by
  intro z
  rw [exists_update_eq_iff]
  constructor
  · rintro (h | ⟨l, -, hl⟩)
    · exact Or.inl h
    · exact Or.inr ((hocc z).1 ⟨l, hl⟩)
  · rintro (h | h)
    · exact Or.inl h
    · right
      obtain ⟨l, hl⟩ := (hocc z).2 h
      by_cases hlr : l = r
      · obtain ⟨i, hir, hi⟩ := hp
        exact ⟨i, hir, by rw [hi, ← hlr, hl]⟩
      · exact ⟨l, hlr, hl⟩

/-- The occupied nodes after the only robot of a node moves. -/
theorem oms_vac {n k : ℕ} {c : Fin k → ZMod n} {r : Fin k} (P : ZMod n → Prop)
    (hocc : ∀ z, (∃ l, c l = z) ↔ P z) (hlone : ∀ i, c i = c r → i = r) (y : ZMod n) :
    ∀ z, (∃ l, Function.update c r y l = z) ↔ (z = y ∨ (P z ∧ z ≠ c r)) := by
  intro z
  rw [exists_update_eq_iff]
  constructor
  · rintro (h | ⟨l, hlr, hl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(hocc z).1 ⟨l, hl⟩, fun hz => hlr (hlone l (hl.trans hz))⟩
  · rintro (h | ⟨h, hz⟩)
    · exact Or.inl h
    · right
      obtain ⟨l, hl⟩ := (hocc z).2 h
      exact ⟨l, fun hlr => hz (by rw [← hl, hlr]), hl⟩

/-- Robot `L` is alone on its node. -/
def oms_lone {n k : ℕ} (c : Fin k → ZMod n) (L : Fin k) : Prop := ∀ i, c i = c L → i = L

/-- If `L` is alone on its node (`oms_lone c L`), a different robot `r` (with `hrL : r ≠ L`) moves to a node `y` different from `c L` (with `hy : y ≠ c L`), then `L` is still alone on its node in `Function.update c r y`. -/
theorem oms_lone_keep {n k : ℕ} {c : Fin k → ZMod n} {L r : Fin k} (hL : oms_lone c L)
    (hrL : r ≠ L) {y : ZMod n} (hy : y ≠ c L) : oms_lone (Function.update c r y) L := by
  intro i hi
  rw [Function.update_of_ne (Ne.symm hrL)] at hi
  by_cases hir : i = r
  · rw [hir, Function.update_self] at hi
    exact absurd hi hy
  · rw [Function.update_of_ne hir] at hi
    exact hL i hi

/-- If no robot other than `r` is on `y` (`hy`), then after `Function.update c r y` robot `r` is alone on `y` (`oms_lone (Function.update c r y) r`). -/
theorem oms_lone_move {n k : ℕ} {c : Fin k → ZMod n} {r : Fin k} {y : ZMod n}
    (hy : ∀ i, i ≠ r → c i ≠ y) : oms_lone (Function.update c r y) r := by
  intro i hi
  rw [Function.update_self] at hi
  by_contra hir
  rw [Function.update_of_ne hir] at hi
  exact hy i hir hi

/-- A configuration `c` occupying two distinct nodes `a` and `b` (`ha` and `hb`, with `hab : a ≠ b`) is not gathered: `Gathered c` would force every robot onto one node, contradicting `hab`. -/
theorem oms_ng {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n) (hab : a ≠ b)
    (ha : ∃ l, c l = a) (hb : ∃ l, c l = b) : ¬ Gathered c := fun hg => by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact hab (hi.symm.trans ((hg i j).trans hj))

/-- Exactly the three nodes `a, b, d` are occupied. -/
def oms_occ3 {k : ℕ} (c : Fin k → ZMod 5) (a b d : ZMod 5) : Prop :=
  ∀ y, (∃ l, c l = y) ↔ (y = a ∨ y = b ∨ y = d)

/-- Exactly the two nodes `a, b` are occupied. -/
def oms_occ2 {k : ℕ} (c : Fin k → ZMod 5) (a b : ZMod 5) : Prop :=
  ∀ y, (∃ l, c l = y) ↔ (y = a ∨ y = b)

/-! ### Finite facts on the ring of five nodes -/

/-- Finite facts on `ZMod 5` for the occupied set `{l, l + 2, l + 3}`. From `l`, in either orientation, `l + sign o * z` lies in the set exactly when `z ∈ {0, 2, 3}`; from `l + 2` with orientation `true` exactly when `z ∈ {0, 1, 3}`, with orientation `false` exactly when `z ∈ {0, 2, 4}`; from `l + 3` with orientation `true` exactly when `z ∈ {0, 2, 4}`, with orientation `false` exactly when `z ∈ {0, 1, 3}`. -/
theorem oms_kSig : ∀ l z : ZMod 5,
    (∀ o : Bool, (l + sign o * z = l ∨ l + sign o * z = l + 2 ∨ l + sign o * z = l + 3) ↔
      (z = 0 ∨ z = 2 ∨ z = 3)) ∧
    ((l + 2 + sign true * z = l ∨ l + 2 + sign true * z = l + 2 ∨
      l + 2 + sign true * z = l + 3) ↔ (z = 0 ∨ z = 1 ∨ z = 3)) ∧
    ((l + 2 + sign false * z = l ∨ l + 2 + sign false * z = l + 2 ∨
      l + 2 + sign false * z = l + 3) ↔ (z = 0 ∨ z = 2 ∨ z = 4)) ∧
    ((l + 3 + sign true * z = l ∨ l + 3 + sign true * z = l + 2 ∨
      l + 3 + sign true * z = l + 3) ↔ (z = 0 ∨ z = 2 ∨ z = 4)) ∧
    ((l + 3 + sign false * z = l ∨ l + 3 + sign false * z = l + 2 ∨
      l + 3 + sign false * z = l + 3) ↔ (z = 0 ∨ z = 1 ∨ z = 3)) := by
  decide

/-- Finite facts on `ZMod 5` for the three consecutive nodes `{x - 1, x, x + 1}`. From `x`, in either orientation, `x + sign o * z` lies in the set exactly when `z ∈ {-1, 0, 1}`; from `x - 1` with orientation `true` exactly when `z ∈ {0, 1, 2}`, with orientation `false` exactly when `z ∈ {0, -1, -2}`; from `x + 1` with orientation `false` exactly when `z ∈ {0, 1, 2}`, with orientation `true` exactly when `z ∈ {0, -1, -2}`. -/
theorem oms_k3 : ∀ x z : ZMod 5,
    (∀ o : Bool, (x + sign o * z = x - 1 ∨ x + sign o * z = x ∨ x + sign o * z = x + 1) ↔
      (z = -1 ∨ z = 0 ∨ z = 1)) ∧
    ((x - 1 + sign true * z = x - 1 ∨ x - 1 + sign true * z = x ∨
      x - 1 + sign true * z = x + 1) ↔ (z = 0 ∨ z = 1 ∨ z = 2)) ∧
    ((x - 1 + sign false * z = x - 1 ∨ x - 1 + sign false * z = x ∨
      x - 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = -1 ∨ z = -2)) ∧
    ((x + 1 + sign false * z = x - 1 ∨ x + 1 + sign false * z = x ∨
      x + 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = 1 ∨ z = 2)) ∧
    ((x + 1 + sign true * z = x - 1 ∨ x + 1 + sign true * z = x ∨
      x + 1 + sign true * z = x + 1) ↔ (z = 0 ∨ z = -1 ∨ z = -2)) := by
  decide

/-- Finite facts on `ZMod 5` for the two nodes at distance two, `{x, x + 2}`: from `x` with orientation `true`, `x + sign true * z` lies in the pair exactly when `z ∈ {0, 2}`; from `x + 2` with orientation `false`, `x + 2 + sign false * z` lies in the pair exactly when `z ∈ {0, 2}`. -/
theorem oms_kD : ∀ x z : ZMod 5,
    ((x + sign true * z = x ∨ x + sign true * z = x + 2) ↔ (z = 0 ∨ z = 2)) ∧
    ((x + 2 + sign false * z = x ∨ x + 2 + sign false * z = x + 2) ↔ (z = 0 ∨ z = 2)) := by
  decide

/-- Concrete facts about the starting nodes `0`, `1` and `3` on `ZMod 5`, written relative to the base node `3` (so the occupied set is `{3, 3 + 2, 3 + 3}`): `0 ≠ 1`, each of `0`, `1`, `3` lies in that set, and `0 = 3 + 2` and `1 = 3 + 3`. -/
theorem oms_kstart : (0 : ZMod 5) ≠ 1 ∧
    ((0 : ZMod 5) = 3 ∨ (0 : ZMod 5) = 3 + 2 ∨ (0 : ZMod 5) = 3 + 3) ∧
    ((1 : ZMod 5) = 3 ∨ (1 : ZMod 5) = 3 + 2 ∨ (1 : ZMod 5) = 3 + 3) ∧
    ((3 : ZMod 5) = 3 ∨ (3 : ZMod 5) = 3 + 2 ∨ (3 : ZMod 5) = 3 + 3) ∧
    (0 : ZMod 5) = 3 + 2 ∧ (1 : ZMod 5) = 3 + 3 := by decide

/-- On `ZMod 5`, the node `l - 1` is distinct from each of `l`, `l + 2` and `l + 3`. -/
theorem oms_kne : ∀ l : ZMod 5, l - 1 ≠ l ∧ l - 1 ≠ l + 2 ∧ l - 1 ≠ l + 3 := by decide

/-- On `ZMod 5`, `l` differs from `l + 2` and `l - 1` differs from `l`. These are the distinctness hypotheses fed to `oms_ng` in `oms_ngA` and `oms_ngT` for the occupied pairs `(l, l + 2)` and `(l - 1, l)`. -/
theorem oms_kng : ∀ l : ZMod 5, l ≠ l + 2 ∧ l - 1 ≠ l := by decide

theorem oms_kC3ne : ∀ x : ZMod 5,
    x - 1 ≠ x ∧ x + 1 ≠ x ∧ x + 1 ≠ x - 1 ∧ x + 1 = x - 1 + 2 := by decide

theorem oms_kDne : ∀ x : ZMod 5,
    x ≠ x + 2 ∧ x - 1 ≠ x ∧ x - 1 ≠ x + 2 ∧ x + 3 ≠ x ∧ x + 3 ≠ x + 2 := by decide

theorem oms_kSigMove : ∀ l z : ZMod 5,
    (z = l - 1 ∨ ((z = l ∨ z = l + 2 ∨ z = l + 3) ∧ z ≠ l)) ↔
      (z = l - 2 - 1 ∨ z = l - 2 ∨ z = l - 2 + 1) := by decide

theorem oms_kC3keep : ∀ x z : ZMod 5,
    ((z = x - 1 ∨ (z = x - 1 ∨ z = x ∨ z = x + 1)) ↔ (z = x - 1 ∨ z = x ∨ z = x + 1)) ∧
    ((z = x + 1 ∨ (z = x - 1 ∨ z = x ∨ z = x + 1)) ↔ (z = x - 1 ∨ z = x ∨ z = x + 1)) := by
  decide

theorem oms_kC3vac : ∀ x z : ZMod 5,
    ((z = x - 1 ∨ ((z = x - 1 ∨ z = x ∨ z = x + 1) ∧ z ≠ x)) ↔ (z = x - 1 ∨ z = x - 1 + 2)) ∧
    ((z = x + 1 ∨ ((z = x - 1 ∨ z = x ∨ z = x + 1) ∧ z ≠ x)) ↔ (z = x - 1 ∨ z = x - 1 + 2)) := by
  decide

theorem oms_kDa1 : ∀ x z : ZMod 5,
    (z = x - 1 ∨ ((z = x ∨ z = x + 2) ∧ z ≠ x)) ↔ (z = x - 3 ∨ z = x - 3 + 2) := by decide

theorem oms_kDa2 : ∀ x z : ZMod 5,
    (z = x - 1 ∨ (z = x ∨ z = x + 2)) ↔ (z = x + 2 ∨ z = x + 2 + 2 ∨ z = x + 2 + 3) := by
  decide

theorem oms_kDa3 : ∀ x z : ZMod 5,
    (z = x + 3 ∨ ((z = x ∨ z = x + 2) ∧ z ≠ x + 2)) ↔ (z = x + 3 ∨ z = x + 3 + 2) := by decide

theorem oms_kDa4 : ∀ x z : ZMod 5,
    (z = x + 3 ∨ (z = x ∨ z = x + 2)) ↔ (z = x ∨ z = x + 2 ∨ z = x + 3) := by decide

theorem oms_kDt : ∀ x z : ZMod 5,
    (z = x + 1 ∨ (z = x ∨ z = x + 2)) ↔ (z = x + 1 - 1 ∨ z = x + 1 ∨ z = x + 1 + 1) := by
  decide

/-! ### The moves of the shapes -/

/-- On `{l, l+2, l+3}` a robot of the pair `l+2, l+3` has a frame in which it stays. -/
theorem oms_sig_pair (alg : RingProgram)
    (hS : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (l : ZMod 5) (hocc : oms_occ3 c l (l + 2) (l + 3))
    (r : Fin alg.robots) (hr : c r = l + 2 ∨ c r = l + 3) : ∃ o, oms_step alg c r o = c := by
  have v2t : view .none c (l + 2) true = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 :=
    oms_view c _ true (fun z => z = 0 ∨ z = 1 ∨ z = 3)
      fun z => (hocc _).trans (oms_kSig l z).2.1
  have v2f : view .none c (l + 2) false = fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
    oms_view c _ false (fun z => z = 0 ∨ z = 2 ∨ z = 4)
      fun z => (hocc _).trans (oms_kSig l z).2.2.1
  have v3t : view .none c (l + 3) true = fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
    oms_view c _ true (fun z => z = 0 ∨ z = 2 ∨ z = 4)
      fun z => (hocc _).trans (oms_kSig l z).2.2.2.1
  have v3f : view .none c (l + 3) false = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 :=
    oms_view c _ false (fun z => z = 0 ∨ z = 1 ∨ z = 3)
      fun z => (hocc _).trans (oms_kSig l z).2.2.2.2
  rcases hr with hr | hr <;> rcases hS with h | h
  · exact ⟨true, oms_stay alg c r true (by rw [hr, v2t]; exact h)⟩
  · exact ⟨false, oms_stay alg c r false (by rw [hr, v2f]; exact h)⟩
  · exact ⟨false, oms_stay alg c r false (by rw [hr, v3f]; exact h)⟩
  · exact ⟨true, oms_stay alg c r true (by rw [hr, v3t]; exact h)⟩

/-- On `{l, l+2, l+3}` the lone robot of `l` steps to `l-1`: three consecutive nodes, with it at
an end. -/
theorem oms_sig_lone (alg : RingProgram)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (L : Fin alg.robots) (hL : oms_lone c L)
    (hocc : oms_occ3 c (c L) (c L + 2) (c L + 3)) :
    ∃ o, oms_lone (oms_step alg c L o) L ∧
      oms_occ3 (oms_step alg c L o) (c L - 2 - 1) (c L - 2) (c L - 2 + 1) ∧
      oms_step alg c L o L = c L - 2 + 1 := by
  have hv : ∀ o, view .none c (c L) o = fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
    fun o => oms_view c _ o (fun z => z = 0 ∨ z = 2 ∨ z = 3)
      fun z => (hocc _).trans ((oms_kSig (c L) z).1 o)
  obtain ⟨o, ho⟩ := oms_go alg c L _ hv h3 (c L - 1) (Or.inl rfl)
  refine ⟨o, ?_, ?_, ?_⟩ <;> rw [ho]
  · apply oms_lone_move
    intro i _ hi
    rcases (hocc _).1 ⟨i, hi⟩ with h | h | h
    · exact (oms_kne (c L)).1 h
    · exact (oms_kne (c L)).2.1 h
    · exact (oms_kne (c L)).2.2 h
  · intro z
    rw [oms_vac (fun z => z = c L ∨ z = c L + 2 ∨ z = c L + 3) hocc hL (c L - 1) z]
    exact oms_kSigMove (c L) z
  · rw [Function.update_self]
    ring

/-- On three consecutive nodes an end robot has a frame in which it stays. -/
theorem oms_c3_end (alg : RingProgram)
    (hEs : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (x : ZMod 5) (hocc : oms_occ3 c (x - 1) x (x + 1))
    (r : Fin alg.robots) (hr : c r = x - 1 ∨ c r = x + 1) : ∃ o, oms_step alg c r o = c := by
  have vLt : view .none c (x - 1) true = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
    oms_view c _ true (fun z => z = 0 ∨ z = 1 ∨ z = 2)
      fun z => (hocc _).trans (oms_k3 x z).2.1
  have vLf : view .none c (x - 1) false = fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 :=
    oms_view c _ false (fun z => z = 0 ∨ z = -1 ∨ z = -2)
      fun z => (hocc _).trans (oms_k3 x z).2.2.1
  have vRf : view .none c (x + 1) false = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
    oms_view c _ false (fun z => z = 0 ∨ z = 1 ∨ z = 2)
      fun z => (hocc _).trans (oms_k3 x z).2.2.2.1
  have vRt : view .none c (x + 1) true = fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 :=
    oms_view c _ true (fun z => z = 0 ∨ z = -1 ∨ z = -2)
      fun z => (hocc _).trans (oms_k3 x z).2.2.2.2
  rcases hr with hr | hr <;> rcases hEs with h | h
  · exact ⟨true, oms_stay alg c r true (by rw [hr, vLt]; exact h)⟩
  · exact ⟨false, oms_stay alg c r false (by rw [hr, vLf]; exact h)⟩
  · exact ⟨false, oms_stay alg c r false (by rw [hr, vRf]; exact h)⟩
  · exact ⟨true, oms_stay alg c r true (by rw [hr, vRt]; exact h)⟩

/-- On three consecutive nodes a centre robot can be sent to either end. -/
theorem oms_c3_centre (alg : RingProgram)
    (hSm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (c : Fin alg.robots → ZMod 5) (x : ZMod 5) (hocc : oms_occ3 c (x - 1) x (x + 1))
    (r : Fin alg.robots) (hr : c r = x) (y : ZMod 5) (hy : y = x - 1 ∨ y = x + 1) :
    ∃ o, oms_step alg c r o = Function.update c r y := by
  have hv : ∀ o, view .none c (c r) o = fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
    intro o
    rw [hr]
    exact oms_view c _ o (fun z => z = -1 ∨ z = 0 ∨ z = 1)
      fun z => (hocc _).trans ((oms_k3 x z).1 o)
  exact oms_go alg c r _ hv hSm y (by rw [hr]; exact hy)

/-- On two nodes `x, x+2` the robots see `D = {0,2}` (in the frame facing the other node). -/
theorem oms_Dmove (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (x : ZMod 5)
    (hocc : oms_occ2 c x (x + 2)) (r : Fin alg.robots) (m : Move)
    (hm : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = m) :
    (c r = x → oms_step alg c r true = Function.update c r (x + sign true * m.delta)) ∧
    (c r = x + 2 → oms_step alg c r false =
      Function.update c r (x + 2 + sign false * m.delta)) := by
  have v1 : view .none c x true = fun z => if z = 0 ∨ z = 2 then 1 else 0 :=
    oms_view c _ true (fun z => z = 0 ∨ z = 2) fun z => (hocc _).trans (oms_kD x z).1
  have v2 : view .none c (x + 2) false = fun z => if z = 0 ∨ z = 2 then 1 else 0 :=
    oms_view c _ false (fun z => z = 0 ∨ z = 2) fun z => (hocc _).trans (oms_kD x z).2
  constructor
  · intro hr
    rw [oms_mv alg c r true m (by rw [hr, v1]; exact hm), hr]
  · intro hr
    rw [oms_mv alg c r false m (by rw [hr, v2]; exact hm), hr]

/-! ### `D` stays or moves away: the lone-robot adversary -/

/-- The invariant when `D` does not move toward: a lone robot `L` and one of three shapes. -/
def oms_invA {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ L, oms_lone c L ∧ (oms_occ3 c (c L) (c L + 2) (c L + 3) ∨
    (∃ x, oms_occ3 c (x - 1) x (x + 1) ∧ (c L = x - 1 ∨ c L = x + 1)) ∨
    (∃ x, oms_occ2 c x (x + 2) ∧ (c L = x ∨ c L = x + 2)))

theorem oms_ngA {k : ℕ} {c : Fin k → ZMod 5} (h : oms_invA c) : ¬ Gathered c := by
  obtain ⟨L, -, hsg | ⟨x, hc, -⟩ | ⟨x, hd, -⟩⟩ := h
  · exact oms_ng c _ _ (oms_kng (c L)).1 ((hsg _).2 (Or.inl rfl))
      ((hsg _).2 (Or.inr (Or.inl rfl)))
  · exact oms_ng c _ _ (oms_kng x).2 ((hc _).2 (Or.inl rfl)) ((hc _).2 (Or.inr (Or.inl rfl)))
  · exact oms_ng c _ _ (oms_kng x).1 ((hd _).2 (Or.inl rfl)) ((hd _).2 (Or.inr rfl))

theorem oms_stepA (alg : RingProgram)
    (hS : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hSm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hEs : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay)
    (hD : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .bwd)
    (hthird : ∀ a b : Fin alg.robots, ∃ i, i ≠ a ∧ i ≠ b)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots) (h : oms_invA c) :
    ∃ o, oms_invA (oms_step alg c r o) := by
  obtain ⟨L, hL, hsg | ⟨x, hc, hLx⟩ | ⟨x, hd, hLx⟩⟩ := h
  · rcases (hsg (c r)).1 ⟨r, rfl⟩ with hr | hr | hr
    · rw [hL r hr]
      obtain ⟨o, h1, h2, h4⟩ := oms_sig_lone alg h3 c L hL hsg
      exact ⟨o, L, h1, Or.inr (Or.inl ⟨c L - 2, h2, Or.inr h4⟩)⟩
    · obtain ⟨o, ho⟩ := oms_sig_pair alg hS c (c L) hsg r (Or.inl hr)
      exact ⟨o, by rw [ho]; exact ⟨L, hL, Or.inl hsg⟩⟩
    · obtain ⟨o, ho⟩ := oms_sig_pair alg hS c (c L) hsg r (Or.inr hr)
      exact ⟨o, by rw [ho]; exact ⟨L, hL, Or.inl hsg⟩⟩
  · obtain ⟨n1, n2, n3, n4⟩ := oms_kC3ne x
    rcases (hc (c r)).1 ⟨r, rfl⟩ with hr | hr | hr
    · obtain ⟨o, ho⟩ := oms_c3_end alg hEs c x hc r (Or.inl hr)
      exact ⟨o, by rw [ho]; exact ⟨L, hL, Or.inr (Or.inl ⟨x, hc, hLx⟩)⟩⟩
    · have hrL : r ≠ L := by
        intro h
        rw [h] at hr
        rcases hLx with h' | h'
        · exact n1 (h'.symm.trans hr)
        · exact n2 (h'.symm.trans hr)
      have hcLD : c L = x - 1 ∨ c L = x - 1 + 2 := hLx.imp id (fun h' => h'.trans n4)
      obtain ⟨y, hy, hyL⟩ : ∃ y : ZMod 5, (y = x - 1 ∨ y = x + 1) ∧ y ≠ c L := by
        rcases hLx with h' | h'
        · exact ⟨x + 1, Or.inr rfl, by rw [h']; exact n3⟩
        · exact ⟨x - 1, Or.inl rfl, by rw [h']; exact n3.symm⟩
      obtain ⟨o, ho⟩ := oms_c3_centre alg hSm c x hc r hr y hy
      refine ⟨o, ?_⟩
      rw [ho]
      have hL' : oms_lone (Function.update c r y) L := oms_lone_keep hL hrL hyL
      have hcL : Function.update c r y L = c L := Function.update_of_ne (Ne.symm hrL) _ _
      by_cases hx : ∃ i, i ≠ r ∧ c i = c r
      · refine ⟨L, hL', Or.inr (Or.inl ⟨x, fun z => ?_, by rw [hcL]; exact hLx⟩)⟩
        rw [oms_keep (fun z => z = x - 1 ∨ z = x ∨ z = x + 1) hc hx y z]
        rcases hy with rfl | rfl
        · exact (oms_kC3keep x z).1
        · exact (oms_kC3keep x z).2
      · have hlone : ∀ i, c i = c r → i = r := fun i hi => by
          by_contra hir
          exact hx ⟨i, hir, hi⟩
        refine ⟨L, hL', Or.inr (Or.inr ⟨x - 1, fun z => ?_, by rw [hcL]; exact hcLD⟩)⟩
        rw [oms_vac (fun z => z = x - 1 ∨ z = x ∨ z = x + 1) hc hlone y z, hr]
        rcases hy with rfl | rfl
        · exact (oms_kC3vac x z).1
        · exact (oms_kC3vac x z).2
    · obtain ⟨o, ho⟩ := oms_c3_end alg hEs c x hc r (Or.inr hr)
      exact ⟨o, by rw [ho]; exact ⟨L, hL, Or.inr (Or.inl ⟨x, hc, hLx⟩)⟩⟩
  · obtain ⟨e1, e2, e3, e4, e5⟩ := oms_kDne x
    have hpos := (hd (c r)).1 ⟨r, rfl⟩
    rcases hD with hDs | hDb
    · obtain ⟨m1, m2⟩ := oms_Dmove alg c x hd r .stay hDs
      have q1 : x + sign true * (Move.stay.delta : ZMod 5) = x := by
        show x + 1 * 0 = x
        ring
      have q2 : x + 2 + sign false * (Move.stay.delta : ZMod 5) = x + 2 := by
        show x + 2 + -1 * 0 = x + 2
        ring
      rcases hpos with hr | hr
      · refine ⟨true, ?_⟩
        rw [m1 hr, q1, ← hr, Function.update_eq_self]
        exact ⟨L, hL, Or.inr (Or.inr ⟨x, hd, hLx⟩)⟩
      · refine ⟨false, ?_⟩
        rw [m2 hr, q2, ← hr, Function.update_eq_self]
        exact ⟨L, hL, Or.inr (Or.inr ⟨x, hd, hLx⟩)⟩
    · obtain ⟨m1, m2⟩ := oms_Dmove alg c x hd r .bwd hDb
      have p1 : x + sign true * (Move.bwd.delta : ZMod 5) = x - 1 := by
        show x + 1 * -1 = x - 1
        ring
      have p2 : x + 2 + sign false * (Move.bwd.delta : ZMod 5) = x + 3 := by
        show x + 2 + -1 * -1 = x + 3
        ring
      rcases hpos with hr | hr <;> rcases hLx with hLp | hLp
      · have hrL : r = L := hL r (hr.trans hLp.symm)
        have hlone : ∀ i, c i = c r → i = r := fun i hi =>
          (hL i (hi.trans (hr.trans hLp.symm))).trans hrL.symm
        refine ⟨true, ?_⟩
        rw [m1 hr, p1]
        refine ⟨r, oms_lone_move ?_, Or.inr (Or.inr ⟨x - 3, fun z => ?_, Or.inr ?_⟩)⟩
        · intro i _ hi
          rcases (hd _).1 ⟨i, hi⟩ with h | h
          · exact e2 h
          · exact e3 h
        · rw [oms_vac (fun z => z = x ∨ z = x + 2) hd hlone (x - 1) z, hr]
          exact oms_kDa1 x z
        · rw [Function.update_self]
          ring
      · have hrL : r ≠ L := fun h => e1 (hr.symm.trans ((congrArg c h).trans hLp))
        obtain ⟨i, hir, hiL⟩ := hthird r L
        have hi : c i = c r := by
          rcases (hd (c i)).1 ⟨i, rfl⟩ with h | h
          · rw [h, hr]
          · exact absurd (hL i (h.trans hLp.symm)) hiL
        refine ⟨true, ?_⟩
        rw [m1 hr, p1]
        have hcL : Function.update c r (x - 1) L = x + 2 := by
          rw [Function.update_of_ne (Ne.symm hrL), hLp]
        refine ⟨L, oms_lone_keep hL hrL (by rw [hLp]; exact e3), Or.inl ?_⟩
        rw [hcL]
        intro z
        rw [oms_keep (fun z => z = x ∨ z = x + 2) hd ⟨i, hir, hi⟩ (x - 1) z]
        exact oms_kDa2 x z
      · have hrL : r ≠ L := fun h => e1 (hLp.symm.trans ((congrArg c h).symm.trans hr))
        obtain ⟨i, hir, hiL⟩ := hthird r L
        have hi : c i = c r := by
          rcases (hd (c i)).1 ⟨i, rfl⟩ with h | h
          · exact absurd (hL i (h.trans hLp.symm)) hiL
          · rw [h, hr]
        refine ⟨false, ?_⟩
        rw [m2 hr, p2]
        have hcL : Function.update c r (x + 3) L = x := by
          rw [Function.update_of_ne (Ne.symm hrL), hLp]
        refine ⟨L, oms_lone_keep hL hrL (by rw [hLp]; exact e4), Or.inl ?_⟩
        rw [hcL]
        intro z
        rw [oms_keep (fun z => z = x ∨ z = x + 2) hd ⟨i, hir, hi⟩ (x + 3) z]
        exact oms_kDa4 x z
      · have hrL : r = L := hL r (hr.trans hLp.symm)
        have hlone : ∀ i, c i = c r → i = r := fun i hi =>
          (hL i (hi.trans (hr.trans hLp.symm))).trans hrL.symm
        refine ⟨false, ?_⟩
        rw [m2 hr, p2]
        refine ⟨r, oms_lone_move ?_, Or.inr (Or.inr ⟨x + 3, fun z => ?_, Or.inl ?_⟩)⟩
        · intro i _ hi
          rcases (hd _).1 ⟨i, hi⟩ with h | h
          · exact e4 h
          · exact e5 h
        · rw [oms_vac (fun z => z = x ∨ z = x + 2) hd hlone (x + 3) z, hr]
          exact oms_kDa3 x z
        · rw [Function.update_self]

/-! ### `D` moves toward: the token adversary -/

/-- The invariant when `D` moves toward (`r` is the robot to be activated). -/
def oms_invT {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) : Prop :=
  (∃ L, oms_lone c L ∧ oms_occ3 c (c L) (c L + 2) (c L + 3)) ∨
    (∃ x, oms_occ3 c (x - 1) x (x + 1)) ∨
    (∃ x, oms_occ2 c x (x + 2) ∧ ∃ i, i ≠ r ∧ c i = c r)

theorem oms_ngT {k : ℕ} {c : Fin k → ZMod 5} {r : Fin k} (h : oms_invT c r) :
    ¬ Gathered c := by
  rcases h with ⟨L, -, hsg⟩ | ⟨x, hc⟩ | ⟨x, hd, -⟩
  · exact oms_ng c _ _ (oms_kng (c L)).1 ((hsg _).2 (Or.inl rfl))
      ((hsg _).2 (Or.inr (Or.inl rfl)))
  · exact oms_ng c _ _ (oms_kng x).2 ((hc _).2 (Or.inl rfl)) ((hc _).2 (Or.inr (Or.inl rfl)))
  · exact oms_ng c _ _ (oms_kng x).1 ((hd _).2 (Or.inl rfl)) ((hd _).2 (Or.inr rfl))

theorem oms_stepT (alg : RingProgram)
    (hS : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hSm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hEs : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay)
    (hDf : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (c : Fin alg.robots → ZMod 5) (r r' : Fin alg.robots) (hrr : r' ≠ r) (h : oms_invT c r) :
    ∃ o, oms_invT (oms_step alg c r o) r' := by
  rcases h with ⟨L, hL, hsg⟩ | ⟨x, hc⟩ | ⟨x, hd, hsh⟩
  · rcases (hsg (c r)).1 ⟨r, rfl⟩ with hr | hr | hr
    · rw [hL r hr]
      obtain ⟨o, -, h2, -⟩ := oms_sig_lone alg h3 c L hL hsg
      exact ⟨o, Or.inr (Or.inl ⟨c L - 2, h2⟩)⟩
    · obtain ⟨o, ho⟩ := oms_sig_pair alg hS c (c L) hsg r (Or.inl hr)
      exact ⟨o, by rw [ho]; exact Or.inl ⟨L, hL, hsg⟩⟩
    · obtain ⟨o, ho⟩ := oms_sig_pair alg hS c (c L) hsg r (Or.inr hr)
      exact ⟨o, by rw [ho]; exact Or.inl ⟨L, hL, hsg⟩⟩
  · rcases (hc (c r)).1 ⟨r, rfl⟩ with hr | hr | hr
    · obtain ⟨o, ho⟩ := oms_c3_end alg hEs c x hc r (Or.inl hr)
      exact ⟨o, by rw [ho]; exact Or.inr (Or.inl ⟨x, hc⟩)⟩
    · obtain ⟨y, hy, hyr'⟩ : ∃ y : ZMod 5, (y = x - 1 ∨ y = x + 1) ∧ (c r' ≠ x → y = c r') := by
        by_cases h : c r' = x + 1
        · exact ⟨x + 1, Or.inr rfl, fun _ => h.symm⟩
        · refine ⟨x - 1, Or.inl rfl, fun h' => ?_⟩
          rcases (hc (c r')).1 ⟨r', rfl⟩ with h1 | h1 | h1
          · exact h1.symm
          · exact absurd h1 h'
          · exact absurd h1 h
      obtain ⟨o, ho⟩ := oms_c3_centre alg hSm c x hc r hr y hy
      refine ⟨o, ?_⟩
      rw [ho]
      by_cases hx : ∃ i, i ≠ r ∧ c i = c r
      · refine Or.inr (Or.inl ⟨x, fun z => ?_⟩)
        rw [oms_keep (fun z => z = x - 1 ∨ z = x ∨ z = x + 1) hc hx y z]
        rcases hy with rfl | rfl
        · exact (oms_kC3keep x z).1
        · exact (oms_kC3keep x z).2
      · have hlone : ∀ i, c i = c r → i = r := fun i hi => by
          by_contra hir
          exact hx ⟨i, hir, hi⟩
        refine Or.inr (Or.inr ⟨x - 1, fun z => ?_, r, hrr.symm, ?_⟩)
        · rw [oms_vac (fun z => z = x - 1 ∨ z = x ∨ z = x + 1) hc hlone y z, hr]
          rcases hy with rfl | rfl
          · exact (oms_kC3vac x z).1
          · exact (oms_kC3vac x z).2
        · rw [Function.update_self, Function.update_of_ne hrr]
          exact hyr' fun h => hrr (hlone r' (h.trans hr.symm))
    · obtain ⟨o, ho⟩ := oms_c3_end alg hEs c x hc r (Or.inr hr)
      exact ⟨o, by rw [ho]; exact Or.inr (Or.inl ⟨x, hc⟩)⟩
  · obtain ⟨m1, m2⟩ := oms_Dmove alg c x hd r .fwd hDf
    have p1 : x + sign true * (Move.fwd.delta : ZMod 5) = x + 1 := by
      show x + 1 * 1 = x + 1
      ring
    have p2 : x + 2 + sign false * (Move.fwd.delta : ZMod 5) = x + 1 := by
      show x + 2 + -1 * 1 = x + 1
      ring
    rcases (hd (c r)).1 ⟨r, rfl⟩ with hr | hr
    · refine ⟨true, Or.inr (Or.inl ⟨x + 1, ?_⟩)⟩
      rw [m1 hr, p1]
      intro z
      rw [oms_keep (fun z => z = x ∨ z = x + 2) hd hsh (x + 1) z]
      exact oms_kDt x z
    · refine ⟨false, Or.inr (Or.inl ⟨x + 1, ?_⟩)⟩
      rw [m2 hr, p2]
      intro z
      rw [oms_keep (fun z => z = x ∨ z = x + 2) hd hsh (x + 1) z]
      exact oms_kDt x z

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: OneSMoveStay**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSm : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn3, st⟩
  dsimp only at h5 hn h3 hS hc1 hSm hEs ⊢
  subst h5
  obtain ⟨hall, ⟨i0, j0, hij, hi0, hj0⟩, ⟨b1, hb1⟩, ⟨r3, hr3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt
  have hk1 : 1 < alg.robots := by
    by_contra hcon
    exact hij (Fin.ext (by have := i0.isLt; have := j0.isLt; omega))
  have hib : i0 ≠ b1 := fun h =>
    absurd (hi0.symm.trans ((congrArg (st alg.robots) h).trans hb1)) oms_kstart.1
  have hjb : j0 ≠ b1 := fun h =>
    absurd (hj0.symm.trans ((congrArg (st alg.robots) h).trans hb1)) oms_kstart.1
  have hthird := oms_third hij hib hjb
  have hsig : oms_lone (st alg.robots) r3 ∧
      oms_occ3 (st alg.robots) (st alg.robots r3) (st alg.robots r3 + 2)
        (st alg.robots r3 + 3) := by
    refine ⟨fun i hi => hc1 i r3 (hi.trans hr3) hr3, ?_⟩
    intro y
    rw [hr3]
    constructor
    · rintro ⟨l, rfl⟩
      rcases hall l with h | h | h <;> rw [h]
      · exact oms_kstart.2.1
      · exact oms_kstart.2.2.1
      · exact oms_kstart.2.2.2.1
    · rintro (rfl | rfl | rfl)
      · exact ⟨r3, hr3⟩
      · exact ⟨i0, by rw [hi0]; exact oms_kstart.2.2.2.2.1⟩
      · exact ⟨b1, by rw [hb1]; exact oms_kstart.2.2.2.2.2⟩
  cases hDm : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) with
  | fwd =>
    exact oms_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk (Equiv.refl _)
      (fun t c => oms_invT c ((Equiv.refl (Fin alg.robots)) ⟨t % alg.robots, Nat.mod_lt _ hk⟩))
      (Or.inl ⟨r3, hsig⟩)
      (fun t c hc => oms_stepT alg hS h3 hSm hEs hDm c _ _
        (oms_next hk1 hk (Equiv.refl _) t) hc)
      (fun _ _ hc => oms_ngT hc)
  | stay =>
    exact oms_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk (Equiv.refl _) (fun _ c => oms_invA c)
      ⟨r3, hsig.1, Or.inl hsig.2⟩
      (fun _ c hc => oms_stepA alg hS h3 hSm hEs (Or.inl hDm) hthird c _ hc)
      (fun _ _ hc => oms_ngA hc)
  | bwd =>
    exact oms_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk (Equiv.refl _) (fun _ c => oms_invA c)
      ⟨r3, hsig.1, Or.inl hsig.2⟩
      (fun _ c hc => oms_stepA alg hS h3 hSm hEs (Or.inr hDm) hthird c _ hc)
      (fun _ _ hc => oms_ngA hc)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
