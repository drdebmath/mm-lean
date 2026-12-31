module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSStayOut, two or more robots on `1`

Piece of hub task 1426 (`RingRRUC.fiveTowerMoveS_oneSStayOut`, [Navarra2025Oblivious] Theorem III.3,
p.5), itself a piece of 1402.  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at
least two robots on `0`, at least TWO on `1` (`hb`), exactly one on `3` (`hc1`); no multiplicity
detection, sequential round robin (ONE cyclic order for the whole run, chosen by the adversary;
orientation free per activation).  Views (frame `z`, node `p + sign o * z`): `V1 = {0,1,3}`,
`V2 = {0,2,4}` (robots on `0` and `1`; one of them stays, `hS`), `V3 = {0,2,3}` (robot on `3`, moves,
`h3`), centre view `S = {-1,0,1}` stays (`hSc`), end views `E = {0,1,2}` move `bwd` and
`E' = {0,-1,-2}` move `fwd` (`hEo`, `hE'o`): an end robot of three consecutive nodes always steps outward.
The case of exactly one robot on `1` is proved in `RingRRUC/FiveTowerMoveSOneSStayOut.lean` (the tower
never moves and the two single robots cycle through `{1,3}`, `{1,4}`, `{2,4}`).
Why two or more on `1` is different: the robot on `3` must move (to `4` or `2`), and before it is
activated again every robot of the end group (`1` or `0`) is activated in the three consecutive nodes,
and the first one steps outward; with two or more robots in that group four nodes become occupied
(e.g. `4, 0, 1, 2`, hole `3`), whose views `{0,1,2,3}`, `{0,2,3,4}` (next to the hole) and
`{0,1,2,4}`, `{0,1,3,4}` (two from the hole) are not constrained by the hypotheses: split by the
rule's answers on them.  The sibling from-start theorems cannot be chained after a prefix (the order
is fixed from round 0).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5, case OneSStayOut with two or more robots on `1` | `fiveTowerMoveS_oneSStayOut_many` | PROVED (any team, any round-robin order) |

Adversary (`osm_inv`, `osm_step`): keep AT LEAST THREE OCCUPIED NODES.  One activation changes one
robot's node, so from four or five occupied nodes at least three remain, whatever the rule answers on
the four- and five-node views (no split by them is needed).  With exactly three occupied nodes the
moving robot is alone on its node only if the move could empty it; the 5-ring has two shapes of three
nodes: three consecutive nodes (centre `S` stays, ends `E`/`E'` step outward to an empty node) and the
tower shape `{0,1,3}` (the isolated robot can only step to an empty node; a pair robot sees `V1` or
`V2` by the choice of orientation and one of them stays, `hS`).  So the adversary's orientation
always keeps three occupied nodes, the robots are never all on one node, and the order is arbitrary.
The hypotheses `h3`, `hc1`, `hb` and the robots on `0` beyond the first are not needed.
-/

/-- The view, in frame `o`, of a robot at `p` when exactly `p`, `p + a`, `p + b` are occupied. -/
def osm_V {n : ℕ} (o : Bool) (a b : ZMod n) : ZMod n → ℕ :=
  fun z => if sign o * z = 0 ∨ sign o * z = a ∨ sign o * z = b then 1 else 0

/-- With three occupied nodes `p`, `p + a`, `p + b`, the robot on `p` can be given a frame in
which it does not step onto `p + a` or `p + b`. -/
private theorem osm_key {n : ℕ} (h5 : n = 5) (M : (ZMod n → ℕ) → Move)
    (hS : (M (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      M (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hSc : M (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hEo : M (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE'o : M (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (a b : ZMod n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ o, sign o * (M (osm_V o a b)).delta ≠ a ∧ sign o * (M (osm_V o a b)).delta ≠ b := by
  subst h5
  have use : ∀ (o : Bool) (a b : ZMod 5) (m : Move), M (osm_V o a b) = m →
      (sign o * (m.delta : ZMod 5) ≠ a ∧ sign o * (m.delta : ZMod 5) ≠ b) →
      ∃ o, sign o * (M (osm_V o a b)).delta ≠ a ∧ sign o * (M (osm_V o a b)).delta ≠ b :=
    fun o _ _ m h h' => ⟨o, by rw [h]; exact h'⟩
  have any : ∀ (a b : ZMod 5), (∀ m : Move, sign true * (m.delta : ZMod 5) ≠ a ∧
      sign true * (m.delta : ZMod 5) ≠ b) →
      ∃ o, sign o * (M (osm_V o a b)).delta ≠ a ∧ sign o * (M (osm_V o a b)).delta ≠ b :=
    fun _ _ h => ⟨true, h _⟩
  have e12 : M (osm_V true 1 2) = .bwd := by
    rw [← hEo]; congr 1; funext z; revert z; decide
  have e21 : M (osm_V true 2 1) = .bwd := by
    rw [← hEo]; congr 1; funext z; revert z; decide
  have e34 : M (osm_V true 3 4) = .fwd := by
    rw [← hE'o]; congr 1; funext z; revert z; decide
  have e43 : M (osm_V true 4 3) = .fwd := by
    rw [← hE'o]; congr 1; funext z; revert z; decide
  have e14 : M (osm_V true 1 4) = .stay := by
    rw [← hSc]; congr 1; funext z; revert z; decide
  have e41 : M (osm_V true 4 1) = .stay := by
    rw [← hSc]; congr 1; funext z; revert z; decide
  have hA : ∀ x : ZMod 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases hS with hS | hS
  · have f13 : M (osm_V true 1 3) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    have f31 : M (osm_V true 3 1) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    have f24 : M (osm_V false 2 4) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    have f42 : M (osm_V false 4 2) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    rcases hA a ha with rfl | rfl | rfl | rfl <;> rcases hA b hb with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact use _ _ _ _ e12 (by decide)
      | exact use _ _ _ _ e21 (by decide)
      | exact use _ _ _ _ e34 (by decide)
      | exact use _ _ _ _ e43 (by decide)
      | exact use _ _ _ _ e14 (by decide)
      | exact use _ _ _ _ e41 (by decide)
      | exact use _ _ _ _ f13 (by decide)
      | exact use _ _ _ _ f31 (by decide)
      | exact use _ _ _ _ f24 (by decide)
      | exact use _ _ _ _ f42 (by decide)
      | exact any _ _ (fun m => by cases m <;> decide)
  · have f13 : M (osm_V false 1 3) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    have f31 : M (osm_V false 3 1) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    have f24 : M (osm_V true 2 4) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    have f42 : M (osm_V true 4 2) = .stay := by
      rw [← hS]; congr 1; funext z; revert z; decide
    rcases hA a ha with rfl | rfl | rfl | rfl <;> rcases hA b hb with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact use _ _ _ _ e12 (by decide)
      | exact use _ _ _ _ e21 (by decide)
      | exact use _ _ _ _ e34 (by decide)
      | exact use _ _ _ _ e43 (by decide)
      | exact use _ _ _ _ e14 (by decide)
      | exact use _ _ _ _ e41 (by decide)
      | exact use _ _ _ _ f13 (by decide)
      | exact use _ _ _ _ f31 (by decide)
      | exact use _ _ _ _ f24 (by decide)
      | exact use _ _ _ _ f42 (by decide)
      | exact any _ _ (fun m => by cases m <;> decide)

/-- The invariant: at least three occupied nodes. -/
def osm_inv {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ x y z : Fin k, c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z

/-- The activated robot `j` is one of three robots on distinct nodes. -/
private theorem osm_stepX {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (hS : (alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hSc : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hEo : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE'o : alg.move n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    {c : Fin alg.robots → ZMod n} {j y z : Fin alg.robots}
    (hjy : c j ≠ c y) (hjz : c j ≠ c z) (hyz : c y ≠ c z) :
    ∃ o, osm_inv (Function.update c j (dest .none alg c o j)) := by
  classical
  have hyj : y ≠ j := fun h => hjy (by rw [h])
  have hzj : z ≠ j := fun h => hjz (by rw [h])
  by_cases h4 : ∃ e, c e ≠ c j ∧ c e ≠ c y ∧ c e ≠ c z
  · obtain ⟨e, hej, hey, hez⟩ := h4
    have hej' : e ≠ j := fun h => hej (by rw [h])
    refine ⟨true, y, z, e, ?_⟩
    rw [Function.update_of_ne hyj, Function.update_of_ne hzj, Function.update_of_ne hej']
    exact ⟨hyz, Ne.symm hey, Ne.symm hez⟩
  push Not at h4
  have hP : ∀ x, (x - c j = 0 ∨ x - c j = c y - c j ∨ x - c j = c z - c j) ↔ ∃ i, c i = x := by
    intro x
    rw [sub_eq_zero, sub_left_inj, sub_left_inj]
    constructor
    · rintro (h | h | h) <;> exact ⟨_, h.symm⟩
    · rintro ⟨i, rfl⟩
      by_cases h1 : c i = c j
      · exact Or.inl h1
      by_cases h1' : c i = c y
      · exact Or.inr (Or.inl h1')
      exact Or.inr (Or.inr (h4 i h1 h1'))
  have hview : ∀ o, view .none c (c j) o = osm_V o (c y - c j) (c z - c j) := by
    intro o
    rw [tower5_view_indicator c _ hP]
    funext z'
    simp only [osm_V, add_sub_cancel_left]
  obtain ⟨o, ha, hb⟩ := osm_key h5 (alg.move n) hS hSc hEo hE'o (c y - c j) (c z - c j)
    (sub_ne_zero.mpr (Ne.symm hjy)) (sub_ne_zero.mpr (Ne.symm hjz))
    (fun h => hyz (sub_left_inj.mp h))
  refine ⟨o, j, y, z, ?_⟩
  rw [Function.update_self, Function.update_of_ne hyj, Function.update_of_ne hzj]
  unfold dest
  rw [hview o]
  exact ⟨fun h => ha (eq_sub_iff_add_eq'.mpr h), fun h => hb (eq_sub_iff_add_eq'.mpr h), hyz⟩

/-- Every activation, with a suitable frame, keeps three occupied nodes. -/
private theorem osm_step {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (hS : (alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hSc : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hEo : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE'o : alg.move n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    {c : Fin alg.robots → ZMod n} (hI : osm_inv c) (j : Fin alg.robots) :
    ∃ o, osm_inv (Function.update c j (dest .none alg c o j)) := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hI
  by_cases hjx : j = x
  · subst hjx
    exact osm_stepX h5 alg hS hSc hEo hE'o hxy hxz hyz
  by_cases hjy : j = y
  · subst hjy
    exact osm_stepX h5 alg hS hSc hEo hE'o (Ne.symm hxy) hyz hxz
  by_cases hjz : j = z
  · subst hjz
    exact osm_stepX h5 alg hS hSc hEo hE'o (Ne.symm hxz) (Ne.symm hyz) hxy
  refine ⟨true, x, y, z, ?_⟩
  rw [Function.update_of_ne (Ne.symm hjx), Function.update_of_ne (Ne.symm hjy),
    Function.update_of_ne (Ne.symm hjz)]
  exact ⟨hxy, hxz, hyz⟩

/-- On the 5-ring (`n = 5`), the numerals `0`, `1` and `3` used for the tower start are pairwise distinct in `ZMod n`: `(0 : ZMod n) ≠ 1`, `(0 : ZMod n) ≠ 3` and `(1 : ZMod n) ≠ 3`. -/
private theorem osm_numerals : ∀ n, n = 5 →
    (0 : ZMod n) ≠ 1 ∧ (0 : ZMod n) ≠ 3 ∧ (1 : ZMod n) ≠ 3 := by
  rintro n rfl
  decide

/-- The robot activated at round `t` in the round-robin order `π` on `Fin k` (with `0 < k`): `π ⟨t % k, _⟩`, so the order cycles through the robots, wrapping after `k` rounds. -/
def osm_act {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- The robot positions over time for the program `alg`, starting from `c0`, under the round-robin order `π` (with `0 < alg.robots`) and the orientation choice `orient`. At round `0` the positions are `c0`; at each step `t + 1`, only the robot `osm_act hk π t` moves, to `dest .none alg` evaluated at the current positions with the orientation `orient t (osm_pos … t) (osm_act hk π t)`; all other robots keep their positions. -/
noncomputable def osm_pos {n : ℕ} (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (c0 : Fin alg.robots → ZMod n)
    (orient : ℕ → (Fin alg.robots → ZMod n) → Fin alg.robots → Bool) :
    ℕ → Fin alg.robots → ZMod n
  | 0 => c0
  | t + 1 => Function.update (osm_pos alg hk π c0 orient t) (osm_act hk π t)
      (dest .none alg (osm_pos alg hk π c0 orient t)
        (orient t (osm_pos alg hk π c0 orient t) (osm_act hk π t)) (osm_act hk π t))

/-- The execution of `alg` on the instance `w` under the axes `axes`, given `hm` (no multiplicity detection), `hs` (sequential scheduler) and `ho` (round-robin order), the nonemptiness `hk` of the robot set, the round-robin permutation `π` and the orientation choice `orient`. Its positions are `osm_pos` started from `w.start alg.robots`, exactly the robot `osm_act hk π t` is active at round `t`, and its orientation at round `t` is `orient t` applied to the current positions; the remaining fields witness the start, the active/idle steps and round-robin fairness. -/
noncomputable def osm_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin) (alg : RingProgram)
    (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (orient : ℕ → (Fin alg.robots → ZMod w.n) → Fin alg.robots → Bool) :
    Execution axes w alg where
  pos := osm_pos alg hk π (w.start alg.robots) orient
  active t := {osm_act hk π t}
  orient t := orient t (osm_pos alg hk π (w.start alg.robots) orient t)
  start := rfl
  step_active t j hj := by
    rw [Set.mem_singleton_iff] at hj
    subst j
    rw [hm, osm_pos, Function.update_self]
  step_idle t j hj := by
    rw [osm_pos, Function.update_of_ne (show j ≠ osm_act hk π t from hj)]
  sched := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
    · intro a t
      obtain ⟨u, htu, hu⟩ := rrSchedule_fair _ hk (π.symm a) t
      have hu' : (⟨u % alg.robots, Nat.mod_lt u hk⟩ : Fin alg.robots) = π.symm a := by
        exact (Set.mem_singleton_iff.mp hu).symm
      exact ⟨u, htu, by simp [osm_act, hu']⟩
    · change ({osm_act hk π t} : Set (Fin alg.robots)) = {π j}
      rw [osm_act, show (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) = j from Fin.ext htj]

/-- The adversary's orientation: keep the invariant if the frame `true` does, else `false`. -/
noncomputable def osm_orient {n : ℕ} (alg : RingProgram) :
    ℕ → (Fin alg.robots → ZMod n) → Fin alg.robots → Bool :=
  fun _ c j => by
    classical
    exact if osm_inv (Function.update c j (dest .none alg c true j)) then true else false

/-- If some orientation `o` keeps `osm_inv` after moving robot `j` from configuration `c` under `alg` (that is, `osm_inv (Function.update c j (dest .none alg c o j))`), then the orientation chosen by `osm_orient alg t c j` — `true` when that orientation keeps `osm_inv`, and `false` otherwise — also keeps `osm_inv` after the same move. -/
private theorem osm_orient_spec {n : ℕ} (alg : RingProgram) (t : ℕ)
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots)
    (hex : ∃ o, osm_inv (Function.update c j (dest .none alg c o j))) :
    osm_inv (Function.update c j (dest .none alg c (osm_orient alg t c j) j)) := by
  obtain ⟨o, ho⟩ := hex
  by_cases h : osm_inv (Function.update c j (dest .none alg c true j))
  · have e : osm_orient alg t c j = true := by simp [osm_orient, h]
    rw [e]
    exact h
  · have e : osm_orient alg t c j = false := by simp [osm_orient, h]
    rw [e]
    cases o
    · exact ho
    · exact absurd ho h

/-- **The 5-ring tower start, case OneSStayOut with two or more robots on `1`**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSStayOut_many (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hEo : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd) (hE'o : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hb : ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- not needed: three occupied nodes are kept whatever the robot on `3` does or how many robots
  -- stand on `1` or `3`
  have _unused := And.intro h3 (And.intro hc1 hb)
  obtain ⟨_, ⟨i0, _, _, hi0, _⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hn
  obtain ⟨h01, h03, h13⟩ := osm_numerals w.n h5
  have hk : 0 < alg.robots := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hI0 : osm_inv (w.start alg.robots) :=
    ⟨i0, u, v, by rw [hi0, hu]; exact h01, by rw [hi0, hv]; exact h03, by rw [hu, hv]; exact h13⟩
  let e := osm_exec axes hm hs ho alg w hk (Equiv.refl _) (osm_orient alg)
  have hinv : ∀ t, osm_inv (e.pos t) := by
    intro t
    induction t with
    | zero => exact hI0
    | succ t ih =>
      change osm_inv (osm_pos alg hk (Equiv.refl _) (w.start alg.robots) (osm_orient alg) (t + 1))
      rw [osm_pos]
      exact osm_orient_spec alg t _ _ (osm_step h5 alg hS hSc hEo hE'o ih _)
  refine ⟨e, fun hG => ?_⟩
  obtain ⟨t, ht⟩ := hG.gathered
  obtain ⟨x, y, _, hxy, _, _⟩ := hinv t
  exact hxy (ht x y)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
