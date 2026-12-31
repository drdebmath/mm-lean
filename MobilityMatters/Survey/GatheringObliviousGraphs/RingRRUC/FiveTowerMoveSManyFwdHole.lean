module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FweExecCommon

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyFwd: sub-case Hole

Piece of hub task 1432 (`RingRRUC.fiveTowerMoveS_manyFwd`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least
one on `1`, at least two on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run; orientation free per activation).  Start views: `V1 = {0,1,3}`, `V2 = {0,2,4}`
(pair robots, one of them stays: `hS`), `V3 = {0,2,3}` (robot on `3`, moves: `h3`, either side).
Views of a four-node state (hole `h`, no multiplicity), in the frame of the robot: `F1 = {z ≠ -1}`
(hole right behind), `F1' = {z ≠ 1}` (hole right ahead), `F2 = {z ≠ -2}`, `F2' = {z ≠ 2}`.  A robot
next to the hole (an *end*, `h ± 1`) sees `F1` or `F1'`; a robot at distance two (*inner*, `h ± 2`) sees
`F2` or `F2'` (the adversary picks the orientation).  `hF1`: an end robot can always be sent inward.

Sub-case: an end robot can be sent into the hole (`F1' = fwd`) and an inner robot can be made to stay.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub task 1524).  The adversary uses the identity round-robin order and keeps the
invariant `mfh_inv`: either a **tower state** (occupied nodes `T, T+2, T+3`, at least two robots on
`T`) or a **four-node state** (exactly one empty node `h`).  In the tower state the pair robots stay
(`hS`) and a robot on `T` steps to `T + 1` (`h3`; `T` stays occupied), which gives the four-node
state with hole `T + 4`.  In a four-node state an inner robot stays (`hI`), an end robot sharing its
node with another robot steps inward onto an occupied inner node (`hF1`), and the last robot of an
end steps into the hole (`hE`), so the hole moves to its old node.  Every reachable configuration
occupies at least three nodes, so the run never gathers.  Any team, any order of activations;
PROVED.  Source → Lean: [Navarra2025Oblivious] Theorem III.3 (p.5), this sub-case →
`fiveTowerMoveS_manyFwd_hole`, PROVED. -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def mfh_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem mfh_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (mfh_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos :=
  fec_exec axes hm hs ho alg w hk π Inv h0 hstep hng

/-- If robot `r` in configuration `c`, under orientation `o` and no multiplicity detection, has `alg.move n (view .none c (c r) o) = .stay`, then the activation `mfh_step alg c r o` leaves the whole configuration unchanged. -/
theorem mfh_step_stay (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (r : Fin alg.robots) (o : Bool) (h : alg.move n (view .none c (c r) o) = .stay) :
    mfh_step alg c r o = c := by
  unfold mfh_step dest
  rw [h]
  show Function.update c r (c r + sign o * 0) = c
  rw [mul_zero, add_zero, Function.update_eq_self]

/-- If the no-multiplicity view of robot `r` under orientation `o` is the indicator `fun z => if z = a then 0 else 1` (`hv`), and `alg` moves forward on that view (`hmv`), then `mfh_step alg c r o` updates only `r`, sending it from `c r` to `c r + sign o * (Move.fwd.delta : ZMod 5)`. -/
theorem mfh_step_to (alg : RingProgram) {c : Fin alg.robots → ZMod 5} {r : Fin alg.robots}
    {o : Bool} {a : ZMod 5} (hv : view .none c (c r) o = fun z => if z = a then 0 else 1)
    (hmv : alg.move 5 (fun z => if z = a then 0 else 1) = .fwd) :
    mfh_step alg c r o = Function.update c r (c r + sign o * (Move.fwd.delta : ZMod 5)) := by
  unfold mfh_step dest
  rw [hv, hmv]

/-- Two different robots on `x`. -/
def mfh_two {k n : ℕ} (c : Fin k → ZMod n) (x : ZMod n) : Prop :=
  ∃ i j, i ≠ j ∧ c i = x ∧ c j = x

/-! ### Facts on the 5-ring -/

/-- For every orientation `o` and base node `T` on the 5-ring, a relative offset `z` lands in the tower occupied set `{T, T + 2, T + 3}` after the signed displacement `T + sign o * z` exactly when `z ∈ {0, 2, 3}`. This is the view calculation for a robot on `T`. -/
theorem mfh_dV3 : ∀ (o : Bool) (T z : ZMod 5),
    (T + sign o * z = T ∨ T + sign o * z = T + 2 ∨ T + sign o * z = T + 3) ↔
      (z = 0 ∨ z = 2 ∨ z = 3) := by decide

/-- The four conjuncts give, for a robot at `T + 2` with orientations `true` and `false`, and for a robot at `T + 3` with orientations `false` and `true`, when the signed displacement from its node lands in the tower occupied set `{T, T + 2, T + 3}`. The respective offset sets are `{0, 1, 3}`, `{0, 2, 4}`, `{0, 1, 3}` and `{0, 2, 4}`. -/
theorem mfh_dP : ∀ T z : ZMod 5,
    ((T + 2 + sign true * z = T ∨ T + 2 + sign true * z = T + 2 ∨ T + 2 + sign true * z = T + 3) ↔
      (z = 0 ∨ z = 1 ∨ z = 3)) ∧
    ((T + 2 + sign false * z = T ∨ T + 2 + sign false * z = T + 2 ∨
        T + 2 + sign false * z = T + 3) ↔ (z = 0 ∨ z = 2 ∨ z = 4)) ∧
    ((T + 3 + sign false * z = T ∨ T + 3 + sign false * z = T + 2 ∨
        T + 3 + sign false * z = T + 3) ↔ (z = 0 ∨ z = 1 ∨ z = 3)) ∧
    ((T + 3 + sign true * z = T ∨ T + 3 + sign true * z = T + 2 ∨ T + 3 + sign true * z = T + 3) ↔
      (z = 0 ∨ z = 2 ∨ z = 4)) := by decide

/-- On the 5-ring, `T + 2 ≠ T` and `T + 3 ≠ T`. Moreover `z` is either `T + 1` or one of the tower nodes `T, T + 2, T + 3` exactly when `z ≠ T + 4`; thus `T + 4` is the unique node outside both the tower set and the step target `T + 1`. -/
theorem mfh_dT : ∀ T : ZMod 5, T + 2 ≠ T ∧ T + 3 ≠ T ∧
    ∀ z : ZMod 5, (z = T + 1 ∨ (z = T ∨ z = T + 2 ∨ z = T + 3)) ↔ z ≠ T + 4 := by decide

/-- In a four-node state with hole `h`, each of the eight conjuncts says, for an end position `h + 1` or `h + 4` and an inner position `h + 2` or `h + 3` and the stated orientation, that the signed displacement from that position misses the hole `h` exactly when the offset `z` avoids the corresponding hole offset (`-1`, `1`, `-2` or `2`). -/
theorem mfh_dF : ∀ h z : ZMod 5,
    (h + 1 + sign true * z ≠ h ↔ ¬ z = -1) ∧ (h + 1 + sign false * z ≠ h ↔ ¬ z = 1) ∧
    (h + 4 + sign false * z ≠ h ↔ ¬ z = -1) ∧ (h + 4 + sign true * z ≠ h ↔ ¬ z = 1) ∧
    (h + 2 + sign true * z ≠ h ↔ ¬ z = -2) ∧ (h + 2 + sign false * z ≠ h ↔ ¬ z = 2) ∧
    (h + 3 + sign false * z ≠ h ↔ ¬ z = -2) ∧ (h + 3 + sign true * z ≠ h ↔ ¬ z = 2) := by
  decide

/-- Forward steps from the end positions around hole `h`: from `h + 1`, orientation `true` goes to `h + 2` and orientation `false` goes to `h`; from `h + 4`, orientation `false` goes to `h + 3` and orientation `true` goes to `h`. The remaining conjuncts record that `h + 2`, `h + 3` and `h + 1` are all different from `h`, and that `h + 1 ≠ h + 2`. -/
theorem mfh_dM : ∀ h : ZMod 5,
    h + 1 + sign true * (Move.fwd.delta : ZMod 5) = h + 2 ∧
    h + 1 + sign false * (Move.fwd.delta : ZMod 5) = h ∧
    h + 4 + sign false * (Move.fwd.delta : ZMod 5) = h + 3 ∧
    h + 4 + sign true * (Move.fwd.delta : ZMod 5) = h ∧
    h + 2 ≠ h ∧ h + 3 ≠ h ∧ h + 1 ≠ h ∧ h + 1 ≠ h + 2 := by decide

/-- Every node `y` of the 5-ring different from `h` is one of the four successive nodes `h + 1`, `h + 2`, `h + 3`, `h + 4`. -/
theorem mfh_dpos : ∀ h y : ZMod 5, y ≠ h → y = h + 1 ∨ y = h + 2 ∨ y = h + 3 ∨ y = h + 4 := by
  decide

/-! ### The invariant -/

/-- The adversary's invariant: a tower state or a four-node state. -/
def mfh_inv (k : ℕ) (c : Fin k → ZMod 5) : Prop :=
  (∃ T : ZMod 5, (∀ y, (∃ l, c l = y) ↔ (y = T ∨ y = T + 2 ∨ y = T + 3)) ∧ mfh_two c T) ∨
  (∃ h : ZMod 5, ∀ y, (∃ l, c l = y) ↔ y ≠ h)

/-- A configuration satisfying the invariant `mfh_inv k c` — a tower state occupying `T, T + 2, T + 3`, or a four-node state occupying every node except one hole `h` — is not gathered: in both cases at least three distinct nodes are occupied. -/
theorem mfh_ng {k : ℕ} {c : Fin k → ZMod 5} (hc : mfh_inv k c) : ¬ Gathered c := by
  intro hg
  rcases hc with ⟨T, hocc, -⟩ | ⟨h, hocc⟩
  · obtain ⟨i, hi⟩ := (hocc T).2 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hocc (T + 2)).2 (Or.inr (Or.inl rfl))
    exact (mfh_dT T).1 (hj.symm.trans ((hg j i).trans hi))
  · obtain ⟨i, hi⟩ := (hocc (h + 1)).2 (mfh_dM h).2.2.2.2.2.2.1
    obtain ⟨j, hj⟩ := (hocc (h + 2)).2 (mfh_dM h).2.2.2.2.1
    exact (mfh_dM h).2.2.2.2.2.2.2 (hi.symm.trans ((hg i j).trans hj))

/-- A robot sharing its node moves onto another occupied node: the hole stays. -/
theorem mfh_occ_keep {k : ℕ} (c : Fin k → ZMod 5) (h : ZMod 5)
    (hocc : ∀ y, (∃ l, c l = y) ↔ y ≠ h) (r : Fin k) (d : ZMod 5) (hd : d ≠ h)
    (hmore : ∃ l, l ≠ r ∧ c l = c r) :
    ∀ y, (∃ l, Function.update c r d l = y) ↔ y ≠ h := by
  intro y
  rw [exists_update_eq_iff]
  constructor
  · rintro (hy | ⟨l, -, hl⟩)
    · rw [hy]; exact hd
    · exact (hocc y).1 ⟨l, hl⟩
  · intro hy
    by_cases hyr : y = c r
    · rw [hyr]; exact Or.inr hmore
    · obtain ⟨l, hl⟩ := (hocc y).2 hy
      exact Or.inr ⟨l, fun e => hyr (by rw [← hl, e]), hl⟩

/-- The last robot of a node steps into the hole: the hole moves to its old node. -/
theorem mfh_occ_hole {k : ℕ} (c : Fin k → ZMod 5) (h : ZMod 5)
    (hocc : ∀ y, (∃ l, c l = y) ↔ y ≠ h) (r : Fin k)
    (hone : ¬ ∃ l, l ≠ r ∧ c l = c r) :
    ∀ y, (∃ l, Function.update c r h l = y) ↔ y ≠ c r := by
  intro y
  rw [exists_update_eq_iff]
  constructor
  · rintro (hy | ⟨l, hlr, hl⟩)
    · rw [hy]; exact fun e => (hocc (c r)).1 ⟨r, rfl⟩ e.symm
    · intro e; exact hone ⟨l, hlr, hl.trans e⟩
  · intro hy
    by_cases hyh : y = h
    · exact Or.inl hyh
    · obtain ⟨l, hl⟩ := (hocc y).2 hyh
      exact Or.inr ⟨l, fun e => hy (by rw [← hl, e]), hl⟩

/-- If `c` occupies exactly the nodes different from the hole `h` (`hocc`), and the signed displacement `c r + sign o * z` misses `h` exactly when `z ≠ a` (`hd`), then robot `r`'s no-multiplicity view under orientation `o` is `fun z => if z = a then 0 else 1`: the offset `a` points at the hole and every other offset is occupied. -/
theorem mfh_view4 {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) (o : Bool) (h a : ZMod 5)
    (hocc : ∀ y, (∃ l, c l = y) ↔ y ≠ h) (hd : ∀ z, c r + sign o * z ≠ h ↔ ¬ z = a) :
    view .none c (c r) o = fun z => if z = a then 0 else 1 := by
  rw [view_eq_ite_of_iff c (c r) o (fun z => ¬ z = a) (fun z => by rw [hocc]; exact hd z)]
  funext z
  by_cases hz : z = a <;> simp [hz]

/-- The adversary step preserves the invariant. The hypotheses describe `alg` on the relevant views on the 5-ring: `h3` says the tower view `V3` (occupied offsets `0, 2, 3`) does not stay; `hS` says a pair robot stays on one of its two possible views; `hF1` says an end robot moves forward on the view with the hole at offset `-1`; `hE` says an end robot moves forward on the view with the hole at offset `1`; and `hI` says an inner robot stays on one of its two possible views. For every configuration `c` with `hc : mfh_inv alg.robots c` and every active robot `r`, some orientation `o` makes `mfh_step alg c r o` again satisfy `mfh_inv`. -/
theorem mfh_step_ok (alg : RingProgram)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hE : alg.move 5 (fun z => if z = 1 then 0 else 1) = .fwd)
    (hI : alg.move 5 (fun z => if z = -2 then 0 else 1) = .stay ∨
      alg.move 5 (fun z => if z = 2 then 0 else 1) = .stay)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots) (hc : mfh_inv alg.robots c) :
    ∃ o, mfh_inv alg.robots (mfh_step alg c r o) := by
  rcases hc with ⟨T, hocc, h2T⟩ | ⟨h, hocc⟩
  · -- tower state
    have hTinv : mfh_inv alg.robots c := Or.inl ⟨T, hocc, h2T⟩
    have hrp : c r = T ∨ c r = T + 2 ∨ c r = T + 3 := (hocc _).1 ⟨r, rfl⟩
    rcases hrp with hcr | hcr | hcr
    · -- a tower robot steps to `T + 1`
      have hV3 : ∀ o, view .none c (c r) o = fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
        fun o => view_eq_ite_of_iff c (c r) o _ (fun z => by rw [hocc, hcr]; exact mfh_dV3 o T z)
      have hoth : ∀ z, (∃ l, l ≠ r ∧ c l = z) ↔ (z = T ∨ z = T + 2 ∨ z = T + 3) := by
        intro z
        constructor
        · rintro ⟨l, -, hl⟩; exact (hocc z).1 ⟨l, hl⟩
        · intro hz
          rcases hz with rfl | hz
          · obtain ⟨i, j, hij, hi, hj⟩ := h2T
            by_cases hir : i = r
            · exact ⟨j, fun e => hij (hir.trans e.symm), hj⟩
            · exact ⟨i, hir, hi⟩
          · obtain ⟨l, hl⟩ := (hocc z).2 (Or.inr hz)
            refine ⟨l, fun e => ?_, hl⟩
            rw [e, hcr] at hl
            rcases hz with rfl | rfl
            · exact (mfh_dT T).1 hl.symm
            · exact (mfh_dT T).2.1 hl.symm
      obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ h3 T (T + 1) (Or.inr rfl)
      refine ⟨o, Or.inr ⟨T + 4, fun z => ?_⟩⟩
      have hst : mfh_step alg c r o = Function.update c r (T + 1) := by
        unfold mfh_step dest
        rw [hV3 o, hcr, ho]
      rw [hst, exists_update_eq_iff, hoth]
      exact (mfh_dT T).2.2 z
    · -- a pair robot on `T + 2` stays
      rcases hS with hV | hV
      · refine ⟨true, ?_⟩
        rw [mfh_step_stay alg c r true (by
          rw [view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 1 ∨ z = 3)
            (fun z => by rw [hocc, hcr]; exact (mfh_dP T z).1)]; exact hV)]
        exact hTinv
      · refine ⟨false, ?_⟩
        rw [mfh_step_stay alg c r false (by
          rw [view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = 2 ∨ z = 4)
            (fun z => by rw [hocc, hcr]; exact (mfh_dP T z).2.1)]; exact hV)]
        exact hTinv
    · -- a pair robot on `T + 3` stays
      rcases hS with hV | hV
      · refine ⟨false, ?_⟩
        rw [mfh_step_stay alg c r false (by
          rw [view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = 1 ∨ z = 3)
            (fun z => by rw [hocc, hcr]; exact (mfh_dP T z).2.2.1)]; exact hV)]
        exact hTinv
      · refine ⟨true, ?_⟩
        rw [mfh_step_stay alg c r true (by
          rw [view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 2 ∨ z = 4)
            (fun z => by rw [hocc, hcr]; exact (mfh_dP T z).2.2.2)]; exact hV)]
        exact hTinv
  · -- four-node state with hole `h`
    have hrh : c r ≠ h := (hocc _).1 ⟨r, rfl⟩
    have hend : ∀ (oin oout : Bool) (din : ZMod 5),
        view .none c (c r) oin = (fun z => if z = -1 then 0 else 1) →
        view .none c (c r) oout = (fun z => if z = 1 then 0 else 1) →
        c r + sign oin * (Move.fwd.delta : ZMod 5) = din → din ≠ h →
        c r + sign oout * (Move.fwd.delta : ZMod 5) = h →
        ∃ o, mfh_inv alg.robots (mfh_step alg c r o) := by
      intro oin oout din hv1 hv2 hd1 hdin hd2
      by_cases hmore : ∃ l, l ≠ r ∧ c l = c r
      · refine ⟨oin, Or.inr ⟨h, ?_⟩⟩
        rw [mfh_step_to alg hv1 hF1, hd1]
        exact mfh_occ_keep c h hocc r din hdin hmore
      · refine ⟨oout, Or.inr ⟨c r, ?_⟩⟩
        rw [mfh_step_to alg hv2 hE, hd2]
        exact mfh_occ_hole c h hocc r hmore
    have hin : ∀ (o2 o2' : Bool),
        view .none c (c r) o2 = (fun z => if z = -2 then 0 else 1) →
        view .none c (c r) o2' = (fun z => if z = 2 then 0 else 1) →
        ∃ o, mfh_inv alg.robots (mfh_step alg c r o) := by
      intro o2 o2' hv hv'
      rcases hI with hI | hI
      · exact ⟨o2, by
          rw [mfh_step_stay alg c r o2 (by rw [hv]; exact hI)]; exact Or.inr ⟨h, hocc⟩⟩
      · exact ⟨o2', by
          rw [mfh_step_stay alg c r o2' (by rw [hv']; exact hI)]; exact Or.inr ⟨h, hocc⟩⟩
    obtain ⟨m1, m2, m3, m4, n2, n3, -, -⟩ := mfh_dM h
    rcases mfh_dpos h (c r) hrh with hcr | hcr | hcr | hcr
    · exact hend true false (h + 2)
        (mfh_view4 c r true h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).1))
        (mfh_view4 c r false h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.1))
        (by rw [hcr]; exact m1) n2 (by rw [hcr]; exact m2)
    · exact hin true false
        (mfh_view4 c r true h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.2.2.2.1))
        (mfh_view4 c r false h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.2.2.2.2.1))
    · exact hin false true
        (mfh_view4 c r false h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.2.2.2.2.2.1))
        (mfh_view4 c r true h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.2.2.2.2.2.2))
    · exact hend false true (h + 3)
        (mfh_view4 c r false h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.2.1))
        (mfh_view4 c r true h _ hocc (fun z => by rw [hcr]; exact (mfh_dF h z).2.2.2.1))
        (by rw [hcr]; exact m3) n3 (by rw [hcr]; exact m4)

/-- The start is a tower state on `3` (pair nodes `0 = 3 + 2`, `1 = 3 + 3`). -/
theorem mfh_init {k : ℕ} (s : Fin k → ZMod 5)
    (hn : (∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) ∧ (∃ i j, i ≠ j ∧ s i = 0 ∧ s j = 0) ∧
      (∃ j, s j = 1) ∧ (∃ j, s j = 3))
    (hc2 : ∃ i j, i ≠ j ∧ s i = 3 ∧ s j = 3) : mfh_inv k s := by
  have e2 : (3 : ZMod 5) + 2 = 0 := by decide
  have e3 : (3 : ZMod 5) + 3 = 1 := by decide
  obtain ⟨hall, h0, ⟨j1, hj1⟩, ⟨j3, hj3⟩⟩ := hn
  refine Or.inl ⟨3, fun y => ?_, hc2⟩
  rw [e2, e3]
  constructor
  · rintro ⟨l, rfl⟩
    rcases hall l with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (rfl | rfl | rfl)
    · exact ⟨j3, hj3⟩
    · obtain ⟨i, -, -, hi, -⟩ := h0; exact ⟨i, hi⟩
    · exact ⟨j1, hj1⟩

/-- **ManyFwd, sub-case Hole** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyFwd_hole (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hE : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd) (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay ∨ alg.move w.n (fun z => if z = 2 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn3, st⟩ := w
  change n = 5 at h5
  subst h5
  have hk : 0 < alg.robots := by
    obtain ⟨i, -, -, -, -⟩ := hc2
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact mfh_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk (Equiv.refl _) (fun _ c => mfh_inv alg.robots c)
    (mfh_init _ hn hc2) (fun _ c hc => mfh_step_ok alg h3 hS hF1 hE hI c _ hc)
    (fun _ _ hc => mfh_ng hc)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
