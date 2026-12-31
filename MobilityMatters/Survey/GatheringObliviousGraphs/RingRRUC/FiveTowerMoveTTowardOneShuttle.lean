module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# Five-ring round-robin adversary: three-consecutive ends stay, centre moves, distance-two toward

| source | Lean name | status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, case lemma | `fiveTower_moveT_towardOneShuttle` | PROVED |

Proof (hub task 1537).  Write `C` for the robot on `3`, `A` for the robots on `0` (one of them,
`iA`, is designated) and `B` for the robots on `1`.  Every robot gets a *home*: `4` for `C` and
`iA`, `1` for every other robot.  The round-robin order is `C, A…, B…` (sorted by `Tuple.sort`),
never restarted.  Round `0`: `C` sees `{0, 2, 3}` in both orientations and does not stay, so one
orientation sends it to `4`.  Rounds `1, …, |A|`: the active `A` is the centre of the occupied
nodes `{4, 0, 1}` (view `{0, 1, -1}`, hypothesis `hmiddle`), and the orientation sends it home
(`sh_Q`).  From round `1 + |A|` the configuration is the two towers (every robot at home, both
towers with at least two robots) or the two towers with exactly one robot on `0` (`sh_Inv`).  In
the first, the active robot sees `{0, 2}` and enters `0` (hypothesis `hd`); in the second the robot
on `0` is the centre and goes home, every other robot is an end, sees `{0, 1, 2}` and stays
(hypothesis `hend`) (`sh_inv_step`).  Nodes `4` and `1` stay occupied, so the robots never gather.
The run is defined by the engine's own step (`sh_run`), so the execution's step equations hold by
definition.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The views -/

/-- The view `{0, 2, 3}` of `C`. -/
def sh_V3 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
/-- The view `{0, 2}`: the other tower at distance two. -/
def sh_V2 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 then 1 else 0
/-- The view `{0, 1, -1}` of the centre of three consecutive occupied nodes. -/
def sh_Vc : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0
/-- The view `{0, 1, 2}` of an end of three consecutive occupied nodes. -/
def sh_Ve : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0

/-- The adversary's orientation of robot `j` in the configuration `c`. -/
def sh_orient {k : ℕ} (mv : (ZMod 5 → ℕ) → Move) (home c : Fin k → ZMod 5) (j : Fin k) : Bool :=
  if c j = 3 then decide (mv sh_V3 = .fwd) else
    if c j = 0 then (decide (mv sh_Vc = .fwd) == decide (home j = 1)) else decide (c j = 4)

/-- The run: the robot `π (t mod k)` is activated at round `t` with orientation `sh_orient`. -/
def sh_run (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (home s : Fin alg.robots → ZMod 5) : ℕ → Fin alg.robots → ZMod 5
  | 0 => s
  | t + 1 => fun j => if j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ then
      dest .none alg (sh_run alg hk π home s t)
        (sh_orient (alg.move 5) home (sh_run alg hk π home s t) j) j
    else sh_run alg hk π home s t j

/-- The successor equation for `sh_run`: in round `t + 1` the robot
`π ⟨t % alg.robots, Nat.mod_lt _ hk⟩` is activated, so it moves to
`dest .none alg (sh_run alg hk π home s t)
  (sh_orient (alg.move 5) home (sh_run alg hk π home s t) j) j`, while every
other robot `j` stays at `sh_run alg hk π home s t j`. The hypothesis
`hk : 0 < alg.robots` makes the modulus in the activation index legitimate.
This holds by definition (`rfl`). -/
theorem sh_run_succ (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (home s : Fin alg.robots → ZMod 5) (t : ℕ) (j : Fin alg.robots) :
    sh_run alg hk π home s (t + 1) j = if j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ then
      dest .none alg (sh_run alg hk π home s t)
        (sh_orient (alg.move 5) home (sh_run alg hk π home s t) j) j
    else sh_run alg hk π home s t j := rfl

/-- The invariant: the two towers, possibly with one robot on `0`. -/
def sh_Inv {k : ℕ} (home c : Fin k → ZMod 5) : Prop :=
  (∀ j, c j = home j) ∨ (∃ j0, c j0 = 0 ∧ ∀ j, j ≠ j0 → c j = home j)

/-! ## The two towers -/

/-- Occupied nodes when every robot is at home. Under `hh`, every home is
`4` or `1`; `a4` and `a1` are witnesses with `home a4 = 4` and
`home a1 = 1`; and `hc` says `c j = home j` for every `j`. Hence a node `x`
is occupied in `c` exactly when `x = 4 ∨ x = 1`. -/
theorem sh_occ_home {k : ℕ} (home c : Fin k → ZMod 5) (hh : ∀ j, home j = 4 ∨ home j = 1)
    (a4 a1 : Fin k) (ha4 : home a4 = 4) (ha1 : home a1 = 1) (hc : ∀ j, c j = home j) :
    ∀ x, (∃ j, c j = x) ↔ (x = 4 ∨ x = 1) := by
  intro x; constructor
  · rintro ⟨j, rfl⟩; rw [hc j]; exact hh j
  · rintro (rfl | rfl)
    · exact ⟨a4, (hc a4).trans ha4⟩
    · exact ⟨a1, (hc a1).trans ha1⟩

/-- Occupied nodes when one robot is on `0` and the rest are at home.
Under `hh`, every home is `4` or `1`. There are two distinct witnesses for
each home, `a4 ≠ b4` with `home a4 = home b4 = 4` and `a1 ≠ b1` with
`home a1 = home b1 = 1`, so each tower stays occupied even if `j0` is one
of the witnesses. The distinguished robot satisfies `c j0 = 0`, and
`hc` says `c j = home j` for every `j ≠ j0`. Hence a node `x` is occupied
in `c` exactly when `x = 4 ∨ x = 0 ∨ x = 1`. -/
theorem sh_occ_one {k : ℕ} (home c : Fin k → ZMod 5) (hh : ∀ j, home j = 4 ∨ home j = 1)
    (a4 b4 a1 b1 : Fin k) (ha4 : home a4 = 4) (hb4 : home b4 = 4) (hab4 : a4 ≠ b4)
    (ha1 : home a1 = 1) (hb1 : home b1 = 1) (hab1 : a1 ≠ b1)
    (j0 : Fin k) (h0 : c j0 = 0) (hc : ∀ j, j ≠ j0 → c j = home j) :
    ∀ x, (∃ j, c j = x) ↔ (x = 4 ∨ x = 0 ∨ x = 1) := by
  intro x; constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = j0
    · rw [hj]; exact Or.inr (Or.inl h0)
    · rw [hc j hj]; rcases hh j with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · by_cases h : a4 = j0
      · exact ⟨b4, (hc b4 (fun e => hab4 (h.trans e.symm))).trans hb4⟩
      · exact ⟨a4, (hc a4 h).trans ha4⟩
    · exact ⟨j0, h0⟩
    · by_cases h : a1 = j0
      · exact ⟨b1, (hc b1 (fun e => hab1 (h.trans e.symm))).trans hb1⟩
      · exact ⟨a1, (hc a1 h).trans ha1⟩

/-- In `ZMod 5`, the node `4` is distinct from the node `3`. -/
theorem sh_z43 : ¬ (4 : ZMod 5) = 3 := by decide
/-- In `ZMod 5`, the node `4` is distinct from the node `0`. -/
theorem sh_z40 : ¬ (4 : ZMod 5) = 0 := by decide
/-- In `ZMod 5`, the node `1` is distinct from the node `3`. -/
theorem sh_z13 : ¬ (1 : ZMod 5) = 3 := by decide
/-- In `ZMod 5`, the node `1` is distinct from the node `0`. -/
theorem sh_z10 : ¬ (1 : ZMod 5) = 0 := by decide
/-- In `ZMod 5`, the node `0` is distinct from the node `3`. -/
theorem sh_z03 : ¬ (0 : ZMod 5) = 3 := by decide

/-- Two towers on `4, 1`: a robot of a tower enters the empty node `0`. -/
theorem sh_dest_out (alg : RingProgram) (home c : Fin alg.robots → ZMod 5)
    (hocc : ∀ x, (∃ j, c j = x) ↔ (x = 4 ∨ x = 1)) (hd : alg.move 5 sh_V2 = .fwd)
    (a : Fin alg.robots) (ha : c a = 4 ∨ c a = 1) :
    dest .none alg c (sh_orient (alg.move 5) home c a) a = 0 := by
  rcases ha with h | h
  · have ho : sh_orient (alg.move 5) home c a = true := by
      unfold sh_orient; rw [h, ite_eq_right sh_z43, ite_eq_right sh_z40]; decide
    have hv : view .none c 4 true = sh_V2 := by
      rw [tower5_view_indicator c _ fun x => (hocc x).symm]; funext z; revert z; decide
    unfold dest; rw [ho, h, hv, hd]; decide
  · have ho : sh_orient (alg.move 5) home c a = false := by
      unfold sh_orient; rw [h, ite_eq_right sh_z13, ite_eq_right sh_z10]; decide
    have hv : view .none c 1 false = sh_V2 := by
      rw [tower5_view_indicator c _ fun x => (hocc x).symm]; funext z; revert z; decide
    unfold dest; rw [ho, h, hv, hd]; decide

/-- Two towers and one robot on `0`: a robot of a tower is an end and stays. -/
theorem sh_dest_stay (alg : RingProgram) (home c : Fin alg.robots → ZMod 5)
    (hocc : ∀ x, (∃ j, c j = x) ↔ (x = 4 ∨ x = 0 ∨ x = 1)) (hend : alg.move 5 sh_Ve = .stay)
    (a : Fin alg.robots) (ha : c a = 4 ∨ c a = 1) :
    dest .none alg c (sh_orient (alg.move 5) home c a) a = c a := by
  rcases ha with h | h
  · have ho : sh_orient (alg.move 5) home c a = true := by
      unfold sh_orient; rw [h, ite_eq_right sh_z43, ite_eq_right sh_z40]; decide
    have hv : view .none c 4 true = sh_Ve := by
      rw [tower5_view_indicator c _ fun x => (hocc x).symm]; funext z; revert z; decide
    unfold dest; rw [ho, h, hv, hend]; decide
  · have ho : sh_orient (alg.move 5) home c a = false := by
      unfold sh_orient; rw [h, ite_eq_right sh_z13, ite_eq_right sh_z10]; decide
    have hv : view .none c 1 false = sh_Ve := by
      rw [tower5_view_indicator c _ fun x => (hocc x).symm]; funext z; revert z; decide
    unfold dest; rw [ho, h, hv, hend]; decide

/-- Two towers and one robot on `0`: the robot on `0` is the centre and goes home. -/
theorem sh_dest_in (alg : RingProgram) (home c : Fin alg.robots → ZMod 5)
    (hocc : ∀ x, (∃ j, c j = x) ↔ (x = 4 ∨ x = 0 ∨ x = 1)) (hmid : alg.move 5 sh_Vc ≠ .stay)
    (a : Fin alg.robots) (ha : c a = 0) (hh : home a = 4 ∨ home a = 1) :
    dest .none alg c (sh_orient (alg.move 5) home c a) a = home a := by
  have ho : sh_orient (alg.move 5) home c a =
      (decide (alg.move 5 sh_Vc = .fwd) == decide (home a = 1)) := by
    unfold sh_orient; rw [ha, ite_eq_right sh_z03, ite_eq_left rfl]
  have hv : ∀ o, view .none c 0 o = sh_Vc := by
    intro o; rw [tower5_view_indicator c _ fun x => (hocc x).symm]; funext z; revert o z; decide
  unfold dest; rw [ho, ha, hv]
  rcases hmv : alg.move 5 sh_Vc with _ | _ | _
  · exact absurd hmv hmid
  · rcases hh with h | h <;> rw [h] <;> decide
  · rcases hh with h | h <;> rw [h] <;> decide

/-- One step preserves the two-tower invariant `sh_Inv home c`. The homes
satisfy `hh` (`home j = 4 ∨ home j = 1` for all `j`), with two distinct
witnesses for each home (`a4 ≠ b4`, `a1 ≠ b1`). The program moves
`sh_V2` forward (`hd`), does not stay on `sh_Vc` (`hmid`), and stays on
`sh_Ve` (`hend`). The active robot `a` is updated with `dest` under the
orientation `sh_orient (alg.move 5) home c`, and all other robots keep
their position in `c`. From the all-at-home disjunct, `a` enters the
empty node `0`; from the one-on-`0` disjunct, the robot on `0` returns
home if it is the active one, and every other active robot is an end of
three consecutive occupied nodes and stays. -/
theorem sh_inv_step (alg : RingProgram) (home c : Fin alg.robots → ZMod 5)
    (hh : ∀ j, home j = 4 ∨ home j = 1)
    (a4 b4 a1 b1 : Fin alg.robots) (ha4 : home a4 = 4) (hb4 : home b4 = 4) (hab4 : a4 ≠ b4)
    (ha1 : home a1 = 1) (hb1 : home b1 = 1) (hab1 : a1 ≠ b1)
    (hd : alg.move 5 sh_V2 = .fwd) (hmid : alg.move 5 sh_Vc ≠ .stay)
    (hend : alg.move 5 sh_Ve = .stay)
    (hI : sh_Inv home c) (a : Fin alg.robots) :
    sh_Inv home (fun j => if j = a then
      dest .none alg c (sh_orient (alg.move 5) home c j) j else c j) := by
  rcases hI with hc | ⟨j0, h0, hc⟩
  · have hocc := sh_occ_home home c hh a4 a1 ha4 ha1 hc
    right
    refine ⟨a, ?_, fun j hj => ?_⟩
    · show (if a = a then _ else _) = _
      rw [ite_eq_left rfl]
      exact sh_dest_out alg home c hocc hd a (by rw [hc a]; exact hh a)
    · show (if j = a then _ else _) = _
      rw [ite_eq_right hj]; exact hc j
  · have hocc := sh_occ_one home c hh a4 b4 a1 b1 ha4 hb4 hab4 ha1 hb1 hab1 j0 h0 hc
    by_cases haj : a = j0
    · left
      intro j
      show (if j = a then _ else _) = _
      by_cases hj : j = a
      · rw [ite_eq_left hj]
        exact sh_dest_in alg home c hocc hmid j (by rw [hj, haj]; exact h0) (hh j)
      · rw [ite_eq_right hj]; exact hc j (fun e => hj (e.trans haj.symm))
    · right
      refine ⟨j0, ?_, fun j hj => ?_⟩
      · show (if j0 = a then _ else _) = _
        rw [ite_eq_right (Ne.symm haj)]; exact h0
      · show (if j = a then _ else _) = _
        by_cases hja : j = a
        · rw [ite_eq_left hja, sh_dest_stay alg home c hocc hend j (by rw [hc j hj]; exact hh j)]
          exact hc j hj
        · rw [ite_eq_right hja]; exact hc j hj

/-! ## The first block: `C`, then every `A` -/

/-- The positions in rounds `0, …, f`: `C` on `3`, then on `4`; an `A` on `0` until its place of
the order is reached, then at home; every `B` on `1`. -/
def sh_Q {k : ℕ} (s home : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod 5 :=
  if s j = 3 then (if t = 0 then 3 else 4) else
    if s j = 0 then (if (π.symm j).val < t then home j else 0) else 1

/-- At round `0`, `sh_Q s home π 0` is the starting configuration `s`. The
hypothesis `hsall` restricts each start `s j` to `0`, `1` or `3`; a robot
starting on `3` is still on `3` at round `0`, a robot starting on `0` has
not yet been activated (its `(π.symm j).val < 0` is false), and a robot
starting on `1` is on `1`. -/
theorem sh_Q_zero {k : ℕ} (s home : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (hsall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) : sh_Q s home π 0 = s := by
  funext j; unfold sh_Q
  rcases hsall j with h | h | h
  · rw [ite_eq_right (show ¬ s j = 3 by rw [h]; exact sh_z03), ite_eq_left h,
      ite_eq_right (Nat.not_lt_zero _), h]
  · rw [ite_eq_right (show ¬ s j = 3 by rw [h]; exact sh_z13),
      ite_eq_right (show ¬ s j = 0 by rw [h]; exact sh_z10), h]
  · rw [ite_eq_left h, ite_eq_left rfl, h]

/-- A robot that is not the one activated in round `t` does not change
position in `sh_Q`. The hypothesis `hs3` identifies the start `3` with
activation position `0` in the order `π`, and `htk : t < k` makes
`π ⟨t, htk⟩` the activated robot; `hj` excludes `j` from being that robot.
Hence `(π.symm j).val ≠ t`, so the activation threshold in the definition
of `sh_Q` for a robot starting on `0` does not cross between `t` and
`t + 1`, and a robot starting on `3` is already past round `0`. -/
theorem sh_Q_idle {k : ℕ} (s home : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0) (t : ℕ) (htk : t < k) (j : Fin k)
    (hj : j ≠ π ⟨t, htk⟩) : sh_Q s home π (t + 1) j = sh_Q s home π t j := by
  have hpj : (π.symm j).val ≠ t := fun h => hj (by
    rw [← Equiv.apply_symm_apply π j]; congr 1; exact Fin.ext h)
  unfold sh_Q
  by_cases h3 : s j = 3
  · have := (hs3 j).1 h3
    have ht0 : ¬ t = 0 := by omega
    have ht1 : ¬ t + 1 = 0 := by omega
    rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right ht0, ite_eq_right ht1]
  · rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h0 : s j = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      by_cases hl : (π.symm j).val < t
      · have hl' : (π.symm j).val < t + 1 := by omega
        rw [ite_eq_left hl, ite_eq_left hl']
      · have hl' : ¬ (π.symm j).val < t + 1 := by omega
        rw [ite_eq_right hl, ite_eq_right hl']
    · rw [ite_eq_right h0, ite_eq_right h0]

/-- Round `0` of the first block: the first activated robot moves to `4`.
The starts satisfy `hsall` (each is `0`, `1` or `3`) and `hs3` (the robot
with start `3` is exactly the first in the order `π`), and `h0`, `h1`
and `h3e` witness that all three start nodes are occupied. The program
does not stay on the view `sh_V3` seen from `3` (`h3`), and `hk` makes
`π ⟨0, hk⟩` the first activated robot. Its `dest` under `sh_orient` from
`s` therefore equals `sh_Q s home π 1 (π ⟨0, hk⟩)`, namely `4`. -/
theorem sh_Q_step0 (alg : RingProgram) (s home : Fin alg.robots → ZMod 5)
    (π : Equiv.Perm (Fin alg.robots)) (hsall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0)
    (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1) (h3e : ∃ j, s j = 3)
    (h3 : alg.move 5 sh_V3 ≠ .stay) (hk : 0 < alg.robots) :
    dest .none alg s (sh_orient (alg.move 5) home s (π ⟨0, hk⟩)) (π ⟨0, hk⟩) =
      sh_Q s home π 1 (π ⟨0, hk⟩) := by
  have hc : s (π ⟨0, hk⟩) = 3 := (hs3 _).2 (by simp)
  have hocc : ∀ x, (∃ j, s j = x) ↔ (x = 0 ∨ x = 1 ∨ x = 3) := by
    intro x; constructor
    · rintro ⟨j, rfl⟩; exact hsall j
    · rintro (rfl | rfl | rfl) <;> assumption
  have hview : ∀ o, view .none s 3 o = sh_V3 := by
    intro o; rw [tower5_view_indicator s _ (fun x => (hocc x).symm) 3 o]; funext z; revert o z; decide
  have ho : sh_orient (alg.move 5) home s (π ⟨0, hk⟩) = decide (alg.move 5 sh_V3 = .fwd) := by
    unfold sh_orient; rw [ite_eq_left hc]
  have hq : sh_Q s home π 1 (π ⟨0, hk⟩) = 4 := by
    unfold sh_Q; rw [ite_eq_left hc, ite_eq_right one_ne_zero]
  rw [hq, ho]
  unfold dest
  rw [hc, hview]
  rcases hm : alg.move 5 sh_V3 with _ | _ | _
  · exact absurd hm h3
  · decide
  · decide

theorem sh_Q_stepA {f : ℕ} (alg : RingProgram) (s home : Fin alg.robots → ZMod 5)
    (π : Equiv.Perm (Fin alg.robots))
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0)
    (hs0 : ∀ j, s j = 0 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f))
    (hh : ∀ j, home j = 4 ∨ home j = 1)
    (jB : Fin alg.robots) (hB : s jB = 1) (hmid : alg.move 5 sh_Vc ≠ .stay)
    (t : ℕ) (h1t : 1 ≤ t) (htf : t < f) (htk : t < alg.robots) :
    dest .none alg (sh_Q s home π t)
      (sh_orient (alg.move 5) home (sh_Q s home π t) (π ⟨t, htk⟩)) (π ⟨t, htk⟩) =
      sh_Q s home π (t + 1) (π ⟨t, htk⟩) := by
  have hpl : (π.symm (π ⟨t, htk⟩)).val = t := by simp
  have hsa : s (π ⟨t, htk⟩) = 0 := (hs0 _).2 (by rw [hpl]; omega)
  have hn3 : ¬ s (π ⟨t, htk⟩) = 3 := by rw [hsa]; exact sh_z03
  have hlt0 : ¬ (π.symm (π ⟨t, htk⟩)).val < t := by omega
  have hlt1 : (π.symm (π ⟨t, htk⟩)).val < t + 1 := by omega
  have ht0 : ¬ t = 0 := by omega
  have hQt : sh_Q s home π t (π ⟨t, htk⟩) = 0 := by
    unfold sh_Q; rw [ite_eq_right hn3, ite_eq_left hsa, ite_eq_right hlt0]
  have hQt1 : sh_Q s home π (t + 1) (π ⟨t, htk⟩) = home (π ⟨t, htk⟩) := by
    unfold sh_Q; rw [ite_eq_right hn3, ite_eq_left hsa, ite_eq_left hlt1]
  have hocc : ∀ x, (∃ j, sh_Q s home π t j = x) ↔ (x = 4 ∨ x = 0 ∨ x = 1) := by
    intro x; constructor
    · rintro ⟨j, rfl⟩
      unfold sh_Q
      by_cases h3 : s j = 3
      · rw [ite_eq_left h3, ite_eq_right ht0]; exact Or.inl rfl
      · rw [ite_eq_right h3]
        by_cases h0 : s j = 0
        · rw [ite_eq_left h0]
          by_cases hl : (π.symm j).val < t
          · rw [ite_eq_left hl]; rcases hh j with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rw [ite_eq_right hl]; exact Or.inr (Or.inl rfl)
        · rw [ite_eq_right h0]; exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨π ⟨0, by omega⟩, ?_⟩
        have h3 : s (π ⟨0, by omega⟩) = 3 := (hs3 _).2 (by simp)
        unfold sh_Q; rw [ite_eq_left h3, ite_eq_right ht0]
      · exact ⟨π ⟨t, htk⟩, hQt⟩
      · refine ⟨jB, ?_⟩
        have hn3 : ¬ s jB = 3 := by rw [hB]; exact sh_z13
        have hn0 : ¬ s jB = 0 := by rw [hB]; exact sh_z10
        unfold sh_Q; rw [ite_eq_right hn3, ite_eq_right hn0]
  rw [hQt1]
  exact sh_dest_in alg home _ hocc hmid _ hQt (hh _)

theorem sh_Q_home {k f : ℕ} (s home : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (hf1 : 1 ≤ f)
    (hsall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (hs0 : ∀ j, s j = 0 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f))
    (hhome3 : ∀ j, s j = 3 → home j = 4) (hhome1 : ∀ j, s j = 1 → home j = 1) (j : Fin k) :
    sh_Q s home π f j = home j := by
  unfold sh_Q
  rcases hsall j with h | h | h
  · rw [ite_eq_right (show ¬ s j = 3 by rw [h]; exact sh_z03), ite_eq_left h, ite_eq_left ((hs0 j).1 h).2]
  · rw [ite_eq_right (show ¬ s j = 3 by rw [h]; exact sh_z13),
      ite_eq_right (show ¬ s j = 0 by rw [h]; exact sh_z10), hhome1 j h]
  · have hf0 : ¬ f = 0 := by omega
    rw [ite_eq_left h, ite_eq_right hf0, hhome3 j h]

/-! ## The main lemma -/

theorem fiveTower_moveT_towardOneShuttle (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hc : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hd : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hmiddle : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) ≠ .stay)
    (hend : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    (hend' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn3, st⟩
  dsimp only at h5 hn h3 hc hd hmiddle hend hend' ⊢
  subst h5
  set s : Fin alg.robots → ZMod 5 := st alg.robots with hsdef
  obtain ⟨hsall, ⟨iA, iA', hiA, hA, hA'⟩, ⟨jB, hB⟩, ⟨jC, hC⟩⟩ := hn
  have h3' : alg.move 5 sh_V3 ≠ .stay := h3
  have hd' : alg.move 5 sh_V2 = .fwd := hd
  have hmid : alg.move 5 sh_Vc ≠ .stay := hmiddle
  have hend1 : alg.move 5 sh_Ve = .stay := hend
  have hk0 : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) iA.isLt
  have n3 : ¬ s jB = 3 := by rw [hB]; exact sh_z13
  have n0 : ¬ s jB = 0 := by rw [hB]; exact sh_z10
  -- the order `C, A…, B…`
  let κ : Fin alg.robots → ℕ := fun j => if s j = 3 then 0 else if s j = 0 then 1 else 2
  have hκ2 : ∀ j, κ j ≤ 2 := fun j => by
    show (if s j = 3 then 0 else if s j = 0 then 1 else 2) ≤ 2; split_ifs <;> omega
  let π := Tuple.sort κ
  have hmono : Monotone (κ ∘ π) := Tuple.monotone_sort κ
  have hjeq : ∀ j, π ⟨(π.symm j).val, (π.symm j).isLt⟩ = j := fun j => by simp
  have hex : ∃ i, ∃ h : i < alg.robots, κ (π ⟨i, h⟩) = 2 := by
    refine ⟨(π.symm jB).val, (π.symm jB).isLt, ?_⟩
    rw [hjeq]; show (if s jB = 3 then 0 else if s jB = 0 then 1 else 2) = 2
    rw [ite_eq_right n3, ite_eq_right n0]
  classical
  let f := Nat.find hex
  obtain ⟨hfk, hfspec⟩ : ∃ h : f < alg.robots, κ (π ⟨f, h⟩) = 2 := Nat.find_spec hex
  have hlt : ∀ i (h : i < alg.robots), i < f → κ (π ⟨i, h⟩) ≠ 2 := fun i h hi hκ =>
    Nat.find_min hex hi ⟨h, hκ⟩
  have hge : ∀ i (h : i < alg.robots), f ≤ i → κ (π ⟨i, h⟩) = 2 := fun i h hi =>
    le_antisymm (hκ2 _) (hfspec ▸ hmono (show (⟨f, hfk⟩ : Fin alg.robots) ≤ ⟨i, h⟩ from hi))
  have hκ0 : κ (π ⟨0, hk0⟩) = 0 := by
    have := hmono (show (⟨0, hk0⟩ : Fin alg.robots) ≤ π.symm jC from Nat.zero_le _)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    have hκC : κ jC = 0 := by
      show (if s jC = 3 then 0 else if s jC = 0 then 1 else 2) = 0; rw [ite_eq_left hC]
    omega
  have hC0 : s (π ⟨0, hk0⟩) = 3 := by
    by_contra hne
    have : κ (π ⟨0, hk0⟩) ≠ 0 := by
      show (if s _ = 3 then 0 else if s _ = 0 then 1 else 2) ≠ 0
      rw [ite_eq_right hne]; split_ifs <;> omega
    exact this hκ0
  have hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0 := by
    intro j; constructor
    · intro h; rw [hc j (π ⟨0, hk0⟩) h hC0]; simp
    · intro h
      have : j = π ⟨0, hk0⟩ := by rw [← hjeq j]; congr 1; exact Fin.ext h
      rw [this]; exact hC0
  have hs0 : ∀ j, s j = 0 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f) := by
    intro j
    have hκj : κ j = if s j = 3 then 0 else if s j = 0 then 1 else 2 := rfl
    have hκp : κ (π ⟨(π.symm j).val, (π.symm j).isLt⟩) = κ j := by rw [hjeq]
    constructor
    · intro h
      have h13 : ¬ s j = 3 := by rw [h]; exact sh_z03
      have hp0 : (π.symm j).val ≠ 0 := fun h0 => h13 ((hs3 j).2 h0)
      refine ⟨by omega, ?_⟩
      by_contra hp
      have := hge _ (π.symm j).isLt (by omega)
      rw [hκp, hκj, ite_eq_right h13, ite_eq_left h] at this; omega
    · rintro ⟨hp1, hpf⟩
      have h13 : ¬ s j = 3 := fun h => by rw [(hs3 j).1 h] at hp1; omega
      have := hlt _ (π.symm j).isLt hpf
      rw [hκp, hκj, ite_eq_right h13] at this
      by_contra h1; rw [ite_eq_right h1] at this; exact this rfl
  have hf2 : 2 ≤ f := by have := (hs0 iA).1 hA; omega
  -- homes
  obtain ⟨home, hhome⟩ : ∃ home : Fin alg.robots → ZMod 5,
      ∀ j, home j = if s j = 3 ∨ j = iA then 4 else 1 := ⟨_, fun _ => rfl⟩
  have hh : ∀ j, home j = 4 ∨ home j = 1 := fun j => by
    rw [hhome]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hhome3 : ∀ j, s j = 3 → home j = 4 := fun j h => by rw [hhome, ite_eq_left (Or.inl h)]
  have hhome1 : ∀ j, s j = 1 → home j = 1 := fun j h => by
    rw [hhome, ite_eq_right]
    rintro (h' | h')
    · rw [h] at h'; exact sh_z13 h'
    · rw [h', hA] at h; exact sh_z10 h.symm
  have hiA4 : home iA = 4 := by rw [hhome, ite_eq_left (Or.inr rfl)]
  have hC4 : home jC = 4 := hhome3 jC hC
  have hiA'1 : home iA' = 1 := by
    rw [hhome, ite_eq_right]
    rintro (h' | h')
    · rw [hA'] at h'; exact sh_z03 h'
    · exact hiA h'.symm
  have hB1 : home jB = 1 := hhome1 jB hB
  have hCA : jC ≠ iA := fun e => by rw [e, hA] at hC; exact sh_z03 hC
  have hA'B : iA' ≠ jB := fun e => by rw [e, hB] at hA'; exact sh_z10 hA'
  have hQf : ∀ j, sh_Q s home π f j = home j :=
    sh_Q_home s home π (by omega) hsall hs0 hhome3 hhome1
  -- the run
  have hmain : ∀ t, (t ≤ f → sh_run alg hk0 π home s t = sh_Q s home π t) ∧
      (f ≤ t → sh_Inv home (sh_run alg hk0 π home s t)) := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ => (sh_Q_zero s home π hsall).symm, fun h => absurd h (by omega)⟩
    | succ t ih =>
      have hA1 : t + 1 ≤ f → sh_run alg hk0 π home s (t + 1) = sh_Q s home π (t + 1) := by
        intro ht
        have hPt := ih.1 (by omega)
        have htk : t < alg.robots := by omega
        have hact : (π ⟨t % alg.robots, Nat.mod_lt _ hk0⟩ : Fin alg.robots) = π ⟨t, htk⟩ := by
          congr 1; exact Fin.ext (Nat.mod_eq_of_lt htk)
        funext j
        rw [sh_run_succ, hPt, hact]
        by_cases hj : j = π ⟨t, htk⟩
        · rw [ite_eq_left hj, hj]
          by_cases h0 : t = 0
          · subst h0
            rw [sh_Q_zero s home π hsall]
            exact sh_Q_step0 alg s home π hsall hs3 ⟨iA, hA⟩ ⟨jB, hB⟩ ⟨jC, hC⟩ h3' hk0
          · exact sh_Q_stepA alg s home π hs3 hs0 hh jB hB hmid t (by omega) (by omega) htk
        · rw [ite_eq_right hj]
          exact (sh_Q_idle s home π hs3 t htk j hj).symm
      refine ⟨hA1, fun ht => ?_⟩
      by_cases hft : t + 1 = f
      · rw [hA1 (by omega), hft]
        exact Or.inl hQf
      · have hI := ih.2 (by omega)
        rw [show sh_run alg hk0 π home s (t + 1) = _ from
          funext fun j => sh_run_succ alg hk0 π home s t j]
        exact sh_inv_step alg home _ hh jC iA iA' jB hC4 hiA4 hCA hiA'1 hB1 hA'B hd' hmid
          hend1 hI _
  have hng : ∀ t, ¬ Gathered (sh_run alg hk0 π home s t) := by
    intro t hg
    by_cases ht : t ≤ f
    · rw [(hmain t).1 ht] at hg
      have e := hg jC jB
      have q1 : sh_Q s home π t jB = 1 := by unfold sh_Q; rw [ite_eq_right n3, ite_eq_right n0]
      have q3 : sh_Q s home π t jC = 3 ∨ sh_Q s home π t jC = 4 := by
        unfold sh_Q; rw [ite_eq_left hC]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [q1] at e
      rcases q3 with q | q <;> rw [q] at e <;> revert e <;> decide
    · rcases (hmain t).2 (by omega) with hc' | ⟨j0, h0, hc'⟩
      · obtain ⟨a, ha⟩ := (sh_occ_home home _ hh jC jB hC4 hB1 hc' 4).2 (Or.inl rfl)
        obtain ⟨b, hb⟩ := (sh_occ_home home _ hh jC jB hC4 hB1 hc' 1).2 (Or.inr rfl)
        have e := hg a b; rw [ha, hb] at e; revert e; decide
      · have hocc := sh_occ_one home _ hh jC iA iA' jB hC4 hiA4 hCA hiA'1 hB1 hA'B j0 h0 hc'
        obtain ⟨a, ha⟩ := (hocc 4).2 (Or.inl rfl)
        obtain ⟨b, hb⟩ := (hocc 1).2 (Or.inr (Or.inr rfl))
        have e := hg a b; rw [ha, hb] at e; revert e; decide
  refine ⟨{ pos := sh_run alg hk0 π home s
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk0⟩}
            orient := fun t j => sh_orient (alg.move 5) home (sh_run alg hk0 π home s t) j
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, not_gathers_of_forall hng⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk0⟩ := hj
    rw [hm, sh_run_succ, ite_eq_left hj']
  · have hj' : j ≠ π ⟨t % alg.robots, Nat.mod_lt _ hk0⟩ := hj
    rw [sh_run_succ, ite_eq_right hj']
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk0
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk0⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk0⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk0⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk0⟩ : Fin alg.robots) = j from Fin.ext htj]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
