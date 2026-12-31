module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFFour3
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFStart
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFCtr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFF1f
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFFat
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFFdt
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFF1t
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFF2f
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFF2t
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFTct
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFTbf
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFTaf
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFTbt
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFDat
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFDaf
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFDbf
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFDbt
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, EndAway: StayDistIn

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_StayDistIn` → PROVED.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Three consecutive occupied nodes** `a, a+1, a+2`.

Proof of `fiveTower_moveA_endAway_StayDistIn` (hub task 1545). The round-robin order starts
with a tower robot `r` on `0`, which moves `0 → 4` (view `{0,1,3}`, `bwd`, `h1`); the occupied
nodes are then the four nodes `3, 4, 0, 1`. At every later round `t` the adversary keeps the
invariant `SiInv c (act t)`: four or three consecutive occupied nodes, or two occupied nodes at
distance two where the node of the robot activated in round `t` holds another robot too.
On four nodes an end robot is forced one step toward the inner node on its side (`hE1`, `hE2`),
which leaves four or three consecutive occupied nodes, and an inner robot gets a staying frame
(`hIs`). On three consecutive nodes both ends get a staying frame (`hceStay`) and the centre
robot is forced to move (`hctrMoves`); the two frames send it to the two ends. If the centre
holds another robot, three consecutive nodes remain; if it is alone, it is sent onto the end of
its round-robin successor (a different robot: the team has two robots or more), so two nodes at
distance two remain and the successor shares its node. The successor, activated next, moves one
step toward the other node (`hdistIn`, views `{0,2}` and `{0,3}`), onto the empty middle, and its
old node keeps the other robot: three consecutive nodes again. No shape is gathered. The order is
fixed from round 0 (`siSched`), and the frames are chosen greedily (`siCh`, which looks at the
successor). The brief's prefix (the whole initial `1`-block right after `r`) is one admissible
order; the proof works for every round-robin order that starts with `r`. The case lemmas (prefix
`si`) follow those of `FiveTowerMoveAEndAwayStayDistFreeze.lean` (hub task 1544), which is not
imported; the helpers common to the case files are in `Shared/Helpers10.lean` (`tower5_*`).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (this case) | `fiveTower_moveA_endAway_StayDistIn` | PROVED |
-/
abbrev SiThree {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ ∃ j, c j = x

/-- **Four consecutive occupied nodes** `a, a+1, a+2, a+3`. -/
abbrev SiFour {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3) ↔ ∃ j, c j = x

/-- **Two occupied nodes at distance two**, `a` and `a + 2`. -/
abbrev SiTwo {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 2) ↔ ∃ j, c j = x

/-- The invariant of the adversary before robot `s` is activated: three or four consecutive
occupied nodes, or two occupied nodes at distance two with another robot on the node of `s`. -/
abbrev SiInv {n k : ℕ} (c : Fin k → ZMod n) (s : Fin k) : Prop :=
  ∃ a : ZMod n, SiThree c a ∨ SiFour c a ∨ (SiTwo c a ∧ ∃ i, i ≠ s ∧ c i = c s)

/-! Finite facts on the ring of five nodes. -/

/-- On the 5-ring (`m = 5`), for three consecutive occupied nodes `a, a+1, a+2` seen by the robot on the end node `a` in the frame `sign false`: the indicator that the node at view offset `z` is occupied equals the indicator of `z = 0 ∨ z = 3 ∨ z = 4`. This is the view `{0,3,4}` of that robot (`gog_f_Taf5`). -/
theorem si_f_Taf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign false * z = a ∨ a + sign false * z = a + 1 ∨ a + sign false * z = a + 2)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Taf5

/-- On the 5-ring (`m = 5`), for three consecutive occupied nodes `a, a+1, a+2` seen by the centre robot on `a + 1` in the frame `sign true`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 4`. This is the centre view `{0,1,4}` (`gog_f_Tct5`). -/
theorem si_f_Tct : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 :=
  gog_f_Tct5

/-- On the 5-ring (`m = 5`), for three consecutive occupied nodes `a, a+1, a+2` seen by the robot on the end node `a + 2` in the frame `sign true`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 3 ∨ z = 4`, the view `{0,3,4}` (`gog_f_Tbt5`). -/
theorem si_f_Tbt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Tbt5

/-- On the 5-ring (`m = 5`), for three consecutive occupied nodes `a, a+1, a+2` seen by the robot on the end node `a + 2` in the frame `sign false`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 2`, the view `{0,1,2}` (`gog_f_Tbf5`). -/
theorem si_f_Tbf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
  gog_f_Tbf5

/-- On the 5-ring (`m = 5`), for four consecutive occupied nodes `a, a+1, a+2, a+3` seen by the end robot on `a` in the frame `sign true`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3`, the view `{0,1,2,3}` (`gog_f_Fat5`). -/
theorem si_f_Fat : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 1 ∨ a + sign true * z = a + 2 ∨
      a + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  gog_f_Fat5

/-- On the 5-ring (`m = 5`), for four consecutive occupied nodes `a, a+1, a+2, a+3` seen by the end robot on `a + 3` in the frame `sign true`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4`, the view `{0,2,3,4}` (`gog_f_Fdt5`). -/
theorem si_f_Fdt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 3 + sign true * z = a ∨ a + 3 + sign true * z = a + 1 ∨
      a + 3 + sign true * z = a + 2 ∨ a + 3 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Fdt5

/-- On the 5-ring (`m = 5`), for four consecutive occupied nodes `a, a+1, a+2, a+3` seen by the inner robot on `a + 1` in the frame `sign true`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4`, the view `{0,1,2,4}` (`gog_f_F1t5`). -/
theorem si_f_F1t : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2 ∨ a + 1 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
  gog_f_F1t5

/-- On the 5-ring (`m = 5`), for four consecutive occupied nodes `a, a+1, a+2, a+3` seen by the inner robot on `a + 1` in the frame `sign false`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4`, the view `{0,1,3,4}` (`gog_f_F1f5`). -/
theorem si_f_F1f : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign false * z = a ∨ a + 1 + sign false * z = a + 1 ∨
      a + 1 + sign false * z = a + 2 ∨ a + 1 + sign false * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_F1f5

/-- On the 5-ring (`m = 5`), for four consecutive occupied nodes `a, a+1, a+2, a+3` seen by the inner robot on `a + 2` in the frame `sign true`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4`, the view `{0,1,3,4}` (`gog_f_F2t5`). -/
theorem si_f_F2t : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2 ∨ a + 2 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_F2t5

/-- On the 5-ring (`m = 5`), for four consecutive occupied nodes `a, a+1, a+2, a+3` seen by the inner robot on `a + 2` in the frame `sign false`: the occupancy indicator at view offset `z` equals the indicator of `z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4`, the view `{0,1,2,4}` (`gog_f_F2f5`). -/
theorem si_f_F2f : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2 ∨ a + 2 + sign false * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
  gog_f_F2f5

/-- On the 5-ring (`m = 5`), the first move of the tower robot: nodes `0` and `1` are distinct, nodes `0` and `3` are distinct, and the move `Move.bwd` in the frame `sign true` takes the robot from `0` to `4` (`gog_f_start5`). The occupied nodes `{0,1,3}` thus become `{3,4,0,1}`. -/
theorem si_f_start : ∀ m, m = 5 → (0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 :=
  gog_f_start5

/-- On the 5-ring (`m = 5`), the four consecutive nodes starting at `3` (that is `3, 3+1, 3+2, 3+3`) are exactly the nodes `0, 1, 3, 4`: a node `x` is one of the former iff it is one of the latter (`gog_f_four3`). It matches the occupied set after the first move to the `SiFour` shape with `a = 3`. -/
theorem si_f_four3 : ∀ m, m = 5 → ∀ x : ZMod m,
    (x = 3 ∨ x = 3 + 1 ∨ x = 3 + 2 ∨ x = 3 + 3) ↔ (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) :=
  gog_f_four3

theorem si_f_ctr : ∀ m, m = 5 → ∀ a : ZMod m,
    a + 1 + sign true * (Move.delta Move.fwd : ZMod m) = a + 2 ∧
    a + 1 + sign true * (Move.delta Move.bwd : ZMod m) = a ∧ a ≠ a + 1 ∧ a + 2 ≠ a + 1 :=
  gog_f_ctr5

theorem si_f_Dat : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 then 1 else 0 :=
  gog_f_Dat5

theorem si_f_Daf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign false * z = a ∨ a + sign false * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 then 1 else 0 :=
  gog_f_Daf5

theorem si_f_Dbt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 then 1 else 0 :=
  gog_f_Dbt5

theorem si_f_Dbf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 then 1 else 0 :=
  gog_f_Dbf5

theorem si_f_mid : ∀ m, m = 5 → ∀ a : ZMod m,
    a + 1 + sign true * (Move.delta Move.fwd : ZMod m) = a + 2 ∧
    a + 1 + sign true * (Move.delta Move.bwd : ZMod m) = a ∧
    a + 1 + sign false * (Move.delta Move.fwd : ZMod m) = a ∧
    a + 1 + sign false * (Move.delta Move.bwd : ZMod m) = a + 2 ∧
    a + sign true * (Move.delta Move.fwd : ZMod m) = a + 1 ∧
    a + sign false * (Move.delta Move.bwd : ZMod m) = a + 1 ∧
    a + 2 + sign false * (Move.delta Move.fwd : ZMod m) = a + 1 ∧
    a + 2 + sign true * (Move.delta Move.bwd : ZMod m) = a + 1 := by
  rintro m rfl
  decide

theorem si_f_Tcf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign false * z = a ∨ a + 1 + sign false * z = a + 1 ∨
      a + 1 + sign false * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Three or four consecutive occupied nodes, or two at distance two, of the 5-ring are not
gathered. -/
theorem si_ng {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (s : Fin k) (hc : SiInv c s) :
    ¬ Gathered c := by
  intro hg
  obtain ⟨a, hT | hF | ⟨hD, -⟩⟩ := hc
  · obtain ⟨i, hi⟩ := (hT a).1 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hT (a + 1)).1 (Or.inr (Or.inl rfl))
    exact (tower5_f_ne n h5 a).1 (hj.symm.trans ((hg j i).trans hi))
  · obtain ⟨i, hi⟩ := (hF a).1 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hF (a + 1)).1 (Or.inr (Or.inl rfl))
    exact (tower5_f_ne n h5 a).1 (hj.symm.trans ((hg j i).trans hi))
  · obtain ⟨i, hi⟩ := (hD a).1 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hD (a + 2)).1 (Or.inr rfl)
    exact (tower5_f_ne n h5 a).2.1 (hj.symm.trans ((hg j i).trans hi))

/-- The end robot on `a` of four consecutive occupied nodes steps to `a + 1`: four or three
consecutive occupied nodes remain. -/
theorem si_endA {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hF : SiFour c a) (hj : c j = a) (s : Fin k) : SiInv (Function.update c j (a + 1)) s := by
  obtain ⟨_, n2, n3, _, _⟩ := tower5_f_ne n h5 a
  obtain ⟨i2, hi2⟩ := (hF (a + 2)).1 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨i3, hi3⟩ := (hF (a + 3)).1 (Or.inr (Or.inr (Or.inr rfl)))
  have hi2j : i2 ≠ j := fun h => n2 (hi2.symm.trans ((congrArg c h).trans hj))
  have hi3j : i3 ≠ j := fun h => n3 (hi3.symm.trans ((congrArg c h).trans hj))
  by_cases hrest : ∃ i, i ≠ j ∧ c i = a
  · obtain ⟨i0, hi0j, hi0⟩ := hrest
    refine ⟨a, Or.inr (Or.inl fun x => ⟨?_, ?_⟩)⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨i0, (Function.update_of_ne hi0j _ _).trans hi0⟩
      · exact ⟨j, by rw [Function.update_self]⟩
      · exact ⟨i2, (Function.update_of_ne hi2j _ _).trans hi2⟩
      · exact ⟨i3, (Function.update_of_ne hi3j _ _).trans hi3⟩
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        exact Or.inr (Or.inl rfl)
      · rw [Function.update_of_ne hij]
        exact (hF _).2 ⟨i, rfl⟩
  · simp only [not_exists, not_and] at hrest
    refine ⟨a + 1, Or.inl fun x => ⟨?_, ?_⟩⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨j, by rw [Function.update_self]⟩
      · exact ⟨i2, (Function.update_of_ne hi2j _ _).trans (hi2.trans (by ring))⟩
      · exact ⟨i3, (Function.update_of_ne hi3j _ _).trans (hi3.trans (by ring))⟩
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        exact Or.inl rfl
      · rw [Function.update_of_ne hij]
        rcases (hF (c i)).2 ⟨i, rfl⟩ with h | h | h | h
        · exact absurd h (hrest i hij)
        · exact Or.inl h
        · exact Or.inr (Or.inl (h.trans (by ring)))
        · exact Or.inr (Or.inr (h.trans (by ring)))

/-- The end robot on `a + 3` of four consecutive occupied nodes steps to `a + 2`: four or three
consecutive occupied nodes remain. -/
theorem si_endD {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hF : SiFour c a) (hj : c j = a + 3) (s : Fin k) : SiInv (Function.update c j (a + 2)) s := by
  obtain ⟨_, _, n3, n13, _⟩ := tower5_f_ne n h5 a
  obtain ⟨i0, hi0⟩ := (hF a).1 (Or.inl rfl)
  obtain ⟨i1, hi1⟩ := (hF (a + 1)).1 (Or.inr (Or.inl rfl))
  have hi0j : i0 ≠ j := fun h => n3 (hj.symm.trans ((congrArg c h).symm.trans hi0))
  have hi1j : i1 ≠ j := fun h => n13 (hi1.symm.trans ((congrArg c h).trans hj))
  by_cases hrest : ∃ i, i ≠ j ∧ c i = a + 3
  · obtain ⟨i3, hi3j, hi3⟩ := hrest
    refine ⟨a, Or.inr (Or.inl fun x => ⟨?_, ?_⟩)⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨i0, (Function.update_of_ne hi0j _ _).trans hi0⟩
      · exact ⟨i1, (Function.update_of_ne hi1j _ _).trans hi1⟩
      · exact ⟨j, by rw [Function.update_self]⟩
      · exact ⟨i3, (Function.update_of_ne hi3j _ _).trans hi3⟩
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [Function.update_of_ne hij]
        exact (hF _).2 ⟨i, rfl⟩
  · simp only [not_exists, not_and] at hrest
    refine ⟨a, Or.inl fun x => ⟨?_, ?_⟩⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, (Function.update_of_ne hi0j _ _).trans hi0⟩
      · exact ⟨i1, (Function.update_of_ne hi1j _ _).trans hi1⟩
      · exact ⟨j, by rw [Function.update_self]⟩
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        exact Or.inr (Or.inr rfl)
      · rw [Function.update_of_ne hij]
        rcases (hF (c i)).2 ⟨i, rfl⟩ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h (hrest i hij)

/-- The robot activated in round `t` (round robin in the order `π`). -/
def siAct (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- Round robin in the order `π`. -/
def siSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {siAct k hk π t}

theorem siSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (siSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [siSched, siAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [siSched, siAct, hj]

/-- The centre robot of three consecutive occupied nodes moves to an end while another robot
stays on the centre: three consecutive nodes remain. -/
theorem si_ctr_multi {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hT : SiThree c a) (hj : c j = a + 1) (i1 : Fin k) (hi1j : i1 ≠ j) (hi1 : c i1 = a + 1)
    (d : ZMod n) (hd : d = a ∨ d = a + 2) : SiThree (Function.update c j d) a := by
  obtain ⟨-, -, n0, n2⟩ := si_f_ctr n h5 a
  obtain ⟨i0, hi0⟩ := (hT a).1 (Or.inl rfl)
  obtain ⟨i2, hi2⟩ := (hT (a + 2)).1 (Or.inr (Or.inr rfl))
  have hi0j : i0 ≠ j := fun h => n0 (hi0.symm.trans ((congrArg c h).trans hj))
  have hi2j : i2 ≠ j := fun h => n2 (hi2.symm.trans ((congrArg c h).trans hj))
  intro x
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨i0, (Function.update_of_ne hi0j _ _).trans hi0⟩
    · exact ⟨i1, (Function.update_of_ne hi1j _ _).trans hi1⟩
    · exact ⟨i2, (Function.update_of_ne hi2j _ _).trans hi2⟩
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      rcases hd with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rw [Function.update_of_ne hij]
      exact (hT _).2 ⟨i, rfl⟩

/-- The centre robot of three consecutive occupied nodes, alone on the centre, moves to an end:
the two ends (distance two) remain occupied. -/
theorem si_ctr_single {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hT : SiThree c a) (hj : c j = a + 1) (hrest : ∀ i, i ≠ j → ¬ c i = a + 1)
    (d : ZMod n) (hd : d = a ∨ d = a + 2) : SiTwo (Function.update c j d) a := by
  obtain ⟨-, -, n0, n2⟩ := si_f_ctr n h5 a
  obtain ⟨i0, hi0⟩ := (hT a).1 (Or.inl rfl)
  obtain ⟨i2, hi2⟩ := (hT (a + 2)).1 (Or.inr (Or.inr rfl))
  have hi0j : i0 ≠ j := fun h => n0 (hi0.symm.trans ((congrArg c h).trans hj))
  have hi2j : i2 ≠ j := fun h => n2 (hi2.symm.trans ((congrArg c h).trans hj))
  intro x
  constructor
  · rintro (rfl | rfl)
    · exact ⟨i0, (Function.update_of_ne hi0j _ _).trans hi0⟩
    · exact ⟨i2, (Function.update_of_ne hi2j _ _).trans hi2⟩
  · rintro ⟨i, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      exact hd
    · rw [Function.update_of_ne hij]
      rcases (hT (c i)).2 ⟨i, rfl⟩ with h | h | h
      · exact Or.inl h
      · exact absurd h (hrest i hij)
      · exact Or.inr h

/-- On two nodes at distance two, a robot that shares its node with another robot steps onto the
middle: three consecutive occupied nodes. -/
theorem si_mid {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) (hD : SiTwo c a) (j i : Fin k)
    (hij : i ≠ j) (hi : c i = c j) : SiThree (Function.update c j (a + 1)) a := by
  have hocc : ∀ x, (x = a ∨ x = a + 2) → ∃ i', i' ≠ j ∧ c i' = x := by
    intro x hx
    obtain ⟨i', hi'⟩ := (hD x).1 hx
    by_cases h : i' = j
    · rw [h] at hi'
      exact ⟨i, hij, hi.trans hi'⟩
    · exact ⟨i', h, hi'⟩
  intro x
  constructor
  · rintro (rfl | rfl | rfl)
    · obtain ⟨i', h1, h2⟩ := hocc _ (Or.inl rfl)
      exact ⟨i', (Function.update_of_ne h1 _ _).trans h2⟩
    · exact ⟨j, by rw [Function.update_self]⟩
    · obtain ⟨i', h1, h2⟩ := hocc _ (Or.inr rfl)
      exact ⟨i', (Function.update_of_ne h1 _ _).trans h2⟩
  · rintro ⟨i', rfl⟩
    rcases eq_or_ne i' j with rfl | h
    · rw [Function.update_self]
      exact Or.inr (Or.inl rfl)
    · rw [Function.update_of_ne h]
      rcases (hD _).2 ⟨i', rfl⟩ with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

/-- **One step of the adversary**: if the invariant holds for the activated robot `j`, it has a
frame after whose move the invariant holds for the next robot `s ≠ j`. -/
theorem si_step (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hE1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hctrMoves : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hdistIn : alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod n) (j s : Fin alg.robots) (hjs : j ≠ s) (hc : SiInv c j) :
    ∃ o, SiInv (Function.update c j (dest .none alg c o j)) s := by
  classical
  obtain ⟨a, hT | hF | ⟨hD, i, hij, hi⟩⟩ := hc <;>
    obtain ⟨c1f, c1b, c1f', c1b', dAf, dAb, dBf, dBb⟩ := si_f_mid n h5 a
  · have hP : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ ∃ i, c i = x := hT
    have hstay : ∀ o, dest .none alg c o j = c j →
        SiInv (Function.update c j (dest .none alg c o j)) s := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inl hT⟩
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp | hp
    · rcases hceStay with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (tower5_f_Tat n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (si_f_Taf n h5 a) hst)⟩
    · obtain ⟨mv, hmv⟩ : ∃ mv, alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = mv :=
        ⟨_, rfl⟩
      have hdt := tower5_dest_of alg c _ hP j _ hp true _ (si_f_Tct n h5 a) mv hmv
      have hdf := tower5_dest_of alg c _ hP j _ hp false _ (si_f_Tcf n h5 a) mv hmv
      by_cases hrest : ∃ i, i ≠ j ∧ c i = a + 1
      · obtain ⟨i1, hi1j, hi1⟩ := hrest
        refine ⟨true, a, Or.inl (si_ctr_multi h5 c j a hT hp i1 hi1j hi1 _ ?_)⟩
        rw [hdt]
        cases mv with
        | stay => exact absurd hmv hctrMoves
        | fwd => exact Or.inr c1f
        | bwd => exact Or.inl c1b
      · simp only [not_exists, not_and] at hrest
        have hs : c s = a ∨ c s = a + 2 := by
          rcases (hP (c s)).2 ⟨s, rfl⟩ with h | h | h
          · exact Or.inl h
          · exact absurd h (hrest s (Ne.symm hjs))
          · exact Or.inr h
        have key : ∀ o, dest .none alg c o j = c s →
            ∃ o, SiInv (Function.update c j (dest .none alg c o j)) s := by
          intro o ho
          refine ⟨o, a, Or.inr (Or.inr ⟨?_, j, hjs, ?_⟩)⟩
          · rw [ho]
            exact si_ctr_single h5 c j a hT hp hrest _ hs
          · rw [ho, Function.update_self, Function.update_of_ne (Ne.symm hjs)]
        cases mv with
        | stay => exact absurd hmv hctrMoves
        | fwd =>
          rcases hs with h | h
          · exact key false (hdf.trans (c1f'.trans h.symm))
          · exact key true (hdt.trans (c1f.trans h.symm))
        | bwd =>
          rcases hs with h | h
          · exact key true (hdt.trans (c1b.trans h.symm))
          · exact key false (hdf.trans (c1b'.trans h.symm))
    · rcases hceStay with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (si_f_Tbf n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (si_f_Tbt n h5 a) hst)⟩
  · have hP : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3) ↔ ∃ i, c i = x := hF
    have hstay : ∀ o, dest .none alg c o j = c j →
        SiInv (Function.update c j (dest .none alg c o j)) s := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inr (Or.inl hF)⟩
    obtain ⟨dA, dD⟩ := tower5_f_dest n h5 a
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp | hp | hp
    · refine ⟨true, ?_⟩
      rw [(tower5_dest_of alg c _ hP j _ hp true _ (si_f_Fat n h5 a) _ hE1).trans dA]
      exact si_endA h5 c j a hF hp s
    · rcases hIs with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (si_f_F1t n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (si_f_F1f n h5 a) hst)⟩
    · rcases hIs with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (si_f_F2f n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (si_f_F2t n h5 a) hst)⟩
    · refine ⟨true, ?_⟩
      rw [(tower5_dest_of alg c _ hP j _ hp true _ (si_f_Fdt n h5 a) _ hE2).trans dD]
      exact si_endD h5 c j a hF hp s
  · have hP : ∀ x, (x = a ∨ x = a + 2) ↔ ∃ i, c i = x := hD
    have hmid : ∀ o, dest .none alg c o j = a + 1 →
        SiInv (Function.update c j (dest .none alg c o j)) s := by
      intro o ho
      rw [ho]
      exact ⟨a, Or.inl (si_mid c a hD j i hij hi)⟩
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp
    · rcases hdistIn with hmv | hmv
      · exact ⟨true, hmid true
          ((tower5_dest_of alg c _ hP j _ hp true _ (si_f_Dat n h5 a) _ hmv).trans dAf)⟩
      · exact ⟨false, hmid false
          ((tower5_dest_of alg c _ hP j _ hp false _ (si_f_Daf n h5 a) _ hmv).trans dAb)⟩
    · rcases hdistIn with hmv | hmv
      · exact ⟨false, hmid false
          ((tower5_dest_of alg c _ hP j _ hp false _ (si_f_Dbf n h5 a) _ hmv).trans dBf)⟩
      · exact ⟨true, hmid true
          ((tower5_dest_of alg c _ hP j _ hp true _ (si_f_Dbt n h5 a) _ hmv).trans dBb)⟩

/-- Two consecutive rounds of round robin activate different robots (the team has two robots
or more). -/
theorem siAct_succ_ne (k : ℕ) (hk : 0 < k) (hk2 : 2 ≤ k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    siAct k hk π t ≠ siAct k hk π (t + 1) := by
  intro h
  unfold siAct at h
  have h' : t % k = (t + 1) % k := congrArg Fin.val (π.injective h)
  have h1 := Nat.sub_mod_eq_zero_of_mod_eq h'.symm
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : 1 < k)] at h1
  exact one_ne_zero h1

/-- The adversary's frame for robot `j` in configuration `c`, the next robot being `s`: one
keeping the invariant, if there is one. -/
noncomputable def siCh (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j s : Fin alg.robots) : Bool :=
  haveI := Classical.propDecidable (∃ o, SiInv (Function.update c j (dest .none alg c o j)) s)
  if h : ∃ o, SiInv (Function.update c j (dest .none alg c o j)) s then Classical.choose h
  else true

theorem siCh_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j s : Fin alg.robots) (h : ∃ o, SiInv (Function.update c j (dest .none alg c o j)) s) :
    SiInv (Function.update c j (dest .none alg c (siCh alg c j s) j)) s := by
  unfold siCh
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- The positions of the adversary's run. -/
noncomputable def siPos (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => Function.update (siPos alg s0 hk π t) (siAct alg.robots hk π t)
      (dest .none alg (siPos alg s0 hk π t)
        (siCh alg (siPos alg s0 hk π t) (siAct alg.robots hk π t) (siAct alg.robots hk π (t + 1)))
        (siAct alg.robots hk π t))

theorem siPos_succ (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (t : ℕ) :
    siPos alg s0 hk π (t + 1) = Function.update (siPos alg s0 hk π t) (siAct alg.robots hk π t)
      (dest .none alg (siPos alg s0 hk π t)
        (siCh alg (siPos alg s0 hk π t) (siAct alg.robots hk π t) (siAct alg.robots hk π (t + 1)))
        (siAct alg.robots hk π t)) :=
  rfl

/-- The adversary's run is an execution; if it is never gathered, it does not gather. -/
theorem si_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (hng : ∀ t, ¬ Gathered (siPos alg (w.start alg.robots) hk π t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  refine ⟨⟨siPos alg (w.start alg.robots) hk π, siSched alg.robots hk π,
    fun t j => siCh alg (siPos alg (w.start alg.robots) hk π t) j (siAct alg.robots hk π (t + 1)),
    rfl, ?_, ?_, siSched_allows axes hs ho _ hk π⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    simp only [siSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, siPos_succ, Function.update_self]
  · intro t j hj
    simp only [siSched, Set.mem_singleton_iff] at hj
    rw [siPos_succ, Function.update_of_ne hj]

theorem fiveTower_moveA_endAway_StayDistIn
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay))
    (hctrMoves : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hdistIn : (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- h3 and h2 are not needed: the adversary never meets those views.
  have _unused := And.intro h3 h2
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hk2 : 2 ≤ alg.robots := by
    rcases Nat.lt_or_ge alg.robots 2 with h | h
    · exact absurd (Fin.ext (by have := r.isLt; have := i0.isLt; omega)) hri
    · exact h
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hπ0 : siAct alg.robots hk π 0 = r := by
    simp [siAct, π]
  obtain ⟨n01, n03, hfirst⟩ := si_f_start w.n h5
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hd : dest .none alg (w.start alg.robots) true r = 4 :=
    (tower5_dest_of alg _ _ hP0 r 0 hr true _ (tower5_f_v1 w.n h5) _ h1).trans hfirst
  have hi0r : i0 ≠ r := fun h => hri h.symm
  have hb1r : b1 ≠ r := fun h => n01 (by rw [← hr, ← hb1, h])
  have hc3r : c3 ≠ r := fun h => n03 (by rw [← hr, ← hc3, h])
  have key : ∀ t, SiInv (siPos alg (w.start alg.robots) hk π (t + 1))
      (siAct alg.robots hk π (t + 1)) := by
    intro t
    induction t with
    | zero =>
      rw [siPos_succ]
      apply siCh_spec
      rw [hπ0]
      refine ⟨true, ?_⟩
      show SiInv (Function.update (w.start alg.robots) r
        (dest .none alg (w.start alg.robots) true r)) _
      rw [hd]
      refine ⟨3, Or.inr (Or.inl fun x => (si_f_four3 w.n h5 x).trans ⟨?_, ?_⟩)⟩
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨i0, (Function.update_of_ne hi0r _ _).trans hi0⟩
        · exact ⟨b1, (Function.update_of_ne hb1r _ _).trans hb1⟩
        · exact ⟨c3, (Function.update_of_ne hc3r _ _).trans hc3⟩
        · exact ⟨r, by rw [Function.update_self]⟩
      · rintro ⟨i, rfl⟩
        rcases eq_or_ne i r with rfl | hir
        · rw [Function.update_self]
          exact Or.inr (Or.inr (Or.inr rfl))
        · rw [Function.update_of_ne hir]
          rcases hall i with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
    | succ t ih =>
      rw [siPos_succ alg _ hk π (t + 1)]
      exact siCh_spec alg _ _ _ (si_step alg h5 hE1 hE2 hIs hceStay hctrMoves hdistIn _ _ _
        (siAct_succ_ne _ hk hk2 π (t + 1)) ih)
  refine si_run axes hm hs ho alg w hk π (fun t => ?_)
  rcases t with _ | t
  · intro hg
    exact n01 (hr.symm.trans ((hg r b1).trans hb1))
  exact si_ng h5 _ _ (key t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
