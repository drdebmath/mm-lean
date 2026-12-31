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
# The 5-ring tower start, EndAway: StayDistFreeze

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_StayDistFreeze` → PROVED.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Three consecutive occupied nodes** `a, a+1, a+2`.

Proof of `fiveTower_moveA_endAway_StayDistFreeze` (hub task 1544). The round-robin order
starts with a tower robot `r` on `0`, which moves `0 → 4` (view `{0,1,3}`, `bwd`, `h1`); the
occupied nodes are then the four nodes `3, 4, 0, 1`. From then on the adversary keeps the occupied
nodes four consecutive nodes, three consecutive nodes, or two nodes at distance two: on four nodes
an end robot is forced one step toward the inner node on its side (`hE1`, `hE2`), which leaves four
or three consecutive occupied nodes, and an inner robot gets a staying frame (`hIs`); on three
consecutive nodes both ends get a staying frame (`hceStay`) and the centre robot is forced to move
(`hctrMoves`) to one of the ends, which leaves three consecutive nodes (when the centre held
another robot) or the two ends, at distance two; on two nodes at distance two every robot gets a
staying frame (`hdistStay`, views `{0,2}` and `{0,3}` are the two frames of either robot), so the
configuration is frozen. No shape is gathered. The order is fixed from round 0 (`sdSched`), and
the frames are chosen greedily (`sdCh`). The brief's prefix (the whole initial `1`-block right
after `r`, then `r` again one epoch later) is one admissible order; the proof works for every
round-robin order that starts with `r`, and whatever the order, the run stays in the three shapes
above. The case lemmas (prefix `sd`) follow those of `FiveTowerMoveAEndAwayStayFreeze.lean`
(hub task 1543), which is not imported (one row's proof file per file); the helpers common to the
case files are in `Shared/Helpers10.lean` (`tower5_*`).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (this case) | `fiveTower_moveA_endAway_StayDistFreeze` | PROVED |
-/
abbrev SdThree {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ ∃ j, c j = x

/-- **Four consecutive occupied nodes** `a, a+1, a+2, a+3`. -/
abbrev SdFour {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3) ↔ ∃ j, c j = x

/-- **Two occupied nodes at distance two**, `a` and `a + 2`. -/
abbrev SdTwo {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 2) ↔ ∃ j, c j = x

/-- The invariant of the adversary: three or four consecutive occupied nodes, or two occupied
nodes at distance two. -/
abbrev SdInv {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ a : ZMod n, SdThree c a ∨ SdFour c a ∨ SdTwo c a

/-! Finite facts on the ring of five nodes. -/

/-- On the 5-ring (`m = 5`), for three consecutive `a, a + 1, a + 2` occupied nodes, the robot on `a` in frame `sign false` sees the view ``{0, 3, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the end-node view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_Taf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign false * z = a ∨ a + sign false * z = a + 1 ∨ a + sign false * z = a + 2)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Taf5

/-- On the 5-ring (`m = 5`), for three consecutive `a, a + 1, a + 2` occupied nodes, the robot on `a + 1` in frame `sign true` sees the view ``{0, 1, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the centre view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_Tct : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 :=
  gog_f_Tct5

/-- On the 5-ring (`m = 5`), for three consecutive `a, a + 1, a + 2` occupied nodes, the robot on `a + 2` in frame `sign true` sees the view ``{0, 3, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the end-node view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_Tbt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Tbt5

/-- On the 5-ring (`m = 5`), for three consecutive `a, a + 1, a + 2` occupied nodes, the robot on `a + 2` in frame `sign false` sees the view ``{0, 1, 2}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the end-node view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_Tbf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
  gog_f_Tbf5

/-- On the 5-ring (`m = 5`), for four consecutive `a, a + 1, a + 2, a + 3` occupied nodes, the robot on `a` in frame `sign true` sees the view ``{0, 1, 2, 3}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the end-node view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_Fat : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 1 ∨ a + sign true * z = a + 2 ∨
      a + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  gog_f_Fat5

/-- On the 5-ring (`m = 5`), for four consecutive `a, a + 1, a + 2, a + 3` occupied nodes, the robot on `a + 3` in frame `sign true` sees the view ``{0, 2, 3, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the end-node view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_Fdt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 3 + sign true * z = a ∨ a + 3 + sign true * z = a + 1 ∨
      a + 3 + sign true * z = a + 2 ∨ a + 3 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Fdt5

/-- On the 5-ring (`m = 5`), for four consecutive `a, a + 1, a + 2, a + 3` occupied nodes, the robot on `a + 1` in frame `sign true` sees the view ``{0, 1, 2, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the inner view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_F1t : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2 ∨ a + 1 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
  gog_f_F1t5

/-- On the 5-ring (`m = 5`), for four consecutive `a, a + 1, a + 2, a + 3` occupied nodes, the robot on `a + 1` in frame `sign false` sees the view ``{0, 1, 3, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the inner view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_F1f : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign false * z = a ∨ a + 1 + sign false * z = a + 1 ∨
      a + 1 + sign false * z = a + 2 ∨ a + 1 + sign false * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_F1f5

/-- On the 5-ring (`m = 5`), for four consecutive `a, a + 1, a + 2, a + 3` occupied nodes, the robot on `a + 2` in frame `sign true` sees the view ``{0, 1, 3, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the inner view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_F2t : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2 ∨ a + 2 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_F2t5

/-- On the 5-ring (`m = 5`), for four consecutive `a, a + 1, a + 2, a + 3` occupied nodes, the robot on `a + 2` in frame `sign false` sees the view ``{0, 1, 2, 4}``: the indicator that the node at view offset `z` lies among the occupied nodes equals the indicator of the stated disjunction on `z`. This is the inner view, as in the corresponding `gog_f_*5` fact. -/
theorem sd_f_F2f : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2 ∨ a + 2 + sign false * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
  gog_f_F2f5

/-- On the 5-ring (`m = 5`), the initial facts for the first move: `(0 : ZMod m) ≠ 1` and `(0 : ZMod m) ≠ 3`, and the step given by `Move.delta Move.bwd`, scaled by `sign true`, takes `0` to `4`. Hence a robot starting on `0` that makes that move lands on `4`, while the other occupied start nodes `1` and `3` remain distinct from `0`. -/
theorem sd_f_start : ∀ m, m = 5 → (0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 :=
  gog_f_start5

/-- On the 5-ring (`m = 5`), the four consecutive nodes starting at `3` are exactly the nodes `0, 1, 3, 4`: for every `x : ZMod m`, `x = 3 ∨ x = 3 + 1 ∨ x = 3 + 2 ∨ x = 3 + 3` iff `x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4`. This rewrites the four-node shape with `a = 3` as the occupied set after the first move. -/
theorem sd_f_four3 : ∀ m, m = 5 → ∀ x : ZMod m,
    (x = 3 ∨ x = 3 + 1 ∨ x = 3 + 2 ∨ x = 3 + 3) ↔ (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) :=
  gog_f_four3

theorem sd_f_ctr : ∀ m, m = 5 → ∀ a : ZMod m,
    a + 1 + sign true * (Move.delta Move.fwd : ZMod m) = a + 2 ∧
    a + 1 + sign true * (Move.delta Move.bwd : ZMod m) = a ∧ a ≠ a + 1 ∧ a + 2 ≠ a + 1 :=
  gog_f_ctr5

theorem sd_f_Dat : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 then 1 else 0 :=
  gog_f_Dat5

theorem sd_f_Daf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign false * z = a ∨ a + sign false * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 then 1 else 0 :=
  gog_f_Daf5

theorem sd_f_Dbt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 then 1 else 0 :=
  gog_f_Dbt5

theorem sd_f_Dbf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 2) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 then 1 else 0 :=
  gog_f_Dbf5

/-- Three or four consecutive occupied nodes, or two at distance two, of the 5-ring are not
gathered. -/
theorem sd_ng {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (hc : SdInv c) : ¬ Gathered c := by
  intro hg
  obtain ⟨a, hT | hF | hD⟩ := hc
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
theorem sd_endA {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hF : SdFour c a) (hj : c j = a) : SdInv (Function.update c j (a + 1)) := by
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
theorem sd_endD {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hF : SdFour c a) (hj : c j = a + 3) : SdInv (Function.update c j (a + 2)) := by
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

/-- The centre robot of three consecutive occupied nodes `a, a+1, a+2` moves to `a` or `a + 2`:
three consecutive nodes or the two ends (distance two) remain occupied. -/
theorem sd_ctr {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hT : SdThree c a) (hj : c j = a + 1) (d : ZMod n) (hd : d = a ∨ d = a + 2) :
    SdInv (Function.update c j d) := by
  obtain ⟨-, -, n0, n2⟩ := sd_f_ctr n h5 a
  obtain ⟨i0, hi0⟩ := (hT a).1 (Or.inl rfl)
  obtain ⟨i2, hi2⟩ := (hT (a + 2)).1 (Or.inr (Or.inr rfl))
  have hi0j : i0 ≠ j := fun h => n0 (hi0.symm.trans ((congrArg c h).trans hj))
  have hi2j : i2 ≠ j := fun h => n2 (hi2.symm.trans ((congrArg c h).trans hj))
  by_cases hrest : ∃ i, i ≠ j ∧ c i = a + 1
  · obtain ⟨i1, hi1j, hi1⟩ := hrest
    refine ⟨a, Or.inl fun x => ⟨?_, ?_⟩⟩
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
  · simp only [not_exists, not_and] at hrest
    refine ⟨a, Or.inr (Or.inr fun x => ⟨?_, ?_⟩)⟩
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

/-- **One step of the adversary**: from three or four consecutive occupied nodes, the activated
robot has a frame after whose move the invariant `SdInv` holds. -/
theorem sd_step (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hE1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hctrMoves : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hdistStay : alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod n) (hc : SdInv c) (j : Fin alg.robots) :
    ∃ o, SdInv (Function.update c j (dest .none alg c o j)) := by
  classical
  obtain ⟨a, hT | hF | hD⟩ := hc
  · have hP : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ ∃ i, c i = x := hT
    have hstay : ∀ o, dest .none alg c o j = c j →
        SdInv (Function.update c j (dest .none alg c o j)) := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inl hT⟩
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp | hp
    · rcases hceStay with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (tower5_f_Tat n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sd_f_Taf n h5 a) hst)⟩
    · have hd := tower5_dest_of alg c _ hP j _ hp true _ (sd_f_Tct n h5 a) _ rfl
      obtain ⟨cf, cb, -, -⟩ := sd_f_ctr n h5 a
      refine ⟨true, sd_ctr h5 c j a hT hp _ ?_⟩
      rw [hd]
      cases hmv : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) with
      | stay => exact absurd hmv hctrMoves
      | fwd => exact Or.inr cf
      | bwd => exact Or.inl cb
    · rcases hceStay with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sd_f_Tbf n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sd_f_Tbt n h5 a) hst)⟩
  · have hP : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3) ↔ ∃ i, c i = x := hF
    have hstay : ∀ o, dest .none alg c o j = c j →
        SdInv (Function.update c j (dest .none alg c o j)) := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inr (Or.inl hF)⟩
    obtain ⟨dA, dD⟩ := tower5_f_dest n h5 a
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp | hp | hp
    · refine ⟨true, ?_⟩
      rw [(tower5_dest_of alg c _ hP j _ hp true _ (sd_f_Fat n h5 a) _ hE1).trans dA]
      exact sd_endA h5 c j a hF hp
    · rcases hIs with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sd_f_F1t n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sd_f_F1f n h5 a) hst)⟩
    · rcases hIs with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sd_f_F2f n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sd_f_F2t n h5 a) hst)⟩
    · refine ⟨true, ?_⟩
      rw [(tower5_dest_of alg c _ hP j _ hp true _ (sd_f_Fdt n h5 a) _ hE2).trans dD]
      exact sd_endD h5 c j a hF hp
  · have hP : ∀ x, (x = a ∨ x = a + 2) ↔ ∃ i, c i = x := hD
    have hstay : ∀ o, dest .none alg c o j = c j →
        SdInv (Function.update c j (dest .none alg c o j)) := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inr (Or.inr hD)⟩
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp
    · rcases hdistStay with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sd_f_Dat n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sd_f_Daf n h5 a) hst)⟩
    · rcases hdistStay with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sd_f_Dbf n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sd_f_Dbt n h5 a) hst)⟩

/-- The robot activated in round `t` (round robin in the order `π`). -/
def sdAct (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- Round robin in the order `π`. -/
def sdSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {sdAct k hk π t}

theorem sdSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (sdSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [sdSched, sdAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [sdSched, sdAct, hj]

/-- The adversary's frame for robot `j` in configuration `c`: one keeping the invariant, if
there is one. -/
noncomputable def sdCh (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) : Bool :=
  haveI := Classical.propDecidable (∃ o, SdInv (Function.update c j (dest .none alg c o j)))
  if h : ∃ o, SdInv (Function.update c j (dest .none alg c o j)) then Classical.choose h else true

theorem sdCh_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (h : ∃ o, SdInv (Function.update c j (dest .none alg c o j))) :
    SdInv (Function.update c j (dest .none alg c (sdCh alg c j) j)) := by
  unfold sdCh
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- The positions of the adversary's run. -/
noncomputable def sdPos (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => Function.update (sdPos alg s0 hk π t) (sdAct alg.robots hk π t)
      (dest .none alg (sdPos alg s0 hk π t)
        (sdCh alg (sdPos alg s0 hk π t) (sdAct alg.robots hk π t)) (sdAct alg.robots hk π t))

theorem sdPos_succ (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (t : ℕ) :
    sdPos alg s0 hk π (t + 1) = Function.update (sdPos alg s0 hk π t) (sdAct alg.robots hk π t)
      (dest .none alg (sdPos alg s0 hk π t)
        (sdCh alg (sdPos alg s0 hk π t) (sdAct alg.robots hk π t)) (sdAct alg.robots hk π t)) :=
  rfl

/-- The adversary's run is an execution; if it is never gathered, it does not gather. -/
theorem sd_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (hng : ∀ t, ¬ Gathered (sdPos alg (w.start alg.robots) hk π t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  refine ⟨⟨sdPos alg (w.start alg.robots) hk π, sdSched alg.robots hk π,
    fun t j => sdCh alg (sdPos alg (w.start alg.robots) hk π t) j, rfl, ?_, ?_,
    sdSched_allows axes hs ho _ hk π⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    simp only [sdSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, sdPos_succ, Function.update_self]
  · intro t j hj
    simp only [sdSched, Set.mem_singleton_iff] at hj
    rw [sdPos_succ, Function.update_of_ne hj]

theorem fiveTower_moveA_endAway_StayDistFreeze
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
    (hdistStay : (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- h3 and h2 are not needed: the adversary never meets those views.
  have _unused := And.intro h3 h2
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hπ0 : sdAct alg.robots hk π 0 = r := by
    simp [sdAct, π]
  obtain ⟨n01, n03, hfirst⟩ := sd_f_start w.n h5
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
  refine sd_run axes hm hs ho alg w hk π (fun t => ?_)
  rcases t with _ | t
  · intro hg
    exact n01 (hr.symm.trans ((hg r b1).trans hb1))
  refine sd_ng h5 _ ?_
  induction t with
  | zero =>
    rw [sdPos_succ]
    apply sdCh_spec
    rw [hπ0]
    refine ⟨true, ?_⟩
    show SdInv (Function.update (w.start alg.robots) r (dest .none alg (w.start alg.robots) true r))
    rw [hd]
    refine ⟨3, Or.inr (Or.inl fun x => (sd_f_four3 w.n h5 x).trans ⟨?_, ?_⟩)⟩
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
    rw [sdPos_succ alg _ hk π (t + 1)]
    exact sdCh_spec alg _ _ (sd_step alg h5 hE1 hE2 hIs hceStay hctrMoves hdistStay _ ih _)


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
