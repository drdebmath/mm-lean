module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFFour3
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.AsdFStart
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
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, EndAway: StayFreeze

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_StayFreeze` → PROVED (CONDITIONAL: StayFreeze move profile).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Three consecutive occupied nodes** `a, a+1, a+2`.

Proof of `fiveTower_moveA_endAway_StayFreeze` (hub task 1543). The round-robin order starts with
a tower robot `r` on `0`, which moves `0 → 4` (view `{0,1,3}`, `bwd`); the occupied nodes are then
the four nodes `3, 4, 0, 1`. From then on the adversary keeps the occupied nodes either four
consecutive nodes or three consecutive nodes: on four nodes an end robot is forced one step toward
the inner node on its side (`hE1`, `hE2`), which leaves four or three consecutive occupied nodes,
and an inner robot gets a staying frame (`hIs`); on three consecutive nodes both ends
(`hceStay`) and the centre (`hctrStay`) get a staying frame. Neither shape is gathered. The order
is fixed from round 0 (`sfSched`), and the frames are chosen greedily (`sfCh`). The run reaches
the brief's frozen configuration (three consecutive nodes); the brief's prefix (the whole
initial `1`-block right after `r`) is one admissible order, but the proof works for every order
that starts with `r`.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (this case) | `fiveTower_moveA_endAway_StayFreeze` | PROVED |
-/
abbrev SfThree {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ ∃ j, c j = x

/-- **Four consecutive occupied nodes** `a, a+1, a+2, a+3`. -/
abbrev SfFour {n k : ℕ} (c : Fin k → ZMod n) (a : ZMod n) : Prop :=
  ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3) ↔ ∃ j, c j = x

/-- The invariant of the adversary: three or four consecutive occupied nodes. -/
abbrev SfInv {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ a : ZMod n, SfThree c a ∨ SfFour c a

/-! Finite facts on the ring of five nodes. -/

/-- On the ring of `m = 5` nodes, the view count of a robot on the end `a` of three consecutive occupied nodes `a, a+1, a+2`, with frame `sign false`: the node `a + sign false * z` is occupied exactly when `z = 0 ∨ z = 3 ∨ z = 4`. -/
theorem sf_f_Taf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign false * z = a ∨ a + sign false * z = a + 1 ∨ a + sign false * z = a + 2)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Taf5

/-- On the ring of `m = 5` nodes, the view count of the centre robot on `a + 1` of three consecutive occupied nodes `a, a+1, a+2`, with frame `sign true`: the node `a + 1 + sign true * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 4`. -/
theorem sf_f_Tct : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 :=
  gog_f_Tct5

/-- On the ring of `m = 5` nodes, the view count of the end robot on `a + 2` of three consecutive occupied nodes `a, a+1, a+2`, with frame `sign true`: the node `a + 2 + sign true * z` is occupied exactly when `z = 0 ∨ z = 3 ∨ z = 4`. -/
theorem sf_f_Tbt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Tbt5

/-- On the ring of `m = 5` nodes, the view count of the end robot on `a + 2` of three consecutive occupied nodes `a, a+1, a+2`, with frame `sign false`: the node `a + 2 + sign false * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 2`. -/
theorem sf_f_Tbf : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2) then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 :=
  gog_f_Tbf5

/-- On the ring of `m = 5` nodes, the view count of the end robot on `a` of four consecutive occupied nodes `a, a+1, a+2, a+3`, with frame `sign true`: the node `a + sign true * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3`. -/
theorem sf_f_Fat : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + sign true * z = a ∨ a + sign true * z = a + 1 ∨ a + sign true * z = a + 2 ∨
      a + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  gog_f_Fat5

/-- On the ring of `m = 5` nodes, the view count of the end robot on `a + 3` of four consecutive occupied nodes `a, a+1, a+2, a+3`, with frame `sign true`: the node `a + 3 + sign true * z` is occupied exactly when `z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4`. -/
theorem sf_f_Fdt : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 3 + sign true * z = a ∨ a + 3 + sign true * z = a + 1 ∨
      a + 3 + sign true * z = a + 2 ∨ a + 3 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_Fdt5

/-- On the ring of `m = 5` nodes, the view count of the inner robot on `a + 1` of four consecutive occupied nodes `a, a+1, a+2, a+3`, with frame `sign true`: the node `a + 1 + sign true * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4`. -/
theorem sf_f_F1t : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign true * z = a ∨ a + 1 + sign true * z = a + 1 ∨
      a + 1 + sign true * z = a + 2 ∨ a + 1 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
  gog_f_F1t5

/-- On the ring of `m = 5` nodes, the view count of the inner robot on `a + 1` of four consecutive occupied nodes `a, a+1, a+2, a+3`, with frame `sign false`: the node `a + 1 + sign false * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4`. -/
theorem sf_f_F1f : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 1 + sign false * z = a ∨ a + 1 + sign false * z = a + 1 ∨
      a + 1 + sign false * z = a + 2 ∨ a + 1 + sign false * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_F1f5

/-- On the ring of `m = 5` nodes, the view count of the inner robot on `a + 2` of four consecutive occupied nodes `a, a+1, a+2, a+3`, with frame `sign true`: the node `a + 2 + sign true * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4`. -/
theorem sf_f_F2t : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign true * z = a ∨ a + 2 + sign true * z = a + 1 ∨
      a + 2 + sign true * z = a + 2 ∨ a + 2 + sign true * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  gog_f_F2t5

/-- On the ring of `m = 5` nodes, the view count of the inner robot on `a + 2` of four consecutive occupied nodes `a, a+1, a+2, a+3`, with frame `sign false`: the node `a + 2 + sign false * z` is occupied exactly when `z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4`. -/
theorem sf_f_F2f : ∀ m, m = 5 → ∀ a z : ZMod m,
    (if (a + 2 + sign false * z = a ∨ a + 2 + sign false * z = a + 1 ∨
      a + 2 + sign false * z = a + 2 ∨ a + 2 + sign false * z = a + 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 :=
  gog_f_F2f5

/-- On the ring of `m = 5` nodes, the start facts: `0 ≠ 1`, `0 ≠ 3`, and a tower robot on `0` that moves `Move.bwd` in frame `sign true` lands on `4`. -/
theorem sf_f_start : ∀ m, m = 5 → (0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 :=
  gog_f_start5

/-- On the ring of `m = 5` nodes, the four consecutive nodes `3, 3+1, 3+2, 3+3` are exactly the nodes `0, 1, 3, 4`: the occupied nodes after the first move. -/
theorem sf_f_four3 : ∀ m, m = 5 → ∀ x : ZMod m,
    (x = 3 ∨ x = 3 + 1 ∨ x = 3 + 2 ∨ x = 3 + 3) ↔ (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) :=
  gog_f_four3

/-- Three or four consecutive occupied nodes of the 5-ring are not gathered. -/
theorem sf_ng {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (hc : SfInv c) : ¬ Gathered c := by
  intro hg
  obtain ⟨a, hT | hF⟩ := hc
  · obtain ⟨i, hi⟩ := (hT a).1 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hT (a + 1)).1 (Or.inr (Or.inl rfl))
    exact (tower5_f_ne n h5 a).1 (hj.symm.trans ((hg j i).trans hi))
  · obtain ⟨i, hi⟩ := (hF a).1 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hF (a + 1)).1 (Or.inr (Or.inl rfl))
    exact (tower5_f_ne n h5 a).1 (hj.symm.trans ((hg j i).trans hi))

/-- The end robot on `a` of four consecutive occupied nodes steps to `a + 1`: four or three
consecutive occupied nodes remain. -/
theorem sf_endA {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hF : SfFour c a) (hj : c j = a) : SfInv (Function.update c j (a + 1)) := by
  obtain ⟨_, n2, n3, _, _⟩ := tower5_f_ne n h5 a
  obtain ⟨i2, hi2⟩ := (hF (a + 2)).1 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨i3, hi3⟩ := (hF (a + 3)).1 (Or.inr (Or.inr (Or.inr rfl)))
  have hi2j : i2 ≠ j := fun h => n2 (hi2.symm.trans ((congrArg c h).trans hj))
  have hi3j : i3 ≠ j := fun h => n3 (hi3.symm.trans ((congrArg c h).trans hj))
  by_cases hrest : ∃ i, i ≠ j ∧ c i = a
  · obtain ⟨i0, hi0j, hi0⟩ := hrest
    refine ⟨a, Or.inr fun x => ⟨?_, ?_⟩⟩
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
theorem sf_endD {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (j : Fin k) (a : ZMod n)
    (hF : SfFour c a) (hj : c j = a + 3) : SfInv (Function.update c j (a + 2)) := by
  obtain ⟨_, _, n3, n13, _⟩ := tower5_f_ne n h5 a
  obtain ⟨i0, hi0⟩ := (hF a).1 (Or.inl rfl)
  obtain ⟨i1, hi1⟩ := (hF (a + 1)).1 (Or.inr (Or.inl rfl))
  have hi0j : i0 ≠ j := fun h => n3 (hj.symm.trans ((congrArg c h).symm.trans hi0))
  have hi1j : i1 ≠ j := fun h => n13 (hi1.symm.trans ((congrArg c h).trans hj))
  by_cases hrest : ∃ i, i ≠ j ∧ c i = a + 3
  · obtain ⟨i3, hi3j, hi3⟩ := hrest
    refine ⟨a, Or.inr fun x => ⟨?_, ?_⟩⟩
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

/-- **One step of the adversary**: from three or four consecutive occupied nodes, the activated
robot has a frame after whose move three or four consecutive nodes are occupied. -/
theorem sf_step (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hE1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hE2 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hctrStay : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod n) (hc : SfInv c) (j : Fin alg.robots) :
    ∃ o, SfInv (Function.update c j (dest .none alg c o j)) := by
  classical
  obtain ⟨a, hT | hF⟩ := hc
  · have hP : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2) ↔ ∃ i, c i = x := hT
    have hstay : ∀ o, dest .none alg c o j = c j →
        SfInv (Function.update c j (dest .none alg c o j)) := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inl hT⟩
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp | hp
    · rcases hceStay with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (tower5_f_Tat n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sf_f_Taf n h5 a) hst)⟩
    · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sf_f_Tct n h5 a) hctrStay)⟩
    · rcases hceStay with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sf_f_Tbf n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sf_f_Tbt n h5 a) hst)⟩
  · have hP : ∀ x, (x = a ∨ x = a + 1 ∨ x = a + 2 ∨ x = a + 3) ↔ ∃ i, c i = x := hF
    have hstay : ∀ o, dest .none alg c o j = c j →
        SfInv (Function.update c j (dest .none alg c o j)) := by
      intro o hd
      rw [hd, Function.update_eq_self]
      exact ⟨a, Or.inr hF⟩
    obtain ⟨dA, dD⟩ := tower5_f_dest n h5 a
    rcases (hP (c j)).2 ⟨j, rfl⟩ with hp | hp | hp | hp
    · refine ⟨true, ?_⟩
      rw [(tower5_dest_of alg c _ hP j _ hp true _ (sf_f_Fat n h5 a) _ hE1).trans dA]
      exact sf_endA h5 c j a hF hp
    · rcases hIs with hst | hst
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sf_f_F1t n h5 a) hst)⟩
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sf_f_F1f n h5 a) hst)⟩
    · rcases hIs with hst | hst
      · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (sf_f_F2f n h5 a) hst)⟩
      · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (sf_f_F2t n h5 a) hst)⟩
    · refine ⟨true, ?_⟩
      rw [(tower5_dest_of alg c _ hP j _ hp true _ (sf_f_Fdt n h5 a) _ hE2).trans dD]
      exact sf_endD h5 c j a hF hp

/-- The robot activated in round `t` (round robin in the order `π`). -/
def sfAct (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- Round robin in the order `π`. -/
def sfSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {sfAct k hk π t}

theorem sfSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (sfSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [sfSched, sfAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [sfSched, sfAct, hj]

/-- The adversary's frame for robot `j` in configuration `c`: one keeping the invariant, if
there is one. -/
noncomputable def sfCh (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) : Bool :=
  haveI := Classical.propDecidable (∃ o, SfInv (Function.update c j (dest .none alg c o j)))
  if h : ∃ o, SfInv (Function.update c j (dest .none alg c o j)) then Classical.choose h else true

theorem sfCh_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (h : ∃ o, SfInv (Function.update c j (dest .none alg c o j))) :
    SfInv (Function.update c j (dest .none alg c (sfCh alg c j) j)) := by
  unfold sfCh
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- The positions of the adversary's run. -/
noncomputable def sfPos (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => Function.update (sfPos alg s0 hk π t) (sfAct alg.robots hk π t)
      (dest .none alg (sfPos alg s0 hk π t)
        (sfCh alg (sfPos alg s0 hk π t) (sfAct alg.robots hk π t)) (sfAct alg.robots hk π t))

theorem sfPos_succ (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (t : ℕ) :
    sfPos alg s0 hk π (t + 1) = Function.update (sfPos alg s0 hk π t) (sfAct alg.robots hk π t)
      (dest .none alg (sfPos alg s0 hk π t)
        (sfCh alg (sfPos alg s0 hk π t) (sfAct alg.robots hk π t)) (sfAct alg.robots hk π t)) :=
  rfl

/-- The adversary's run is an execution; if it is never gathered, it does not gather. -/
theorem sf_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (hng : ∀ t, ¬ Gathered (sfPos alg (w.start alg.robots) hk π t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  refine ⟨⟨sfPos alg (w.start alg.robots) hk π, sfSched alg.robots hk π,
    fun t j => sfCh alg (sfPos alg (w.start alg.robots) hk π t) j, rfl, ?_, ?_,
    sfSched_allows axes hs ho _ hk π⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    simp only [sfSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, sfPos_succ, Function.update_self]
  · intro t j hj
    simp only [sfSched, Set.mem_singleton_iff] at hj
    rw [sfPos_succ, Function.update_of_ne hj]

theorem fiveTower_moveA_endAway_StayFreeze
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
    (hctrStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- h3 and h2 are not needed: the adversary never meets those views.
  have _unused := And.intro h3 h2
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hπ0 : sfAct alg.robots hk π 0 = r := by
    simp [sfAct, π]
  obtain ⟨n01, n03, hfirst⟩ := sf_f_start w.n h5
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
  refine sf_run axes hm hs ho alg w hk π (fun t => ?_)
  rcases t with _ | t
  · intro hg
    exact n01 (hr.symm.trans ((hg r b1).trans hb1))
  refine sf_ng h5 _ ?_
  induction t with
  | zero =>
    rw [sfPos_succ]
    apply sfCh_spec
    rw [hπ0]
    refine ⟨true, ?_⟩
    show SfInv (Function.update (w.start alg.robots) r (dest .none alg (w.start alg.robots) true r))
    rw [hd]
    refine ⟨3, Or.inr fun x => (sf_f_four3 w.n h5 x).trans ⟨?_, ?_⟩⟩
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
    rw [sfPos_succ alg _ hk π (t + 1)]
    exact sfCh_spec alg _ _ (sf_step alg h5 hE1 hE2 hIs hceStay hctrStay _ ih _)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
