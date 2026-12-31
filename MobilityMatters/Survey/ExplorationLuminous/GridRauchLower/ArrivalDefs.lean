module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.CornerBoxes

@[expose] public section

/-!
# Arrivals, their potential and the empty diagonal node (subtask of hub task 160)

Definitions shared by `ArrivalStart.lean`, `ArrivalWall.lean`, `ArrivalCorner.lean` and
`PairArrival.lean` (the rigorous form of [Rauch2021Chirality] Lemmas 3-7, pp. 101-103, for
`model_grid_fsync_perpetual`).  Constants: `R` (band), `Cs` (corner boxes), `Cb` (least potential),
with `R ≪ Cs ≪ Cb ≪ N`.  An *arrival* is a configuration in the band (`InBand`) or in a corner box
(`InCorner`); its potential `psiA` is `Cb` in a corner box, the offset of the robots' line at a
symmetric arrival (`SymArr`), the offset plus `Cs` elsewhere.  The node `(diagM Cb y, diagM Cb y)`
is the node kept empty while the potential is `y`.

| source | Lean name | status |
|---|---|---|
| definitions (arrivals, potential, segments) | `NearPair`, `InBand`, `InCorner`, `SymArr`, `lineOff`, `psiA`, `diagM`, `SegOK` | definitions |
| elementary facts | `diagM_bounds`, `diagM_sep`, `psiA_ge`, `psiA_corner`, `psiA_sym`, `psiA_other`, `nearPair_of_adj` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The robots of `c` are near each other: two of them within distance `5`. -/
def NearPair {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (c : Cfg p N N) : Prop :=
  ∃ i j, i ≠ j ∧ mNorm (gAx (pos p N N c j) - gAx (pos p N N c i)) ≤ 5

/-- The node `u` is within distance `r` of a vertical wall (first coordinate `0` or `N - 1`). -/
def NearX (N r : ℕ) (u : Fin N × Fin N) : Prop := u.1.val ≤ r ∨ N ≤ u.1.val + r + 1

/-- The node `u` is within distance `r` of a horizontal wall (second coordinate `0` or `N - 1`). -/
def NearY (N r : ℕ) (u : Fin N × Fin N) : Prop := u.2.val ≤ r ∨ N ≤ u.2.val + r + 1

/-- **The band**: the robots are near each other and one of them is within `R` of a wall. -/
def InBand {col K : ℕ} (p : EgoProgram col K) (N R : ℕ) (c : Cfg p N N) : Prop :=
  NearPair p N c ∧ ∃ i, NearX N R (pos p N N c i) ∨ NearY N R (pos p N N c i)

/-- **The corner boxes**: the robots are near each other and one of them is within `Cs` of a
vertical and of a horizontal wall. -/
def InCorner {col K : ℕ} (p : EgoProgram col K) (N Cs : ℕ) (c : Cfg p N N) : Prop :=
  NearPair p N c ∧ ∃ i, NearX N Cs (pos p N N c i) ∧ NearY N Cs (pos p N N c i)

/-- **A symmetric arrival**: the robots are pairwise adjacent, on one line perpendicular to a wall,
and all within `R` of that wall (the configuration in which a glider reaches a wall). -/
def SymArr {col K : ℕ} (p : EgoProgram col K) (N R : ℕ) (c : Cfg p N N) : Prop :=
  (∀ i j, i ≠ j → mNorm (gAx (pos p N N c j) - gAx (pos p N N c i)) = 1) ∧
    (((∀ i j, (pos p N N c i).1 = (pos p N N c j).1) ∧
        ((∀ i, (pos p N N c i).2.val ≤ R) ∨ ∀ i, N ≤ (pos p N N c i).2.val + R + 1)) ∨
      ((∀ i j, (pos p N N c i).2 = (pos p N N c j).2) ∧
        ((∀ i, (pos p N N c i).1.val ≤ R) ∨ ∀ i, N ≤ (pos p N N c i).1.val + R + 1)))

/-- The offset of the node `u`: the larger of its distances to the nearer vertical and to the
nearer horizontal wall (for a robot of a symmetric arrival off the corners: the distance of its
line from the nearer wall parallel to the line). -/
def lineOff (N : ℕ) (u : Fin N × Fin N) : ℕ :=
  max (min u.1.val (N - 1 - u.1.val)) (min u.2.val (N - 1 - u.2.val))

/-- **The potential** of an arrival, read at robot `i0`: `Cb` in a corner box; the offset of the
line (at least `Cb`) at a symmetric arrival; the offset plus `Cs` (at least `Cb`) elsewhere. -/
noncomputable def psiA {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb : ℕ) (i0 : Fin p.robots)
    (c : Cfg p N N) : ℕ :=
  open Classical in
  if InCorner p N Cs c then Cb
  else if SymArr p N R c then max Cb (lineOff N (pos p N N c i0))
  else max Cb (lineOff N (pos p N N c i0) + Cs)

/-- The coordinate of the diagonal node kept empty for the potential `y`: `Cb + 2`, or `Cb + 5`
when `y` is within `1` of `Cb + 2`.  It differs from `y` by at least `2`. -/
def diagM (Cb y : ℕ) : ℕ := if Cb + 1 ≤ y ∧ y ≤ Cb + 3 then Cb + 5 else Cb + 2

/-- **One segment of the adversary** from the arrival `d`: positive length `t`, ending in the band
or a corner box with a potential not larger, and keeping the diagonal node
`(diagM Cb y, diagM Cb y)` of the final potential `y` empty in rounds `1, …, t`. -/
def SegOK {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb : ℕ) (i0 : Fin p.robots) (d : Cfg p N N)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (t : ℕ) : Prop :=
  0 < t ∧ (InBand p N R (polConf p N N π d t) ∨ InCorner p N Cs (polConf p N N π d t)) ∧
    psiA p N R Cs Cb i0 (polConf p N N π d t) ≤ psiA p N R Cs Cb i0 d ∧
    ∀ s, 0 < s → s ≤ t → ∀ i,
      ¬ ((pos p N N (polConf p N N π d s) i).1.val = diagM Cb (psiA p N R Cs Cb i0 (polConf p N N π d t)) ∧
        (pos p N N (polConf p N N π d s) i).2.val = diagM Cb (psiA p N R Cs Cb i0 (polConf p N N π d t)))

/-- For all `Cb` and `y`, the coordinate `diagM Cb y` of the empty diagonal node lies between
`Cb + 2` and `Cb + 5`.  Used in `segOK_corner` and `segOK_line` to separate that node from robots
near a wall. -/
theorem diagM_bounds (Cb y : ℕ) : Cb + 2 ≤ diagM Cb y ∧ diagM Cb y ≤ Cb + 5 := by
  unfold diagM
  split_ifs <;> omega

/-- The empty diagonal node is off every line at offset `y`: it differs from `y` by `2` or more. -/
theorem diagM_sep (Cb y : ℕ) : y + 2 ≤ diagM Cb y ∨ diagM Cb y + 2 ≤ y := by
  unfold diagM
  split_ifs <;> omega

/-- The potential `psiA` of every configuration is at least `Cb`; `c` need not be an arrival.
Used in `segOK_corner`: a segment that ends in a corner box does not increase the potential. -/
theorem psiA_ge {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb : ℕ) (i0 : Fin p.robots)
    (c : Cfg p N N) : Cb ≤ psiA p N R Cs Cb i0 c := by
  unfold psiA
  split_ifs <;> omega

/-- In a corner box (`InCorner`) the potential is exactly `Cb`, also when the configuration is a
symmetric arrival.  Used in `segOK_corner` and `segOK_line`. -/
theorem psiA_corner {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb : ℕ) (i0 : Fin p.robots)
    (c : Cfg p N N) (h : InCorner p N Cs c) : psiA p N R Cs Cb i0 c = Cb := by
  unfold psiA
  simp [h]

/-- At a symmetric arrival (`SymArr`) outside the corner boxes, the potential is the larger of `Cb`
and the offset `lineOff` of the node of robot `i0`.  Used in `segOK_line` and `arrivalWallStep`. -/
theorem psiA_sym {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb : ℕ) (i0 : Fin p.robots)
    (c : Cfg p N N) (hc : ¬ InCorner p N Cs c) (hs : SymArr p N R c) :
    psiA p N R Cs Cb i0 c = max Cb (lineOff N (pos p N N c i0)) := by
  unfold psiA
  simp [hc, hs]

/-- For a configuration that is neither in a corner box nor a symmetric arrival, the potential is
the larger of `Cb` and the offset `lineOff` of the node of robot `i0` plus `Cs`.  Used in
`arrivalWallStep`. -/
theorem psiA_other {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb : ℕ) (i0 : Fin p.robots)
    (c : Cfg p N N) (hc : ¬ InCorner p N Cs c) (hs : ¬ SymArr p N R c) :
    psiA p N R Cs Cb i0 c = max Cb (lineOff N (pos p N N c i0) + Cs) := by
  unfold psiA
  simp [hc, hs]

/-- Two adjacent robots are near each other. -/
theorem nearPair_of_adj {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (c : Cfg p N N)
    (i j : Fin p.robots) (hij : i ≠ j)
    (h : mNorm (gAx (pos p N N c j) - gAx (pos p N N c i)) = 1) : NearPair p N c := by
  exact ⟨i, j, hij, by omega⟩

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
