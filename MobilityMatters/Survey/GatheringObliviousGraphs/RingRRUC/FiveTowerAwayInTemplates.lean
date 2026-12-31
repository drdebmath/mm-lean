module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInBlocks

@[expose] public section

/-!
# Finite block traces for the five-ring outward-end branch

| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5 (tower branch) | `templates` | PROVED |

Each row lists the positions in cyclic activation order, starting from slot zero.
A certificate checks the destination in every row, including the step that returns
to the first row of the cycle. For four-node inner moves that stay, the eight
tables distinguish exact minimum populations from populations above the minimum.
For inner moves that cross, one table has a stretchable slot at every start node.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn

/-- Indexing a periodic trace by `traceIndex pre period hp t` does not change the cyclic slot: when `m` divides `period`, the slot of the indexed row is `slot hm t`. -/
private theorem traceIndex_slot {m pre period : ℕ} (hm : 0 < m) (hp : 0 < period)
    (hd : m ∣ period) (t : ℕ) :
    slot hm (traceIndex pre period hp t).val = slot hm t := by
  unfold traceIndex
  split
  · rfl
  · rename_i h
    apply Fin.ext
    change (pre + (t - pre) % period) % m = t % m
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
    congr 1
    omega

/-- Stepping one step past the row indexed by `traceIndex pre period hp t` gives the row for `t + 1`: the successor of `traceIndex pre period hp t` is `traceIndex pre period hp (t + 1)`. -/
private theorem traceIndex_succ {pre period : ℕ} (hp : 0 < period) (t : ℕ) :
    traceIndex pre period hp ((traceIndex pre period hp t).val + 1) =
      traceIndex pre period hp (t + 1) := by
  by_cases h : t < pre
  · simp [traceIndex, h]
  have ha : ¬ pre + (t - pre) % period + 1 < pre := by omega
  have hb : ¬ t + 1 < pre := by omega
  have hv : (traceIndex pre period hp t).val = pre + (t - pre) % period := by
    unfold traceIndex
    rw [dite_eq_right h]
  rw [hv]
  apply Fin.ext
  simp only [traceIndex, dite_eq_right ha, dite_eq_right hb]
  have hs : pre + (t - pre) % period + 1 - pre = (t - pre) % period + 1 := by omega
  rw [hs, Nat.mod_add_mod]
  congr 2
  omega

/-- Promotes a finite `Certificate` for `rows` to a `BlockTrace` for the infinite trace obtained by repeating `rows` via `traceIndex pre period hp`. Requires `m ∣ period`, so the cyclic slot is preserved across the period boundary. -/
private theorem checkedTrace {m : ℕ} (hm : 0 < m) (cross : Bool) (stretch : Fin m → Bool)
    {pre period : ℕ} (hp : 0 < period) (hd : m ∣ period)
    (rows : Fin (pre + period) → Fin m → ZMod 5)
    (hc : Certificate hm cross stretch pre period hp rows) :
    BlockTrace hm cross stretch (fun t => rows (traceIndex pre period hp t)) := by
  intro t
  simpa only [traceIndex_slot hm hp hd t, traceIndex_succ hp t] using
    hc (traceIndex pre period hp t)

/-- The sampled number of robots at node `x` in a first row: `a` at node `0`, `b` at node `1`, `c` at node `3`, and `0` at every other node. -/
def sampleSize (a b c : ℕ) (x : ZMod 5) : ℕ :=
  if x = 0 then a else if x = 1 then b else if x = 3 then c else 0

/-- `HasRoom size extra x lower` says `size x` is at least `lower`, and any strict excess (`lower < size x`) forces `x` to belong to `extra`, the set of nodes allowed to have extra robots. -/
def HasRoom (size : ZMod 5 → ℕ) (extra : Finset (ZMod 5))
    (x : ZMod 5) (lower : ℕ) : Prop :=
  lower ≤ size x ∧ (lower < size x → x ∈ extra)

/-- A first row whose node counts are exactly `sampleSize a b c`, with `HasRoom` bounds `a`, `b` and `c` at nodes `0`, `1` and `3` respectively, fits `size` as a `Fits` witness: every excess node in `extra` has a stretchable slot in the row, and `hs` supplies the zero counts at the remaining nodes. -/
private theorem fitSample {m : ℕ} {row : Fin m → ZMod 5} {stretch : Fin m → Bool}
    {size : ZMod 5 → ℕ} (hs : StartSizes size) {extra : Finset (ZMod 5)} {a b c : ℕ}
    (h0 : HasRoom size extra 0 a) (h1 : HasRoom size extra 1 b)
    (h3 : HasRoom size extra 3 c)
    (hcount : ∀ x, sizeAt row x = sampleSize a b c x)
    (hslots : ∀ x ∈ extra, ∃ j, row j = x ∧ stretch j = true) :
    Fits row stretch size := by
  intro x
  have h : HasRoom size extra x (sampleSize a b c x) := by
    by_cases hzero : x = 0
    · subst x
      simpa [sampleSize] using h0
    by_cases hone : x = 1
    · subst x
      simpa [sampleSize, show (1 : ZMod 5) ≠ 0 by decide] using h1
    by_cases hthree : x = 3
    · subst x
      simpa [sampleSize, hzero, hone] using h3
    simp [HasRoom, sampleSize, hzero, hone, hthree, hs.2.2.2 x hzero hone hthree]
  rw [hcount]
  exact ⟨h.1, fun hlt => hslots x (h.2 hlt)⟩

/-- For any admissible starting sizes `hs : StartSizes size`, there is a crossing template (`Template true size`), exhibited with preperiod `2`, period `25` and sampled sizes `2, 1, 2` at nodes `0, 1, 3`. -/
private theorem crossTemplate (size : ZMod 5 → ℕ) (hs : StartSizes size) :
    Template true size := by
  let stretch : Fin 5 → Bool := ![true, true, false, true, false]
  let rows : Fin 27 → Fin 5 → ZMod 5 := ![
    ![3, 0, 3, 1, 0], ![2, 0, 3, 1, 0], ![2, 1, 3, 1, 0],
    ![2, 1, 2, 1, 0], ![2, 1, 2, 0, 0], ![2, 1, 2, 0, 4],
    ![1, 1, 2, 0, 4], ![1, 0, 2, 0, 4], ![1, 0, 1, 0, 4],
    ![1, 0, 1, 4, 4], ![1, 0, 1, 4, 3], ![0, 0, 1, 4, 3],
    ![0, 4, 1, 4, 3], ![0, 4, 0, 4, 3], ![0, 4, 0, 3, 3],
    ![0, 4, 0, 3, 2], ![4, 4, 0, 3, 2], ![4, 3, 0, 3, 2],
    ![4, 3, 4, 3, 2], ![4, 3, 4, 2, 2], ![4, 3, 4, 2, 1],
    ![3, 3, 4, 2, 1], ![3, 2, 4, 2, 1], ![3, 2, 3, 2, 1],
    ![3, 2, 3, 1, 1], ![3, 2, 3, 1, 0], ![2, 2, 3, 1, 0]]
  refine ⟨5, by decide, stretch, fun t => rows (traceIndex 2 25 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) true stretch (pre := 2) (period := 25)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {0, 1, 3}) (a := 2) (b := 1) (c := 2) ?_ ?_ ?_ ?_ ?_
    · exact ⟨hs.1, fun _ => by decide⟩
    · exact ⟨hs.2.1, fun _ => by decide⟩
    · exact ⟨hs.2.2.1, fun _ => by decide⟩
    · decide +kernel
    · decide +kernel

/-- A non-crossing template (`Template false size`) for admissible sizes with exactly `size 0 = 2`, `size 1 = 1` and `size 3 = 2`, using preperiod `1`, period `45` and no extra nodes. -/
private theorem stay212 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : size 0 = 2) (h1 : size 1 = 1) (h3 : size 3 = 2) :
    Template false size := by
  let stretch : Fin 5 → Bool := ![false, false, false, false, false]
  let rows : Fin 46 → Fin 5 → ZMod 5 := ![
    ![3, 0, 3, 0, 1], ![4, 0, 3, 0, 1], ![4, 0, 3, 0, 1],
    ![4, 0, 4, 0, 1], ![4, 0, 4, 4, 1], ![4, 0, 4, 4, 2],
    ![4, 0, 4, 4, 2], ![4, 0, 4, 4, 2], ![4, 0, 4, 4, 2],
    ![4, 0, 4, 4, 2], ![4, 0, 4, 4, 1], ![3, 0, 4, 4, 1],
    ![3, 0, 4, 4, 1], ![3, 0, 4, 4, 1], ![3, 0, 4, 4, 1],
    ![3, 0, 4, 4, 0], ![2, 0, 4, 4, 0], ![2, 0, 4, 4, 0],
    ![2, 0, 4, 4, 0], ![2, 0, 4, 4, 0], ![2, 0, 4, 4, 0],
    ![3, 0, 4, 4, 0], ![3, 1, 4, 4, 0], ![3, 1, 4, 4, 0],
    ![3, 1, 4, 4, 0], ![3, 1, 4, 4, 0], ![4, 1, 4, 4, 0],
    ![4, 2, 4, 4, 0], ![4, 2, 4, 4, 0], ![4, 2, 4, 4, 0],
    ![4, 2, 4, 4, 0], ![4, 2, 4, 4, 0], ![4, 1, 4, 4, 0],
    ![4, 1, 3, 4, 0], ![4, 1, 3, 4, 0], ![4, 1, 3, 4, 0],
    ![4, 1, 3, 4, 0], ![4, 0, 3, 4, 0], ![4, 0, 2, 4, 0],
    ![4, 0, 2, 4, 0], ![4, 0, 2, 4, 0], ![4, 0, 2, 4, 0],
    ![4, 0, 2, 4, 0], ![4, 0, 3, 4, 0], ![4, 0, 3, 0, 0],
    ![4, 0, 3, 0, 1]]
  refine ⟨5, by decide, stretch, fun t => rows (traceIndex 1 45 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 1) (period := 45)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := ∅) (a := 2) (b := 1) (c := 2) ?_ ?_ ?_ ?_ ?_
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · decide +kernel
    · decide +kernel

/-- A non-crossing template (`Template false size`) for admissible sizes with `size 0 = 2`, `size 1 = 1` and `3 ≤ size 3`, using preperiod `1`, period `54` and extra node `3`. -/
private theorem stay213 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : size 0 = 2) (h1 : size 1 = 1) (h3 : 3 ≤ size 3) :
    Template false size := by
  let stretch : Fin 6 → Bool := ![false, false, false, true, false, false]
  let rows : Fin 55 → Fin 6 → ZMod 5 := ![
    ![3, 0, 3, 3, 1, 0], ![4, 0, 3, 3, 1, 0], ![4, 0, 3, 3, 1, 0],
    ![4, 0, 4, 3, 1, 0], ![4, 0, 4, 4, 1, 0], ![4, 0, 4, 4, 2, 0],
    ![4, 0, 4, 4, 2, 0], ![4, 0, 4, 4, 2, 0], ![4, 0, 4, 4, 2, 0],
    ![4, 0, 4, 4, 2, 0], ![4, 0, 4, 4, 2, 0], ![4, 0, 4, 4, 1, 0],
    ![4, 0, 4, 4, 1, 1], ![3, 0, 4, 4, 1, 1], ![3, 0, 4, 4, 1, 1],
    ![3, 0, 4, 4, 1, 1], ![3, 0, 4, 4, 1, 1], ![3, 0, 4, 4, 0, 1],
    ![3, 0, 4, 4, 0, 0], ![2, 0, 4, 4, 0, 0], ![2, 0, 4, 4, 0, 0],
    ![2, 0, 4, 4, 0, 0], ![2, 0, 4, 4, 0, 0], ![2, 0, 4, 4, 0, 0],
    ![2, 0, 4, 4, 0, 0], ![3, 0, 4, 4, 0, 0], ![3, 1, 4, 4, 0, 0],
    ![3, 1, 4, 4, 0, 0], ![3, 1, 4, 4, 0, 0], ![3, 1, 4, 4, 0, 0],
    ![3, 1, 4, 4, 0, 0], ![4, 1, 4, 4, 0, 0], ![4, 2, 4, 4, 0, 0],
    ![4, 2, 4, 4, 0, 0], ![4, 2, 4, 4, 0, 0], ![4, 2, 4, 4, 0, 0],
    ![4, 2, 4, 4, 0, 0], ![4, 2, 4, 4, 0, 0], ![4, 1, 4, 4, 0, 0],
    ![4, 1, 3, 4, 0, 0], ![4, 1, 3, 4, 0, 0], ![4, 1, 3, 4, 0, 0],
    ![4, 1, 3, 4, 0, 0], ![4, 1, 3, 4, 0, 0], ![4, 0, 3, 4, 0, 0],
    ![4, 0, 2, 4, 0, 0], ![4, 0, 2, 4, 0, 0], ![4, 0, 2, 4, 0, 0],
    ![4, 0, 2, 4, 0, 0], ![4, 0, 2, 4, 0, 0], ![4, 0, 2, 4, 0, 0],
    ![4, 0, 3, 4, 0, 0], ![4, 0, 3, 3, 0, 0], ![4, 0, 3, 3, 1, 0],
    ![4, 0, 3, 3, 1, 0]]
  refine ⟨6, by decide, stretch, fun t => rows (traceIndex 1 54 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 1) (period := 54)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {3}) (a := 2) (b := 1) (c := 3) ?_ ?_ ?_ ?_ ?_
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨h3, fun _ => by decide⟩
    · decide +kernel
    · decide +kernel

/-- A non-crossing template (`Template false size`) for admissible sizes with `size 0 = 2`, `2 ≤ size 1` and `size 3 = 2`, using preperiod `1`, period `54` and extra node `1`. -/
private theorem stay222 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : size 0 = 2) (h1 : 2 ≤ size 1) (h3 : size 3 = 2) :
    Template false size := by
  let stretch : Fin 6 → Bool := ![false, false, true, false, false, false]
  let rows : Fin 55 → Fin 6 → ZMod 5 := ![
    ![3, 1, 1, 3, 0, 0], ![4, 1, 1, 3, 0, 0], ![4, 0, 1, 3, 0, 0],
    ![4, 0, 0, 3, 0, 0], ![4, 0, 0, 2, 0, 0], ![4, 0, 0, 2, 0, 0],
    ![4, 0, 0, 2, 0, 0], ![4, 0, 0, 2, 0, 0], ![4, 0, 0, 2, 0, 0],
    ![4, 0, 0, 2, 0, 0], ![4, 0, 0, 3, 0, 0], ![4, 0, 0, 3, 1, 0],
    ![4, 0, 0, 3, 1, 0], ![4, 0, 0, 3, 1, 0], ![4, 0, 0, 3, 1, 0],
    ![4, 0, 0, 3, 1, 0], ![4, 0, 0, 4, 1, 0], ![4, 0, 0, 4, 2, 0],
    ![4, 0, 0, 4, 2, 0], ![4, 0, 0, 4, 2, 0], ![4, 0, 0, 4, 2, 0],
    ![4, 0, 0, 4, 2, 0], ![4, 0, 0, 4, 2, 0], ![4, 0, 0, 4, 1, 0],
    ![4, 0, 0, 4, 1, 1], ![3, 0, 0, 4, 1, 1], ![3, 0, 0, 4, 1, 1],
    ![3, 0, 0, 4, 1, 1], ![3, 0, 0, 4, 1, 1], ![3, 0, 0, 4, 0, 1],
    ![3, 0, 0, 4, 0, 0], ![2, 0, 0, 4, 0, 0], ![2, 0, 0, 4, 0, 0],
    ![2, 0, 0, 4, 0, 0], ![2, 0, 0, 4, 0, 0], ![2, 0, 0, 4, 0, 0],
    ![2, 0, 0, 4, 0, 0], ![3, 0, 0, 4, 0, 0], ![3, 1, 0, 4, 0, 0],
    ![3, 1, 0, 4, 0, 0], ![3, 1, 0, 4, 0, 0], ![3, 1, 0, 4, 0, 0],
    ![3, 1, 0, 4, 0, 0], ![4, 1, 0, 4, 0, 0], ![4, 2, 0, 4, 0, 0],
    ![4, 2, 0, 4, 0, 0], ![4, 2, 0, 4, 0, 0], ![4, 2, 0, 4, 0, 0],
    ![4, 2, 0, 4, 0, 0], ![4, 2, 0, 4, 0, 0], ![4, 1, 0, 4, 0, 0],
    ![4, 1, 1, 4, 0, 0], ![4, 1, 1, 3, 0, 0], ![4, 1, 1, 3, 0, 0],
    ![4, 1, 1, 3, 0, 0]]
  refine ⟨6, by decide, stretch, fun t => rows (traceIndex 1 54 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 1) (period := 54)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {1}) (a := 2) (b := 2) (c := 2) ?_ ?_ ?_ ?_ ?_
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨h1, fun _ => by decide⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · decide +kernel
    · decide +kernel

/-- A non-crossing template (`Template false size`) for admissible sizes with `size 0 = 2`, `2 ≤ size 1` and `3 ≤ size 3`, using preperiod `2`, period `63` and extra nodes `1` and `3`. -/
private theorem stay223 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : size 0 = 2) (h1 : 2 ≤ size 1) (h3 : 3 ≤ size 3) :
    Template false size := by
  let stretch : Fin 7 → Bool := ![false, false, false, true, false, true, false]
  let rows : Fin 65 → Fin 7 → ZMod 5 := ![
    ![3, 0, 3, 3, 0, 1, 1], ![2, 0, 3, 3, 0, 1, 1], ![2, 1, 3, 3, 0, 1, 1],
    ![2, 1, 2, 3, 0, 1, 1], ![2, 1, 2, 2, 0, 1, 1], ![2, 1, 2, 2, 4, 1, 1],
    ![2, 1, 2, 2, 4, 1, 1], ![2, 1, 2, 2, 4, 1, 1], ![2, 1, 2, 2, 4, 1, 1],
    ![2, 1, 2, 2, 4, 1, 1], ![2, 1, 2, 2, 4, 1, 1], ![2, 1, 2, 2, 4, 1, 1],
    ![2, 1, 2, 2, 0, 1, 1], ![2, 1, 2, 2, 0, 0, 1], ![2, 1, 2, 2, 0, 0, 0],
    ![3, 1, 2, 2, 0, 0, 0], ![3, 1, 2, 2, 0, 0, 0], ![3, 1, 2, 2, 0, 0, 0],
    ![3, 1, 2, 2, 0, 0, 0], ![3, 1, 2, 2, 1, 0, 0], ![3, 1, 2, 2, 1, 1, 0],
    ![3, 1, 2, 2, 1, 1, 1], ![4, 1, 2, 2, 1, 1, 1], ![4, 1, 2, 2, 1, 1, 1],
    ![4, 1, 2, 2, 1, 1, 1], ![4, 1, 2, 2, 1, 1, 1], ![4, 1, 2, 2, 1, 1, 1],
    ![4, 1, 2, 2, 1, 1, 1], ![4, 1, 2, 2, 1, 1, 1], ![3, 1, 2, 2, 1, 1, 1],
    ![3, 0, 2, 2, 1, 1, 1], ![3, 0, 2, 2, 1, 1, 1], ![3, 0, 2, 2, 1, 1, 1],
    ![3, 0, 2, 2, 1, 1, 1], ![3, 0, 2, 2, 1, 1, 1], ![3, 0, 2, 2, 1, 1, 1],
    ![2, 0, 2, 2, 1, 1, 1], ![2, 4, 2, 2, 1, 1, 1], ![2, 4, 2, 2, 1, 1, 1],
    ![2, 4, 2, 2, 1, 1, 1], ![2, 4, 2, 2, 1, 1, 1], ![2, 4, 2, 2, 1, 1, 1],
    ![2, 4, 2, 2, 1, 1, 1], ![2, 4, 2, 2, 1, 1, 1], ![2, 0, 2, 2, 1, 1, 1],
    ![2, 0, 3, 2, 1, 1, 1], ![2, 0, 3, 2, 1, 1, 1], ![2, 0, 3, 2, 1, 1, 1],
    ![2, 0, 3, 2, 1, 1, 1], ![2, 0, 3, 2, 1, 1, 1], ![2, 0, 3, 2, 1, 1, 1],
    ![2, 1, 3, 2, 1, 1, 1], ![2, 1, 4, 2, 1, 1, 1], ![2, 1, 4, 2, 1, 1, 1],
    ![2, 1, 4, 2, 1, 1, 1], ![2, 1, 4, 2, 1, 1, 1], ![2, 1, 4, 2, 1, 1, 1],
    ![2, 1, 4, 2, 1, 1, 1], ![2, 1, 4, 2, 1, 1, 1], ![2, 1, 3, 2, 1, 1, 1],
    ![2, 1, 3, 3, 1, 1, 1], ![2, 1, 3, 3, 0, 1, 1], ![2, 1, 3, 3, 0, 1, 1],
    ![2, 1, 3, 3, 0, 1, 1], ![2, 1, 3, 3, 0, 1, 1]]
  refine ⟨7, by decide, stretch, fun t => rows (traceIndex 2 63 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 2) (period := 63)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {1, 3}) (a := 2) (b := 2) (c := 3) ?_ ?_ ?_ ?_ ?_
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨h1, fun _ => by decide⟩
    · exact ⟨h3, fun _ => by decide⟩
    · decide +kernel
    · decide +kernel

/-- A non-crossing template (`Template false size`) for admissible sizes with `3 ≤ size 0`, `size 1 = 1` and `size 3 = 2`, using preperiod `2`, period `48` and extra node `0`. -/
private theorem stay312 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : 3 ≤ size 0) (h1 : size 1 = 1) (h3 : size 3 = 2) :
    Template false size := by
  let stretch : Fin 6 → Bool := ![true, false, false, false, false, false]
  let rows : Fin 50 → Fin 6 → ZMod 5 := ![
    ![0, 3, 1, 3, 0, 0], ![0, 3, 1, 3, 0, 0], ![0, 4, 1, 3, 0, 0],
    ![0, 4, 0, 3, 0, 0], ![0, 4, 0, 2, 0, 0], ![0, 4, 0, 2, 0, 0],
    ![0, 4, 0, 2, 0, 0], ![0, 4, 0, 2, 0, 0], ![0, 4, 0, 2, 0, 0],
    ![0, 4, 0, 2, 0, 0], ![0, 4, 0, 1, 0, 0], ![0, 4, 0, 1, 1, 0],
    ![0, 4, 0, 1, 1, 4], ![1, 4, 0, 1, 1, 4], ![1, 3, 0, 1, 1, 4],
    ![1, 3, 0, 1, 1, 4], ![1, 3, 0, 0, 1, 4], ![1, 3, 0, 0, 0, 4],
    ![1, 3, 0, 0, 0, 4], ![0, 3, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 4],
    ![0, 2, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 4],
    ![0, 2, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 4], ![0, 1, 0, 0, 0, 4],
    ![0, 1, 1, 0, 0, 4], ![0, 1, 1, 4, 0, 4], ![0, 1, 1, 4, 1, 4],
    ![0, 1, 1, 4, 1, 3], ![0, 1, 1, 4, 1, 3], ![0, 0, 1, 4, 1, 3],
    ![0, 0, 0, 4, 1, 3], ![0, 0, 0, 4, 1, 3], ![0, 0, 0, 4, 0, 3],
    ![0, 0, 0, 4, 0, 2], ![0, 0, 0, 4, 0, 2], ![0, 0, 0, 4, 0, 2],
    ![0, 0, 0, 4, 0, 2], ![0, 0, 0, 4, 0, 2], ![0, 0, 0, 4, 0, 2],
    ![0, 0, 0, 4, 0, 1], ![1, 0, 0, 4, 0, 1], ![1, 4, 0, 4, 0, 1],
    ![1, 4, 1, 4, 0, 1], ![1, 4, 1, 3, 0, 1], ![1, 4, 1, 3, 0, 1],
    ![1, 4, 1, 3, 0, 0], ![0, 4, 1, 3, 0, 0]]
  refine ⟨6, by decide, stretch, fun t => rows (traceIndex 2 48 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 2) (period := 48)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {0}) (a := 3) (b := 1) (c := 2) ?_ ?_ ?_ ?_ ?_
    · exact ⟨h0, fun _ => by decide⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · decide +kernel
    · decide +kernel

private theorem stay313 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : 3 ≤ size 0) (h1 : size 1 = 1) (h3 : 3 ≤ size 3) :
    Template false size := by
  let stretch : Fin 7 → Bool := ![false, true, false, false, false, true, false]
  let rows : Fin 63 → Fin 7 → ZMod 5 := ![
    ![0, 0, 1, 0, 3, 3, 3], ![0, 0, 1, 0, 3, 3, 3], ![0, 0, 1, 0, 3, 3, 3],
    ![0, 0, 1, 0, 3, 3, 3], ![0, 0, 1, 0, 3, 3, 3], ![0, 0, 1, 0, 4, 3, 3],
    ![0, 0, 1, 0, 4, 4, 3], ![0, 0, 1, 0, 4, 4, 4], ![1, 0, 1, 0, 4, 4, 4],
    ![1, 4, 1, 0, 4, 4, 4], ![1, 4, 2, 0, 4, 4, 4], ![1, 4, 2, 0, 4, 4, 4],
    ![1, 4, 2, 0, 0, 4, 4], ![1, 4, 2, 0, 0, 0, 4], ![1, 4, 2, 0, 0, 0, 0],
    ![1, 4, 2, 0, 0, 0, 0], ![1, 0, 2, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0, 0],
    ![1, 0, 3, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0, 0],
    ![1, 0, 3, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0, 0], ![1, 0, 3, 0, 0, 0, 0],
    ![1, 0, 4, 0, 0, 0, 0], ![1, 0, 4, 4, 0, 0, 0], ![1, 0, 4, 4, 1, 0, 0],
    ![1, 0, 4, 4, 1, 4, 0], ![1, 0, 4, 4, 1, 4, 1], ![2, 0, 4, 4, 1, 4, 1],
    ![2, 0, 4, 4, 1, 4, 1], ![2, 0, 0, 4, 1, 4, 1], ![2, 0, 0, 0, 1, 4, 1],
    ![2, 0, 0, 0, 1, 4, 1], ![2, 0, 0, 0, 1, 0, 1], ![2, 0, 0, 0, 1, 0, 0],
    ![3, 0, 0, 0, 1, 0, 0], ![3, 0, 0, 0, 1, 0, 0], ![3, 0, 0, 0, 1, 0, 0],
    ![3, 0, 0, 0, 1, 0, 0], ![3, 0, 0, 0, 1, 0, 0], ![3, 0, 0, 0, 1, 0, 0],
    ![3, 0, 0, 0, 1, 0, 0], ![4, 0, 0, 0, 1, 0, 0], ![4, 4, 0, 0, 1, 0, 0],
    ![4, 4, 1, 0, 1, 0, 0], ![4, 4, 1, 4, 1, 0, 0], ![4, 4, 1, 4, 2, 0, 0],
    ![4, 4, 1, 4, 2, 0, 0], ![4, 4, 1, 4, 2, 0, 0], ![0, 4, 1, 4, 2, 0, 0],
    ![0, 0, 1, 4, 2, 0, 0], ![0, 0, 1, 4, 2, 0, 0], ![0, 0, 1, 0, 2, 0, 0],
    ![0, 0, 1, 0, 3, 0, 0], ![0, 0, 1, 0, 3, 0, 0], ![0, 0, 1, 0, 3, 0, 0],
    ![0, 0, 1, 0, 3, 0, 0], ![0, 0, 1, 0, 3, 0, 0], ![0, 0, 1, 0, 3, 0, 0],
    ![0, 0, 1, 0, 3, 0, 0], ![0, 0, 1, 0, 4, 0, 0], ![0, 0, 1, 0, 4, 4, 0]]
  refine ⟨7, by decide, stretch, fun t => rows (traceIndex 7 56 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 7) (period := 56)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {0, 3}) (a := 3) (b := 1) (c := 3) ?_ ?_ ?_ ?_ ?_
    · exact ⟨h0, fun _ => by decide⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨h3, fun _ => by decide⟩
    · decide +kernel
    · decide +kernel

private theorem stay322 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : 3 ≤ size 0) (h1 : 2 ≤ size 1) (h3 : size 3 = 2) :
    Template false size := by
  let stretch : Fin 7 → Bool := ![true, false, false, false, true, false, false]
  let rows : Fin 60 → Fin 7 → ZMod 5 := ![
    ![0, 0, 0, 3, 1, 1, 3], ![0, 0, 0, 3, 1, 1, 3], ![0, 0, 0, 3, 1, 1, 3],
    ![0, 0, 0, 3, 1, 1, 3], ![0, 0, 0, 4, 1, 1, 3], ![0, 0, 0, 4, 0, 1, 3],
    ![0, 0, 0, 4, 0, 0, 3], ![0, 0, 0, 4, 0, 0, 2], ![0, 0, 0, 4, 0, 0, 2],
    ![0, 0, 0, 4, 0, 0, 2], ![0, 0, 0, 4, 0, 0, 2], ![0, 0, 0, 4, 0, 0, 2],
    ![0, 0, 0, 4, 0, 0, 2], ![0, 0, 0, 4, 0, 0, 2], ![0, 0, 0, 4, 0, 0, 1],
    ![1, 0, 0, 4, 0, 0, 1], ![1, 4, 0, 4, 0, 0, 1], ![1, 4, 1, 4, 0, 0, 1],
    ![1, 4, 1, 3, 0, 0, 1], ![1, 4, 1, 3, 0, 0, 1], ![1, 4, 1, 3, 0, 0, 1],
    ![1, 4, 1, 3, 0, 0, 0], ![0, 4, 1, 3, 0, 0, 0], ![0, 4, 1, 3, 0, 0, 0],
    ![0, 4, 0, 3, 0, 0, 0], ![0, 4, 0, 2, 0, 0, 0], ![0, 4, 0, 2, 0, 0, 0],
    ![0, 4, 0, 2, 0, 0, 0], ![0, 4, 0, 2, 0, 0, 0], ![0, 4, 0, 2, 0, 0, 0],
    ![0, 4, 0, 2, 0, 0, 0], ![0, 4, 0, 2, 0, 0, 0], ![0, 4, 0, 1, 0, 0, 0],
    ![0, 4, 0, 1, 1, 0, 0], ![0, 4, 0, 1, 1, 1, 0], ![0, 4, 0, 1, 1, 1, 4],
    ![1, 4, 0, 1, 1, 1, 4], ![1, 3, 0, 1, 1, 1, 4], ![1, 3, 0, 1, 1, 1, 4],
    ![1, 3, 0, 0, 1, 1, 4], ![1, 3, 0, 0, 0, 1, 4], ![1, 3, 0, 0, 0, 0, 4],
    ![1, 3, 0, 0, 0, 0, 4], ![0, 3, 0, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 0, 4],
    ![0, 2, 0, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 0, 4],
    ![0, 2, 0, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 0, 4], ![0, 2, 0, 0, 0, 0, 4],
    ![0, 1, 0, 0, 0, 0, 4], ![0, 1, 1, 0, 0, 0, 4], ![0, 1, 1, 4, 0, 0, 4],
    ![0, 1, 1, 4, 1, 0, 4], ![0, 1, 1, 4, 1, 1, 4], ![0, 1, 1, 4, 1, 1, 3],
    ![0, 1, 1, 4, 1, 1, 3], ![0, 0, 1, 4, 1, 1, 3], ![0, 0, 0, 4, 1, 1, 3]]
  refine ⟨7, by decide, stretch, fun t => rows (traceIndex 4 56 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 4) (period := 56)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {0, 1}) (a := 3) (b := 2) (c := 2) ?_ ?_ ?_ ?_ ?_
    · exact ⟨h0, fun _ => by decide⟩
    · exact ⟨h1, fun _ => by decide⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · decide +kernel
    · decide +kernel

private theorem stay323 (size : ZMod 5 → ℕ) (hs : StartSizes size)
    (h0 : 3 ≤ size 0) (h1 : 2 ≤ size 1) (h3 : 3 ≤ size 3) :
    Template false size := by
  let stretch : Fin 8 → Bool := ![false, false, true, false, true, true, false, false]
  let rows : Fin 75 → Fin 8 → ZMod 5 := ![
    ![3, 0, 1, 3, 3, 0, 1, 0], ![4, 0, 1, 3, 3, 0, 1, 0], ![4, 0, 1, 3, 3, 0, 1, 0],
    ![4, 0, 0, 3, 3, 0, 1, 0], ![4, 0, 0, 4, 3, 0, 1, 0], ![4, 0, 0, 4, 4, 0, 1, 0],
    ![4, 0, 0, 4, 4, 4, 1, 0], ![4, 0, 0, 4, 4, 4, 2, 0], ![4, 0, 0, 4, 4, 4, 2, 0],
    ![4, 0, 0, 4, 4, 4, 2, 0], ![4, 0, 0, 4, 4, 4, 2, 0], ![4, 0, 0, 4, 4, 4, 2, 0],
    ![4, 0, 0, 4, 4, 4, 2, 0], ![4, 0, 0, 4, 4, 4, 2, 0], ![4, 0, 0, 4, 4, 4, 2, 0],
    ![4, 0, 0, 4, 4, 4, 1, 0], ![4, 0, 0, 4, 4, 4, 1, 1], ![3, 0, 0, 4, 4, 4, 1, 1],
    ![3, 0, 0, 4, 4, 4, 1, 1], ![3, 0, 0, 4, 4, 4, 1, 1], ![3, 0, 0, 4, 4, 4, 1, 1],
    ![3, 0, 0, 4, 4, 4, 1, 1], ![3, 0, 0, 4, 4, 4, 1, 1], ![3, 0, 0, 4, 4, 4, 0, 1],
    ![3, 0, 0, 4, 4, 4, 0, 0], ![2, 0, 0, 4, 4, 4, 0, 0], ![2, 0, 0, 4, 4, 4, 0, 0],
    ![2, 0, 0, 4, 4, 4, 0, 0], ![2, 0, 0, 4, 4, 4, 0, 0], ![2, 0, 0, 4, 4, 4, 0, 0],
    ![2, 0, 0, 4, 4, 4, 0, 0], ![2, 0, 0, 4, 4, 4, 0, 0], ![2, 0, 0, 4, 4, 4, 0, 0],
    ![3, 0, 0, 4, 4, 4, 0, 0], ![3, 1, 0, 4, 4, 4, 0, 0], ![3, 1, 0, 4, 4, 4, 0, 0],
    ![3, 1, 0, 4, 4, 4, 0, 0], ![3, 1, 0, 4, 4, 4, 0, 0], ![3, 1, 0, 4, 4, 4, 0, 0],
    ![3, 1, 0, 4, 4, 4, 0, 0], ![3, 1, 0, 4, 4, 4, 0, 0], ![4, 1, 0, 4, 4, 4, 0, 0],
    ![4, 2, 0, 4, 4, 4, 0, 0], ![4, 2, 0, 4, 4, 4, 0, 0], ![4, 2, 0, 4, 4, 4, 0, 0],
    ![4, 2, 0, 4, 4, 4, 0, 0], ![4, 2, 0, 4, 4, 4, 0, 0], ![4, 2, 0, 4, 4, 4, 0, 0],
    ![4, 2, 0, 4, 4, 4, 0, 0], ![4, 2, 0, 4, 4, 4, 0, 0], ![4, 1, 0, 4, 4, 4, 0, 0],
    ![4, 1, 1, 4, 4, 4, 0, 0], ![4, 1, 1, 3, 4, 4, 0, 0], ![4, 1, 1, 3, 4, 4, 0, 0],
    ![4, 1, 1, 3, 4, 4, 0, 0], ![4, 1, 1, 3, 4, 4, 0, 0], ![4, 1, 1, 3, 4, 4, 0, 0],
    ![4, 1, 1, 3, 4, 4, 0, 0], ![4, 0, 1, 3, 4, 4, 0, 0], ![4, 0, 0, 3, 4, 4, 0, 0],
    ![4, 0, 0, 2, 4, 4, 0, 0], ![4, 0, 0, 2, 4, 4, 0, 0], ![4, 0, 0, 2, 4, 4, 0, 0],
    ![4, 0, 0, 2, 4, 4, 0, 0], ![4, 0, 0, 2, 4, 4, 0, 0], ![4, 0, 0, 2, 4, 4, 0, 0],
    ![4, 0, 0, 2, 4, 4, 0, 0], ![4, 0, 0, 2, 4, 4, 0, 0], ![4, 0, 0, 3, 4, 4, 0, 0],
    ![4, 0, 0, 3, 3, 4, 0, 0], ![4, 0, 0, 3, 3, 0, 0, 0], ![4, 0, 0, 3, 3, 0, 1, 0],
    ![4, 0, 0, 3, 3, 0, 1, 0], ![4, 0, 0, 3, 3, 0, 1, 0], ![4, 0, 0, 3, 3, 0, 1, 0]]
  refine ⟨8, by decide, stretch, fun t => rows (traceIndex 3 72 (by decide) t), ?_, ?_⟩
  · refine checkedTrace (by decide) false stretch (pre := 3) (period := 72)
        (by decide) (by decide) rows ?_
    unfold Certificate
    decide +kernel
  · change Fits (rows 0) stretch size
    refine fitSample hs (extra := {0, 1, 3}) (a := 3) (b := 2) (c := 3) ?_ ?_ ?_ ?_ ?_
    · exact ⟨h0, fun _ => by decide⟩
    · exact ⟨h1, fun _ => by decide⟩
    · exact ⟨h3, fun _ => by decide⟩
    · decide +kernel
    · decide +kernel

/-- Every normalized tower start fits a certified block trace in either inner mode. -/
theorem templates (cross : Bool) (size : ZMod 5 → ℕ) (hs : StartSizes size) : Template cross size := by
  cases cross with
  | true => exact crossTemplate size hs
  | false =>
    have h0min := hs.1
    have h1min := hs.2.1
    have h3min := hs.2.2.1
    by_cases h0 : size 0 = 2 <;> by_cases h1 : size 1 = 1 <;> by_cases h3 : size 3 = 2
    · exact stay212 size hs h0 h1 h3
    · exact stay213 size hs h0 h1 (by omega)
    · exact stay222 size hs h0 (by omega) h3
    · exact stay223 size hs h0 (by omega) (by omega)
    · exact stay312 size hs (by omega) h1 h3
    · exact stay313 size hs (by omega) h1 (by omega)
    · exact stay322 size hs (by omega) (by omega) h3
    · exact stay323 size hs (by omega) (by omega) (by omega)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn
