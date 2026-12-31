module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDefs
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopFlush

@[expose] public section

/-!
# `GatheringObstructed`: the destination computed from a good snapshot

Hub task #1252 piece ([Bhagat2016Faulttolerant] Algorithm GatheringObstructed p.58-59,
Observation 2 p.60): for a robot `c i` of a good snapshot `c` (`TopPeakDefs.Good`), the destination
`bdestB b (c i) S` (`S` the points of `c`) is below the robot only from strictly inside the base at
height `H0` (rule (b)); above it, it is a point of `c` when a point of `c` is above the robot
(rule (a)), and otherwise (rule (c), the peak) it lies with the robot on one side of the triangle,
and is the apex when the robot is above `H0`; at the apex height the destination is the robot's
point.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] Algorithm GatheringObstructed p.58-59, Observation 2 p.60 (task #1309) | `dest_good` | PROVED |

Proof: `pd_line` unfolds `bdestB` with nothing North and a point of the own line (South with line
points on both sides, else the peak at distance `dmin`); at the maximal height `m` of a good
snapshot the points lie in `[xL, xR]` (`m = H0`, both corners occupied) or at the two abscissae
`xL + (m - H0)/2`, `xR - (m - H0)/2` of the sides (`pd_tx`), which fixes `dmin` and the peak.
Imports: `TopFlush` (for `bdest_up_mem`; already in the closure of #1195).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDest

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDefs

/-- Rule (a): with a seen point strictly North, the destination is not lower. -/
theorem pd_dest_up (b : Bool) (p : P) (S : Finset P) (hup : (upPts p S).Nonempty) :
    p 1 ≤ (bdestB b p S) 1 := by
  unfold bdestB
  simp only [hup, ↓reduceDIte]
  split
  · rw [bc_vec1]
    exact le_of_lt ((Finset.lt_inf'_iff _).2 fun x hx => (Finset.mem_filter.1 hx).2)
  · exact le_rfl

/-- Nothing North and nothing on the own line: the destination is the own point. -/
theorem pd_noline (b : Bool) (p : P) (S : Finset P) (hU : ¬ (upPts p S).Nonempty)
    (hl : ¬ (linePts p S).Nonempty) : bdestB b p S = p := by
  rw [bdestB, dite_eq_right hU, dite_eq_right hl]

theorem pd_dpos (p : P) (S : Finset P) (hl : (linePts p S).Nonempty) :
    0 < (linePts p S).inf' hl (fun x => |x 0 - p 0|) :=
  (Finset.lt_inf'_iff hl).2 fun x hx => by
    rw [linePts, Finset.mem_filter] at hx
    exact abs_pos.2 (sub_ne_zero.2 fun h => hx.2.2 (bc_ext h hx.2.1))

/-- **Rules (b), (c)**: nothing North, a point of the own line. -/
theorem pd_line (b : Bool) (p : P) (S : Finset P) (hU : ¬ (upPts p S).Nonempty)
    (hl : (linePts p S).Nonempty) :
    ((((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ∧
        ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty) → (bdestB b p S) 1 < p 1) ∧
    (((linePts p S).filter (fun x => x 0 < p 0)).Nonempty →
        ¬ ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty →
        bdestB b p S = !₂[p 0 - (linePts p S).inf' hl (fun x => |x 0 - p 0|) / 2,
          p 1 + (linePts p S).inf' hl (fun x => |x 0 - p 0|)]) ∧
    (¬ ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty →
        bdestB b p S = !₂[p 0 + (linePts p S).inf' hl (fun x => |x 0 - p 0|) / 2,
          p 1 + (linePts p S).inf' hl (fun x => |x 0 - p 0|)]) := by
  have hdpos := pd_dpos p S hl
  have hs : ∀ hd : (downPts p S).Nonempty, (downPts p S).sup' hd (fun x => x 1) < p 1 :=
    fun hd => (Finset.sup'_lt_iff hd).2 fun x hx => (Finset.mem_filter.1 hx).2
  refine ⟨fun hWE => ?_, fun hW hE => ?_, fun hW => ?_⟩ <;>
  · unfold bdestB
    simp only [hU, hl, ↓reduceDIte]
    split_ifs <;> first
      | rfl
      | (rw [bc_vec1]; linarith [hs ‹_›])
      | (rw [bc_vec1]; linarith)
      | (exfalso; tauto)

/-- Above `H0`, an admissible point at the maximal height `m` is at one of the two abscissae of
the sides. -/
theorem pd_tx {H0 xL xR m : ℝ} {y : P} (hy : y 1 = m) (hm : H0 < m)
    (h : TopOk H0 xL xR m y) : y 0 = xL + (m - H0) / 2 ∨ y 0 = xR - (m - H0) / 2 := by
  rcases h with ⟨h1, -⟩ | ⟨-, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
  · exfalso; linarith
  · left; linarith
  · right; linarith

/-- At `H0`, an admissible point lies on the base. -/
theorem pd_t0 {H0 xL xR m : ℝ} {y : P} (hm : m = H0) (h : TopOk H0 xL xR m y) :
    xL ≤ y 0 ∧ y 0 ≤ xR := by
  rcases h with ⟨-, -, h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨h1, h2⟩
  · exfalso; linarith

theorem pd_onL {H0 xL xR : ℝ} (x y : ℝ) :
    OnLeft H0 xL xR !₂[x, y] ↔ (H0 ≤ y ∧ y ≤ H0 + (xR - xL) ∧ y - H0 = 2 * (x - xL)) := by
  unfold OnLeft
  rw [bc_vec0, bc_vec1]

theorem pd_onR {H0 xL xR : ℝ} (x y : ℝ) :
    OnRight H0 xL xR !₂[x, y] ↔ (H0 ≤ y ∧ y ≤ H0 + (xR - xL) ∧ y - H0 = 2 * (xR - x)) := by
  unfold OnRight
  rw [bc_vec0, bc_vec1]

theorem pd_apexL {H0 xL xR : ℝ} (hLR : xL ≤ xR) :
    OnLeft H0 xL xR !₂[(xL + xR) / 2, H0 + (xR - xL)] :=
  (pd_onL _ _).2 ⟨by linarith, le_rfl, by ring⟩

theorem pd_apexR {H0 xL xR : ℝ} (hLR : xL ≤ xR) :
    OnRight H0 xL xR !₂[(xL + xR) / 2, H0 + (xR - xL)] :=
  (pd_onR _ _).2 ⟨by linarith, le_rfl, by ring⟩

theorem dest_good {k : ℕ} {H0 xL xR : ℝ} (hLR : xL ≤ xR) (c : Fin k → P)
    (hc : Good H0 xL xR c) (i : Fin k) (b : Bool) :
    ((bdestB b (c i) (Finset.univ.image c)) 1 < c i 1 →
        c i 1 = H0 ∧ xL < c i 0 ∧ c i 0 < xR) ∧
      (c i 1 < (bdestB b (c i) (Finset.univ.image c)) 1 → (∃ j, c i 1 < c j 1) →
        ∃ j, bdestB b (c i) (Finset.univ.image c) = c j) ∧
      (c i 1 < (bdestB b (c i) (Finset.univ.image c)) 1 → (∀ j, c j 1 ≤ c i 1) →
        SameSide H0 xL xR (c i) (bdestB b (c i) (Finset.univ.image c)) ∧
          (H0 < c i 1 → bdestB b (c i) (Finset.univ.image c) = !₂[(xL + xR) / 2, H0 + (xR - xL)])) ∧
      ((∀ j, c j 1 ≤ c i 1) → c i 1 = H0 + (xR - xL) →
        bdestB b (c i) (Finset.univ.image c) = c i) := by
  obtain ⟨j₀, hmax, -, htop, hcorner⟩ := hc
  have hmemS : ∀ j, c j ∈ Finset.univ.image c :=
    fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hSmem : ∀ x ∈ Finset.univ.image c, ∃ j, c j = x := fun x hx => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx
    exact ⟨j, hj⟩
  have hline : ∀ x ∈ linePts (c i) (Finset.univ.image c),
      (∃ j, c j = x) ∧ x 1 = c i 1 ∧ x 0 ≠ c i 0 := by
    intro x hx
    rw [linePts, Finset.mem_filter] at hx
    exact ⟨hSmem x hx.1, hx.2.1, fun h => hx.2.2 (bc_ext h hx.2.1)⟩
  have hcl : ∀ j, c j 1 = c i 1 → c j 0 ≠ c i 0 → c j ∈ linePts (c i) (Finset.univ.image c) := by
    intro j h1 h0
    rw [linePts, Finset.mem_filter]
    exact ⟨hmemS j, h1, fun h => h0 (by rw [h])⟩
  have hUe : (∀ j, c j 1 ≤ c i 1) → ¬ (upPts (c i) (Finset.univ.image c)).Nonempty := by
    rintro hm ⟨x, hx⟩
    rw [upPts, Finset.mem_filter] at hx
    obtain ⟨j, rfl⟩ := hSmem x hx.1
    linarith [hm j, hx.2]
  have hmi : (∀ j, c j 1 ≤ c i 1) → c i 1 = c j₀ 1 := fun hm => le_antisymm (hmax i) (hm j₀)
  refine ⟨fun hlow => ?_, fun hup hex => ?_, fun hup hm => ?_, fun hm hapex => ?_⟩
  · -- (1) the destination is below: rule (b) from strictly inside the base
    have hU : ¬ (upPts (c i) (Finset.univ.image c)).Nonempty := fun hu => by
      have := pd_dest_up b (c i) _ hu
      linarith
    have hm : ∀ j, c j 1 ≤ c i 1 := fun j =>
      not_lt.1 fun hlt => hU ⟨c j, Finset.mem_filter.2 ⟨hmemS j, hlt⟩⟩
    have hm' := hmi hm
    by_cases hl : (linePts (c i) (Finset.univ.image c)).Nonempty
    · obtain ⟨-, hW, hE⟩ := pd_line b (c i) _ hU hl
      have hdpos := pd_dpos (c i) _ hl
      by_cases hWn : ((linePts (c i) (Finset.univ.image c)).filter
          (fun x => x 0 < c i 0)).Nonempty
      · by_cases hEn : ((linePts (c i) (Finset.univ.image c)).filter
            (fun x => c i 0 < x 0)).Nonempty
        · obtain ⟨w, hw⟩ := hWn
          obtain ⟨e, he⟩ := hEn
          rw [Finset.mem_filter] at hw he
          obtain ⟨⟨jw, rfl⟩, hw1, -⟩ := hline w hw.1
          obtain ⟨⟨je, rfl⟩, he1, -⟩ := hline e he.1
          have tw := htop jw (hw1.trans hm')
          have te := htop je (he1.trans hm')
          rcases htop i hm' with ⟨hmH, -, -, -⟩ | ⟨hmH, hpS⟩
          · have hw0 := (pd_t0 hmH tw).1
            have he0 := (pd_t0 hmH te).2
            exact ⟨hm'.trans hmH, by linarith [hw.2], by linarith [he.2]⟩
          · exfalso
            rcases pd_tx (hw1.trans hm') hmH tw with h1 | h1 <;>
              rcases pd_tx hm' hmH (Or.inr ⟨hmH, hpS⟩) with h2 | h2 <;>
              rcases pd_tx (he1.trans hm') hmH te with h3 | h3 <;> linarith [hw.2, he.2]
        · rw [hW hWn hEn, bc_vec1] at hlow
          linarith
      · rw [hE hWn, bc_vec1] at hlow
        linarith
    · rw [pd_noline b (c i) _ hU hl] at hlow
      exact absurd hlow (lt_irrefl _)
  · -- (2) a point above: rule (a), a seen point
    obtain ⟨j, hj⟩ := hex
    have hU : (upPts (c i) (Finset.univ.image c)).Nonempty :=
      ⟨c j, Finset.mem_filter.2 ⟨hmemS j, hj⟩⟩
    rcases BhagatCrashOneAxisTopFlush.bdest_up_mem b (c i) _ hU with h | h
    · rw [h] at hup
      exact absurd hup (lt_irrefl _)
    · obtain ⟨j', hj'⟩ := hSmem _ h
      exact ⟨j', hj'.symm⟩
  · -- (3) at the maximal height, up: the peak
    have hm' := hmi hm
    have hU := hUe hm
    by_cases hl : (linePts (c i) (Finset.univ.image c)).Nonempty
    swap
    · rw [pd_noline b (c i) _ hU hl] at hup
      exact absurd hup (lt_irrefl _)
    obtain ⟨hboth, hW, hE⟩ := pd_line b (c i) _ hU hl
    have hdpos := pd_dpos (c i) _ hl
    obtain ⟨xm, hxm, hxme⟩ := Finset.exists_mem_eq_inf' hl (fun x => |x 0 - c i 0|)
    set dm := (linePts (c i) (Finset.univ.image c)).inf' hl (fun x => |x 0 - c i 0|) with hdm
    have hxme' : dm = |xm 0 - c i 0| := hxme
    have hdle : ∀ x ∈ linePts (c i) (Finset.univ.image c), dm ≤ |x 0 - c i 0| :=
      fun x hx => Finset.inf'_le (fun x => |x 0 - c i 0|) hx
    by_cases hWn : ((linePts (c i) (Finset.univ.image c)).filter
        (fun x => x 0 < c i 0)).Nonempty
    · by_cases hEn : ((linePts (c i) (Finset.univ.image c)).filter
          (fun x => c i 0 < x 0)).Nonempty
      · have := hboth ⟨hWn, hEn⟩
        linarith
      · rw [hW hWn hEn]
        have hwest : ∀ x ∈ linePts (c i) (Finset.univ.image c), x 0 < c i 0 := fun x hx => by
          rcases lt_or_gt_of_ne (hline x hx).2.2 with h | h
          · exact h
          · exact absurd ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩ hEn
        have habs : ∀ x ∈ linePts (c i) (Finset.univ.image c),
            |x 0 - c i 0| = c i 0 - x 0 := fun x hx => by
          rw [abs_sub_comm]
          exact abs_of_nonneg (by linarith [hwest x hx])
        obtain ⟨w, hw⟩ := hWn
        rw [Finset.mem_filter] at hw
        have hwd := hdle w hw.1
        rw [habs w hw.1] at hwd
        obtain ⟨⟨jw, hjw⟩, hw1, -⟩ := hline w hw.1
        have tw := htop jw (by rw [hjw]; exact hw1.trans hm')
        rw [hjw] at tw
        rcases htop i hm' with ⟨hmH, hp1, hp0, hp0'⟩ | ⟨hmH, hpS⟩
        · -- at `H0`: the robot is the right corner
          obtain ⟨jr, hjr⟩ := (hcorner hmH).2
          have hpR : c i 0 = xR := by
            refine le_antisymm hp0' (not_lt.1 fun hlt => hEn ⟨c jr, Finset.mem_filter.2
              ⟨hcl jr (by rw [hjr, bc_vec1, hp1]) (by rw [hjr, bc_vec0]; exact ne_of_gt hlt),
                by rw [hjr, bc_vec0]; exact hlt⟩⟩)
          have hw0 := (pd_t0 hmH tw).1
          refine ⟨Or.inr ⟨⟨by linarith, by linarith, by linarith⟩, (pd_onR _ _).2
            ⟨by linarith, by linarith, by linarith⟩⟩, fun h => by linarith⟩
        · -- above `H0`: the apex
          have hmle : c j₀ 1 ≤ H0 + (xR - xL) := by
            rcases hpS with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith
          have hpB : c i 0 = xR - (c j₀ 1 - H0) / 2 := by
            rcases pd_tx hm' hmH (Or.inr ⟨hmH, hpS⟩) with h2 | h2 <;>
              rcases pd_tx (hw1.trans hm') hmH tw with h1 | h1 <;>
              first | exact h2 | (exfalso; linarith [hw.2])
          have hall : ∀ x ∈ linePts (c i) (Finset.univ.image c),
              x 0 = xL + (c j₀ 1 - H0) / 2 := fun x hx => by
            obtain ⟨⟨j, rfl⟩, hx1, -⟩ := hline x hx
            rcases pd_tx (hx1.trans hm') hmH (htop j (hx1.trans hm')) with h | h
            · exact h
            · exfalso
              linarith [hwest (c j) hx]
          have hdmv : dm = c i 0 - xm 0 := by rw [hxme', habs xm hxm]
          have hxa := hall xm hxm
          have hDa : (!₂[c i 0 - dm / 2, c i 1 + dm] : P) =
              !₂[(xL + xR) / 2, H0 + (xR - xL)] :=
            bc_ext (by rw [bc_vec0, bc_vec0]; linarith) (by rw [bc_vec1, bc_vec1]; linarith)
          rw [hDa]
          refine ⟨?_, fun _ => rfl⟩
          rcases hpS with hL | hR
          · exact Or.inl ⟨hL, pd_apexL hLR⟩
          · exact Or.inr ⟨hR, pd_apexR hLR⟩
    · rw [hE hWn]
      have heast : ∀ x ∈ linePts (c i) (Finset.univ.image c), c i 0 < x 0 := fun x hx => by
        rcases lt_or_gt_of_ne (hline x hx).2.2 with h | h
        · exact absurd ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩ hWn
        · exact h
      have habs : ∀ x ∈ linePts (c i) (Finset.univ.image c),
          |x 0 - c i 0| = x 0 - c i 0 := fun x hx =>
        abs_of_nonneg (by linarith [heast x hx])
      obtain ⟨e, he⟩ := bc_side (c i) _ hl hWn
      rw [Finset.mem_filter] at he
      have hed := hdle e he.1
      rw [habs e he.1] at hed
      obtain ⟨⟨je, hje⟩, he1, -⟩ := hline e he.1
      have te := htop je (by rw [hje]; exact he1.trans hm')
      rw [hje] at te
      rcases htop i hm' with ⟨hmH, hp1, hp0, hp0'⟩ | ⟨hmH, hpS⟩
      · -- at `H0`: the robot is the left corner
        obtain ⟨jl, hjl⟩ := (hcorner hmH).1
        have hpL : c i 0 = xL := by
          refine le_antisymm (not_lt.1 fun hlt => hWn ⟨c jl, Finset.mem_filter.2
            ⟨hcl jl (by rw [hjl, bc_vec1, hp1]) (by rw [hjl, bc_vec0]; exact ne_of_lt hlt),
              by rw [hjl, bc_vec0]; exact hlt⟩⟩) hp0
        have he0 := (pd_t0 hmH te).2
        refine ⟨Or.inl ⟨⟨by linarith, by linarith, by linarith⟩, (pd_onL _ _).2
          ⟨by linarith, by linarith, by linarith⟩⟩, fun h => by linarith⟩
      · -- above `H0`: the apex
        have hmle : c j₀ 1 ≤ H0 + (xR - xL) := by
          rcases hpS with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith
        have hpA : c i 0 = xL + (c j₀ 1 - H0) / 2 := by
          rcases pd_tx hm' hmH (Or.inr ⟨hmH, hpS⟩) with h2 | h2 <;>
            rcases pd_tx (he1.trans hm') hmH te with h1 | h1 <;>
            first | exact h2 | (exfalso; linarith [he.2])
        have hall : ∀ x ∈ linePts (c i) (Finset.univ.image c),
            x 0 = xR - (c j₀ 1 - H0) / 2 := fun x hx => by
          obtain ⟨⟨j, rfl⟩, hx1, -⟩ := hline x hx
          rcases pd_tx (hx1.trans hm') hmH (htop j (hx1.trans hm')) with h | h
          · exfalso
            linarith [heast (c j) hx]
          · exact h
        have hdmv : dm = xm 0 - c i 0 := by rw [hxme', habs xm hxm]
        have hxa := hall xm hxm
        have hDa : (!₂[c i 0 + dm / 2, c i 1 + dm] : P) =
            !₂[(xL + xR) / 2, H0 + (xR - xL)] :=
          bc_ext (by rw [bc_vec0, bc_vec0]; linarith) (by rw [bc_vec1, bc_vec1]; linarith)
        rw [hDa]
        refine ⟨?_, fun _ => rfl⟩
        rcases hpS with hL | hR
        · exact Or.inl ⟨hL, pd_apexL hLR⟩
        · exact Or.inr ⟨hR, pd_apexR hLR⟩
  · -- (4) at the apex height: the own point
    have hm' := hmi hm
    have hU := hUe hm
    have hl : ¬ (linePts (c i) (Finset.univ.image c)).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨⟨j, rfl⟩, hx1, hx0⟩ := hline x hx
      have tx := htop j (hx1.trans hm')
      apply hx0
      rcases htop i hm' with ⟨hmH, -, hp0, hp0'⟩ | ⟨hmH, hpS⟩
      · have := pd_t0 hmH tx
        linarith [this.1, this.2]
      · rcases pd_tx (hx1.trans hm') hmH tx with h1 | h1 <;>
          rcases pd_tx hm' hmH (Or.inr ⟨hmH, hpS⟩) with h2 | h2 <;> linarith
    exact pd_noline b (c i) _ hU hl

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDest
