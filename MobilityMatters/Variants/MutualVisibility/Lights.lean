module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Segment

@[expose] public section

/-!
# Mutual visibility with lights, SSYNC, rigid (`mutual-visibility/lights`)

Sources: `DiLuna2017Mutual` (lower bound and algorithm *Shrink*), `Sharma2016Complete`
(result; not formalised).

## The model (survey, `problems/mutual-visibility.json`; `DiLuna2017Mutual`, Section 2)

`n` oblivious, anonymous, opaque point robots in the plane start at distinct points
(`Plane.SeesOpaque`: a robot sees another unless a third robot lies on the open segment
between them).  A cycle is Look, Compute, Move; in Compute a robot may *terminate*, after
which it stays still forever.  The scheduler is SSYNC, moves are rigid.  The goal
(`MutualVisible`): distinct positions, no three collinear (every robot sees every other),
and then all robots terminate.  Robots do not know `n`.

Here the robots have **no lights** (the one-colour case; the paper notes that one colour is
the same as no lights).  A lightless algorithm is a function of the view (`LightlessAlgo`);
the view is the set of visible robots' positions relative to the viewer, in a common frame.
Giving the robots more power (a common frame) only strengthens an impossibility.

## Status table

| paper statement | Lean name | status |
|---|---|---|
| Section 2.2: Mutual Visibility (distinct, no three collinear) | `MutualVisible` | DEFINED |
| Section 7 / Introduction, footnote 1: without lights and without `n`, a robot cannot tell that it sees all robots, because termination cannot be undone | `view_unchanged_by_hidden_robot`, `hidden_robot_not_seen`, `terminates_in_non_mutual_visibility` | PROVED (CONDITIONAL: the instantaneous half only: a terminating view recurs in a configuration of distinct points that is not mutually visible; see Caveat) |
| same, full statement: no lightless algorithm for unknown `n` solves Mutual Visibility with termination (SSYNC, rigid) | none | STATED ONLY |
| Theorem 1.1(b): 2 colours suffice, rigid SSYNC (*Shrink*) | none | STATED ONLY |
| Theorem 1.1(a): no colour needed if `n` is known | none | STATED ONLY |
| `Sharma2016Complete` | none | STATED ONLY |

## Caveat (why the full impossibility is not proved)

The paper's argument (Introduction and footnote 1; Section 7 only mentions the open
problems) is one sentence: a robot cannot distinguish a configuration in which it sees
everybody from one in which a robot hides behind a visible one, and termination is
irrevocable.  We proved exactly that indistinguishability.  Turning it into an
impossibility needs more: in the run from the configuration with the hidden robot, the
*other* robots keep moving after the viewer has frozen, and could in principle move the
blocker `s` away.  I tried (three attempts: first termination of a synchronous run;
last-terminating robot; frozen-viewer extension) and each leaves this gap, because the
other robots' views also change when the extra robot is added.  The paper does not close
it either, so I leave the full theorem `STATED ONLY` instead of assuming the gap away.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (c), a partial result in its own model. `terminates_in_non_mutual_visibility` is stated for lightless robots with a common frame, in `Plane.SeesOpaque`. It bears on record `mutual-visibility/lights/lower_bound/DiLuna2017Mutual` (bound `2` on colours), whose generated row `obligation_lb_DiLuna2017Mutual_lights_0` is NOT STATED since hub task 292 (25 Nov 2026: weak termination; restated after engine task #1405). The bridge is missing: the full impossibility (see Caveat), and then a translation from `LightlessAlgo` to the generated `model_lights`, with one colour and no common frame. Reachable only from the library root.
-/

namespace MobilityMatters.Variants.MutualVisibility.Lights

open MobilityMatters.Plane

/-- The view of robot `i`: positions (relative to `i`, common frame) of the robots it sees. -/
def view {n : ℕ} (c : Config n) (i : Fin n) : Set P :=
  {q | ∃ j, j ≠ i ∧ SeesOpaque c i j ∧ q = c j - c i}

/-- A lightless oblivious algorithm: from the view to `none` (terminate) or a destination
(relative to the viewer). -/
abbrev LightlessAlgo := Set P → Option P

/-- Mutual Visibility, `DiLuna2017Mutual` Section 2.2: distinct positions, every robot sees
every other (equivalently no three collinear). -/
def MutualVisible {n : ℕ} (c : Config n) : Prop :=
  Function.Injective c ∧ ∀ i j, i ≠ j → SeesOpaque c i j

/-- Extending a configuration by one robot at `x`. -/
def extend {n : ℕ} (c : Config n) (x : P) : Config (n + 1) := Fin.snoc c x

/-- Reading the extended configuration at an old robot `Fin.castSucc j` returns that robot's original position `c j`. -/
@[simp] theorem extend_castSucc {n : ℕ} (c : Config n) (x : P) (j : Fin n) :
    extend c x (Fin.castSucc j) = c j := by simp [extend]

/-- Reading the extended configuration at the new last robot `Fin.last n` returns the added position `x`. -/
@[simp] theorem extend_last {n : ℕ} (c : Config n) (x : P) :
    extend c x (Fin.last n) = x := by simp [extend]

/-- If `x ≠ z` and `y` lies on the open segment from `x` to `z`, then `y` is strictly between `x` and `z` (`Sbtw`). The hypothesis `x ≠ z` rules out the degenerate segment, where `y` could equal an endpoint. -/
theorem sbtw_of_mem_openSegment {x y z : P} (hxz : x ≠ z) (h : y ∈ openSegment ℝ x z) :
    Sbtw ℝ x y z := by
  refine ⟨mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ x z h), ?_, ?_⟩
  · rintro rfl
    exact hxz ((left_mem_openSegment_iff).1 h)
  · rintro rfl
    exact hxz ((right_mem_openSegment_iff).1 h)

/-- If `y` is strictly between `x` and `z` (`Sbtw`), then `y` lies on the open segment from `x` to `z`. This is the converse of `sbtw_of_mem_openSegment`. -/
theorem mem_openSegment_of_sbtw {x y z : P} (h : Sbtw ℝ x y z) : y ∈ openSegment ℝ x z :=
  mem_openSegment_of_ne_left_right h.2.1.symm h.2.2.symm (mem_segment_iff_wbtw.2 h.1)

/-- The extra robot at `x` is hidden from `i` behind `s`: `s` lies strictly between. -/
def HiddenBehind {n : ℕ} (c : Config n) (i s : Fin n) (x : P) : Prop :=
  c s ∈ openSegment ℝ (c i) x

/-- The hidden robot is not seen by `i`. -/
theorem hidden_robot_not_seen {n : ℕ} (c : Config n) (x : P) {i s : Fin n} (hsi : s ≠ i)
    (h : HiddenBehind c i s x) : ¬ SeesOpaque (extend c x) (Fin.castSucc i) (Fin.last n) := by
  intro hv
  have := hv (Fin.castSucc s) (fun e => hsi (Fin.castSucc_injective _ e))
    (Fin.castSucc_lt_last s).ne
  simp only [extend_castSucc, extend_last] at this
  exact this h

/-- **Indistinguishability** (`DiLuna2017Mutual`, Introduction): adding a robot hidden from
`i` behind a robot `s` does not change the view of `i`.  The configuration is injective and
`x` differs from the position of `i`. -/
theorem view_unchanged_by_hidden_robot {n : ℕ} (c : Config n) (hc : Function.Injective c)
    {i s : Fin n} (x : P) (hxi : x ≠ c i) (hsi : s ≠ i) (h : HiddenBehind c i s x) :
    view (extend c x) (Fin.castSucc i) = view c i := by
  ext q
  constructor
  · rintro ⟨j', hj', hv, rfl⟩
    induction j' using Fin.lastCases with
    | last => exact absurd hv (hidden_robot_not_seen c x hsi h)
    | cast j =>
      refine ⟨j, fun e => hj' (by rw [e]), ?_, by simp⟩
      intro l hli hlj
      have := hv (Fin.castSucc l) (fun e => hli (Fin.castSucc_injective _ e))
        (fun e => hlj (Fin.castSucc_injective _ e))
      simpa using this
  · rintro ⟨j, hj, hv, rfl⟩
    refine ⟨Fin.castSucc j, fun e => hj (Fin.castSucc_injective _ e), ?_, by simp⟩
    intro l hli hlj
    induction l using Fin.lastCases with
    | cast l =>
      simpa using hv l (fun e => hli (by rw [e])) (fun e => hlj (by rw [e]))
    | last =>
      simp only [extend_last, extend_castSucc]
      intro hx
      have hij : c i ≠ c j := fun e => hj (hc e).symm
      have h1 : Sbtw ℝ (c i) x (c j) := sbtw_of_mem_openSegment hij hx
      have h2 : Sbtw ℝ (c i) (c s) x := sbtw_of_mem_openSegment hxi.symm h
      have h3 : Sbtw ℝ (c i) (c s) (c j) := h1.trans_left h2
      have h4 := mem_openSegment_of_sbtw h3
      exact hv s hsi (fun e => h3.ne_right (by rw [e])) h4

/-- **Termination cannot be undone, and a terminating view recurs in a bad configuration.**
If an algorithm terminates at robot `i` in a configuration `c` of distinct points where `i`
sees some robot `s`, then there is a configuration `c'` of distinct points, with one more
robot, in which `i` sees the same view (so it terminates) and `c'` is not mutually visible. -/
theorem terminates_in_non_mutual_visibility {n : ℕ} (A : LightlessAlgo) (c : Config n)
    (hc : Function.Injective c) {i s : Fin n} (hsi : s ≠ i) (hv : SeesOpaque c i s)
    (hA : A (view c i) = none) :
    ∃ c' : Config (n + 1), Function.Injective c' ∧ A (view c' (Fin.castSucc i)) = none ∧
      ¬ MutualVisible c' := by
  have hne : c s - c i ≠ 0 := sub_ne_zero.2 (fun e => hsi (hc e))
  have hpos : 0 < ‖c s - c i‖ := norm_pos_iff.2 hne
  set R : ℝ := ∑ j, ‖c j - c i‖ with hR
  set t : ℝ := 2 + R / ‖c s - c i‖ with ht
  set x : P := c i + t • (c s - c i) with hx
  have hRnn : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have ht2 : 2 ≤ t := by
    have : 0 ≤ R / ‖c s - c i‖ := div_nonneg hRnn hpos.le
    linarith
  have hnorm : ‖x - c i‖ > R := by
    have : x - c i = t • (c s - c i) := by simp [hx]
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    have : t * ‖c s - c i‖ = 2 * ‖c s - c i‖ + R := by
      rw [ht]; field_simp
    rw [this]; linarith
  have hxi : x ≠ c i := by
    intro e; rw [e, sub_self, norm_zero] at hnorm; linarith
  have hxj : ∀ j, x ≠ c j := by
    intro j e
    have : ‖c j - c i‖ ≤ R := Finset.single_le_sum (f := fun j => ‖c j - c i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    rw [← e] at this; linarith
  have hhid : HiddenBehind c i s x := by
    have hs : c s = AffineMap.lineMap (c i) x (1 / t) := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hx]
      have e : c i + t • (c s - c i) - c i = t • (c s - c i) := by abel
      rw [e, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul]; abel
    have hw : Wbtw ℝ (c i) (c s) x :=
      ⟨1 / t, ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
        hs.symm⟩
    have hsx : c s ≠ x := by
      intro e
      have h1 : t • (c s - c i) = c s - c i := by
        have : x - c i = t • (c s - c i) := by simp [hx]
        rw [← this, ← e]
      have h2 : (t - 1) • (c s - c i) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact hne h3
    exact mem_openSegment_of_sbtw ⟨hw, fun e => hsi (hc (by rw [e])) , hsx⟩
  refine ⟨extend c x, ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => simp at hab; exact absurd hab (hxj b)
    | cast a =>
      induction b using Fin.lastCases with
      | last => simp at hab; exact absurd hab.symm (hxj a)
      | cast b => simp at hab; rw [hc hab]
  · rw [view_unchanged_by_hidden_robot c hc x hxi hsi hhid]; exact hA
  · intro hm
    exact hidden_robot_not_seen c x hsi hhid
      (hm.2 (Fin.castSucc i) (Fin.last n) (Fin.castSucc_lt_last i).ne)

end MobilityMatters.Variants.MutualVisibility.Lights
