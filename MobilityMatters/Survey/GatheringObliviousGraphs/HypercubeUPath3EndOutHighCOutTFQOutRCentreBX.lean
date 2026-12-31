module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnPairGuardCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GoodNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcHdestMap
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcSchedidOk
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnSchedidOk
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, case `R` centre, `S` out; cases of the next answer `X` (stay, back, out)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2235
(`HypercubeUPath3EndOutHighCOutTFQOutRCentreB.lean`, theorem
`path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut`), split by the answer `X` (`hX`) of the rule
at the view of the robot `R2` at `flipR (flipR y b) h` (frame `1`) in round 5, after the robot
`R1` moved from `flipR (flipR y a) g` along `f` (frame `swap s f`): the occupied nodes are `y`,
`flipR (flipR (flipR y a) g) f`, `flipR (flipR y b) h`.  The case `X` toward
`flipR (flipR (flipR y a) g) f` (along `a`, `g` or `f`) is proved in the parent file
(`path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xFar`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, case `R` centre, `S` out, `X`: the robot at `flipR (flipR y b) h` stays | `path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xStay` | PROVED |
| Corollary 1 p.8, case `R` centre, `S` out, `X`: the robot at `flipR (flipR y b) h` moves along `b` or `h`, toward the robot at `y` | `path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xBack` | PROVED |
| Corollary 1 p.8, case `R` centre, `S` out, `X`: the robot at `flipR (flipR y b) h` moves along a coordinate other than `a, b, f, g, h` (needs `d ≥ 6`) | `path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xOut` | PROVED |
**Proof (lane 1, 4 Dec 2026).**  The three theorems do not depend on the answer `X` (nor on
`hA, hT, hQ, hR, hS`): the three-robot argument of #1455 (`path3_bad_endOut_high_cOut_tSide`,
`HypercubeUPath3EndOutHighCOutTN.lean`) uses only the endpoint answer `hE` and the centre answer
`hC`.  Three single robots on `x, z, y`, round robin.  If the hook view (`flipR (flipR y a) e`,
`y`, `flipR y b`, robot at `flipR y b`) answers `b` and the distance-two pair view answers `a` or
`e`, the run is a three-round cycle up to a cube automorphism (`tn_hook_cycle`);
otherwise the safety criterion `tn_three_safe` applies (frames from `tn_triple_guard`,
`tn_pair_guard`): the robots never stand on one node.  The four helper files of #1485-#1488
are copied below (the duplicate `flipR`, `TW` dropped; `hd` of the triple file renamed `HypercubeUPath3TNShared.hd`),
except the helpers they share, which come from `Shared/Helpers09.lean`.  The file imports only
`Models.HypercubeRr` and `Shared/Helpers09.lean` (which imports only the former).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreBX

open MobilityMatters.Formalization

open MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared

/-! Helpers copied from `HypercubeUPath3EndOutHighCOutTNSafety.lean` (task family #1485-#1488). -/

/-!
# Hypercubes, round robin: three-robot round-robin safety criterion

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_three_safe` | PROVED |

Proof.  Three robots, round robin `0, 1, 2` (`tnAct t = t % 3`), positions `tnPos` from a
recursion with the adversary's frames `tnF`: at an injective state the frame of `hTriple`; at a
two-site state the frame of `hPair` when `forbidTwo = false` and the active robot is at distance
`2` from the other site, else the frame `1`.  With the frame `1` both sites have the same view
(`tn_view_common`), so a stay there is a stay of every robot.  The invariant `tnInv`: the state is
injective, or two sites at distance `≥ 2`, and if `forbidTwo` and the distance is `2`, the active
robot is a tower member or the common answer is to stay.  A tower member's move along one edge
restores three sites; a singleton's move from distance `≥ 3` leaves distance `≥ 2` and the next
robot is a tower member (`tn_inv_step`).  The run is never gathered.  Helpers `tn_actId`,
`tn_schedId_ok`, `tn_mkExec` are copies of `HypercubeUPath3StarIn.lean` §1; `hview_none_eq_ite`
and `not_solves_of` come from `Shared/Helpers09.lean`.
-/

/-! ## 1. Views and executions (copied from `HypercubeUPath3StarIn.lean` §1) -/

/-! ## 2. Distances, flips, three robots -/

/-! ## 3. The run and its invariant -/

/-! ## 4. The criterion -/

/-! Helpers copied from `HypercubeUPath3EndOutHighCOutTNTriple.lean` (task family #1485-#1488). -/

/-!
# Hypercubes, round robin: geometry of the move that reduces three sites

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_triple_guard` | PROVED |

Proof: the frame is chosen from the shape of the three occupied words. If the two other
sites are far apart (Hamming distance at least `3`, or `2` when `forbidTwo` is false), any
frame works, since they both stay. Otherwise they are one flip apart (or two, when
`forbidTwo`). If the active site `s` has both other sites as neighbours (`s` the centre of a
`P₃`), the frame that maps the reference directions `a, b` to theirs gives the view of `hC`;
if it has exactly one neighbour `p` and `q` is a neighbour of `p`, the frame gives the view of
`hE`; if `q` is two flips from `p`, the hook view of `hHook`. If `s` has no occupied
neighbour, nothing can be landed on. The frames are built from `Equiv.swap`; views are
compared through their occupied relative words (`frame_match`).
-/

/-! Helpers copied from `HypercubeUPath3EndOutHighCOutTNPair.lean` (task family #1485-#1488). -/

/-!
# Hypercubes, round robin: geometry of the distance-two pair move

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_pair_guard` | PROVED |

A robot at `x` sees one other occupied node `z` at distance two. A coordinate permutation `π`
sending the reference coordinates `a, e` to the two coordinates where `x` and `z` differ makes
its 0/1 view equal to the reference view of a robot at `y` with the other robot at
`y ⊕ e_a ⊕ e_e` (frame `1`). By `hD` the answer there is to stay or to flip a coordinate other
than `a, e`; through `π` the robot stays or flips a coordinate outside the difference of the
pair, so it stays at distance at least two from `z`.
-/

/-- A frame word lands on `q` exactly when it is `q ⊕ p` read back through `π`. -/
theorem tnp_hframe_eq_iff {d : ℕ} (p q v : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hframe p π v = q ↔ ∀ m, v m = xor (p (π m)) (q (π m)) :=
  Shared.TnPairGuardCommon.tnp_hframe_eq_iff p q v π

/-- Two permuted coordinates: some permutation sends `a, e` to `i, j`. -/
theorem tnp_perm {d : ℕ} {a e i j : Fin d} (hea : e ≠ a) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π e = j :=
  Shared.TnPairGuardCommon.tnp_perm hea hij

theorem tn_pair_guard (u : HRule) {d : ℕ} (y : Fin d → Bool) (a e : Fin d) (hea : e ≠ a)
    (hD : ¬ (u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨ u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e)) :
    ∀ (x z : Fin d → Bool), (Finset.univ.filter (fun l => x l ≠ z l)).card = 2 →
    ∃ π : Equiv.Perm (Fin d),
      let w := hdest x π (u.move d (hview .none ![x, z] x π))
      2 ≤ (Finset.univ.filter (fun l => w l ≠ z l)).card :=
  Shared.TnPairGuardCommon.tn_pair_guard_core u y a e hea hD

/-! Helpers copied from `HypercubeUPath3EndOutHighCOutTNCycle.lean` (task family #1485-#1488). -/

/-!
# Hypercubes, round robin: explicit three-robot cycle for the merging answers

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, with the placement
quantifier of §3 p.4 ("If there exists a gathering algorithm for all the placements of robots
corresponding to C, we say that C is gatherable").  Fixed helper for #1455, over the native
no-multiplicity round-robin axes `Models.axes_hypercube_rr`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_hook_cycle` | PROVED |

Proof.  Robots `0, 1, 2` start on `x = flipR y a`, `z = flipR y b`, `y`, round robin `0, 1, 2`;
write `q = flipR x e`.  Round 0: `x → q` (`hE`, frame `1`).  Round 1: `z → y` (`hHook`, frame `1`).
Round 2: the robot `2` on the tower `y` moves to `x` (`hD`; on the answer `e` the adversary uses
the frame `swap a e`, which fixes the view: `tc_swap_view`).  The positions are then `q, y, x`,
the image of the start under the cube automorphism `φ = hframe c σ` (`c = x ⊕ σ y`,
`σ = swap a b * swap a e`, so `σ a = e`, `σ b = a`, `φ y = x`).  The execution repeats the
three-round block under the powers `φ^n` (`tc_pow`), with the frames `σ^n * π`; views and moves
carry over by composing frames (`Helpers09.hview_map` and `tc_hdest_map`, the latter copied from
`HypercubeUPath3EndOutQ3.lean`), and every state has two robots on distinct nodes, which `φ^n`
keeps distinct (`Helpers09.hframe_inj`).  So the run is never gathered (`tc_cycle`).  No simulation or
exhaustive search.  Helpers `tc_actId`, `tc_schedId_ok`, `tc_mkExec` are copies of
`HypercubeUPath3StarIn.lean` §1; `hview_none_eq_ite`, `not_solves_of` and the frame lemmas
`hframe_comp`, `hframe_inj`, `hframe_unitW`, `hview_map` come from `Shared/Helpers09.lean`.
Import closure: the stub's (`Models.HypercubeRr`) plus `Shared/Helpers09.lean`, which imports only it.
-/

/-! ## Cube automorphisms (copied from `HypercubeUPath3EndOutQ3.lean`) -/

/-! ## Words and flips -/

/-! ## The cycle under the powers of an automorphism -/

/-! ## The explicit three rounds -/

/-- Case `R` centre, `S` out (the frame takes it along `f`); the robot at `flipR (flipR y b) h` stays. -/
theorem path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f)
    (s : Fin d) (hsa : s ≠ a) (hsb : s ≠ b) (hsg : s ≠ g) (hsh : s ≠ h) (hS : u.move d (hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1) = some s)
    (hX : u.move d (hview .none ![y, flipR (flipR (flipR y a) g) f, flipR (flipR y b) h] (flipR (flipR y b) h) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The three-robot argument of `path3_bad_endOut_high_cOut_tSide` uses `hE` and `hC` alone.
  clear hd4 hA hga hgb hgf hT hha hhb hhf hhg hQ hR hsa hsb hsg hsh hS hX
  have hxy : flipR y a ≠ y := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hy] at h'
  have hzy : flipR y b ≠ y := by
    intro h
    have h' := congrFun h b
    cases hy : y b <;> simp [flipR, hy] at h'
  have hxz : flipR y a ≠ flipR y b := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hab, hy] at h'
  have hstart : Function.Injective (![flipR y a, flipR y b, y] : Fin 3 → (Fin d → Bool)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hxz hij).elim
      | exact (hxy hij).elim
      | exact (hzy hij).elim
      | exact (hxz hij.symm).elim
      | exact (hxy hij.symm).elim
      | exact (hzy hij.symm).elim
  have hNot : ¬ hSolves Models.axes_hypercube_rr u
      ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
    by_cases hHook : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b
    · by_cases hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨
          u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e
      · exact tn_hook_cycle u hd y a b e hab hea heb hE hHook hD
      · refine tn_three_safe u hd _ hstart false
          (tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC false (by simp)) ?_
        exact fun _ => tn_pair_guard u y a e hea hD
    · refine tn_three_safe u hd _ hstart true
        (tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC true (fun _ => hHook)) ?_
      simp
  refine ⟨3, by decide, ![flipR y a, flipR y b, y], ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, hNot⟩
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- Case `R` centre, `S` out (the frame takes it along `f`); the robot at `flipR (flipR y b) h` moves along `b` or `h`, toward the robot at `y`. -/
theorem path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xBack (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f)
    (s : Fin d) (hsa : s ≠ a) (hsb : s ≠ b) (hsg : s ≠ g) (hsh : s ≠ h) (hS : u.move d (hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1) = some s)
    (x : Fin d) (hx : x = b ∨ x = h)
    (hX : u.move d (hview .none ![y, flipR (flipR (flipR y a) g) f, flipR (flipR y b) h] (flipR (flipR y b) h) 1) = some x) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The three-robot argument of `path3_bad_endOut_high_cOut_tSide` uses `hE` and `hC` alone.
  clear hd4 hA hga hgb hgf hT hha hhb hhf hhg hQ hR hsa hsb hsg hsh hS hX hx
  have hxy : flipR y a ≠ y := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hy] at h'
  have hzy : flipR y b ≠ y := by
    intro h
    have h' := congrFun h b
    cases hy : y b <;> simp [flipR, hy] at h'
  have hxz : flipR y a ≠ flipR y b := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hab, hy] at h'
  have hstart : Function.Injective (![flipR y a, flipR y b, y] : Fin 3 → (Fin d → Bool)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hxz hij).elim
      | exact (hxy hij).elim
      | exact (hzy hij).elim
      | exact (hxz hij.symm).elim
      | exact (hxy hij.symm).elim
      | exact (hzy hij.symm).elim
  have hNot : ¬ hSolves Models.axes_hypercube_rr u
      ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
    by_cases hHook : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b
    · by_cases hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨
          u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e
      · exact tn_hook_cycle u hd y a b e hab hea heb hE hHook hD
      · refine tn_three_safe u hd _ hstart false
          (tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC false (by simp)) ?_
        exact fun _ => tn_pair_guard u y a e hea hD
    · refine tn_three_safe u hd _ hstart true
        (tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC true (fun _ => hHook)) ?_
      simp
  refine ⟨3, by decide, ![flipR y a, flipR y b, y], ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, hNot⟩
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- Case `R` centre, `S` out (the frame takes it along `f`); the robot at `flipR (flipR y b) h` moves along a coordinate other than `a, b, f, g, h` (needs `d ≥ 6`). -/
theorem path3_bad_endOut_high_cOut_tOut_qOut_rCentre_sOut_xOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some h)
    (hR : u.move d (hview .none ![flipR y f, flipR (flipR y a) g, flipR (flipR y b) h] (flipR y f) 1) = some f)
    (s : Fin d) (hsa : s ≠ a) (hsb : s ≠ b) (hsg : s ≠ g) (hsh : s ≠ h) (hS : u.move d (hview .none ![y, flipR (flipR y a) g, flipR (flipR y b) h] (flipR (flipR y a) g) 1) = some s)
    (x : Fin d) (hxa : x ≠ a) (hxb : x ≠ b) (hxf : x ≠ f) (hxg : x ≠ g) (hxh : x ≠ h)
    (hX : u.move d (hview .none ![y, flipR (flipR (flipR y a) g) f, flipR (flipR y b) h] (flipR (flipR y b) h) 1) = some x) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The three-robot argument of `path3_bad_endOut_high_cOut_tSide` uses `hE` and `hC` alone.
  clear hd4 hA hga hgb hgf hT hha hhb hhf hhg hQ hR hsa hsb hsg hsh hS hX hxa hxb hxf hxg hxh
  have hxy : flipR y a ≠ y := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hy] at h'
  have hzy : flipR y b ≠ y := by
    intro h
    have h' := congrFun h b
    cases hy : y b <;> simp [flipR, hy] at h'
  have hxz : flipR y a ≠ flipR y b := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hab, hy] at h'
  have hstart : Function.Injective (![flipR y a, flipR y b, y] : Fin 3 → (Fin d → Bool)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hxz hij).elim
      | exact (hxy hij).elim
      | exact (hzy hij).elim
      | exact (hxz hij.symm).elim
      | exact (hxy hij.symm).elim
      | exact (hzy hij.symm).elim
  have hNot : ¬ hSolves Models.axes_hypercube_rr u
      ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
    by_cases hHook : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b
    · by_cases hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨
          u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e
      · exact tn_hook_cycle u hd y a b e hab hea heb hE hHook hD
      · refine tn_three_safe u hd _ hstart false
          (tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC false (by simp)) ?_
        exact fun _ => tn_pair_guard u y a e hea hD
    · refine tn_three_safe u hd _ hstart true
        (tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC true (fun _ => hHook)) ?_
      simp
  refine ⟨3, by decide, ![flipR y a, flipR y b, y], ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, hNot⟩
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQOutRCentreBX
