module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FweExecCommon

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyFwd: sub-case End

Piece of hub task 1432 (`RingRRUC.fiveTowerMoveS_manyFwd`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least
one on `1`, at least two on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run; orientation free per activation).  Start views: `V1 = {0,1,3}`, `V2 = {0,2,4}`
(pair robots, one of them stays: `hS`), `V3 = {0,2,3}` (robot on `3`, moves: `h3`, either side).
Views of a four-node state (hole `h`, no multiplicity), in the frame of the robot: `F1 = {z ≠ -1}`
(hole right behind), `F1' = {z ≠ 1}` (hole right ahead), `F2 = {z ≠ -2}`, `F2' = {z ≠ 2}`.  A robot
next to the hole (an *end*, `h ± 1`) sees `F1` or `F1'`; a robot at distance two (*inner*, `h ± 2`) sees
`F2` or `F2'` (the adversary picks the orientation).  `hF1`: an end robot can always be sent inward.

Sub-case: an inner robot can be sent to its end (`F2 = bwd` or `F2' = fwd`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub task 1522).  Source → Lean → status: [Navarra2025Oblivious] Theorem III.3 (p.5), the
5-ring tower start in this sub-case → `fiveTowerMoveS_manyFwd_end` → PROVED (any team; only `h3`,
`hF1`, `hE` and the start shape are used, `hS` is not needed).

The adversary takes the round-robin order "one robot `a` on `3`, then the robots on `0`, then
those on `1`, then the other robots on `3`" (`Tuple.sort` of the class `fwe_cls`) and makes every
activated robot step to `+1`.  Closed form (`fwe_F`): in round `m`, a robot already activated in
the round is on `start + m + 1`, the others on `start + m`; each round rotates the start by `+1`.
Inside a round: `a` (tower view `V3`) steps `3 → 4`; the robots on `0` are inner robots of the
four-node state with hole `2` and go to their end `1` (`hE`); then `0` is empty and the first robot
on `1` sees the tower view `V3` and steps to `2`; the other robots on `1` are ends of the four-node
state with hole `0` and step inward (`hF1`); the other robots on `3` are inner robots of that state
and go to their end `4` (`hE`).  The robot `a` (on `3` or `4`) and any robot starting on `1` (on
`1` or `2`) are never together, so the run never gathers. -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def fwe_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem fwe_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (fwe_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos :=
  fec_exec axes hm hs ho alg w hk π Inv h0 hstep hng


/-- The no-multiplicity view of robot `r` in configuration `c` is the indicator of `V`. Here `m` is a reference position and `e` is the offset of `r` from it, so `hr` says `c r = m + e`. The hypotheses `h1` and `h2` say that the occupied offsets from `m` are exactly the offsets satisfying `S`: every robot lies at `m + x` for some such `x`, and every such offset is occupied. The hypothesis `hV` re-expresses membership in `S` at the signed offset `e + sign o * z` as membership in `V`, for the orientation `o`. -/
theorem fwe_view_rel {k : ℕ} (c : Fin k → ZMod 5) (m e : ZMod 5) (S : ZMod 5 → Prop)
    (h1 : ∀ l, ∃ x, S x ∧ c l = m + x) (h2 : ∀ u, S u → ∃ l, c l = m + u)
    (r : Fin k) (hr : c r = m + e) (o : Bool) (V : ZMod 5 → Prop) [DecidablePred V]
    (hV : ∀ z, S (e + sign o * z) ↔ V z) :
    view .none c (c r) o = fun z => if V z then 1 else 0 := by
  refine view_eq_ite_of_iff c (c r) o V (fun z => ?_)
  rw [← hV, hr]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨x, hx, hcl⟩ := h1 l
    have h := hcl.symm.trans hl
    rw [add_assoc] at h
    rwa [← add_left_cancel h]
  · intro h
    obtain ⟨l, hl⟩ := h2 _ h
    exact ⟨l, by rw [hl, add_assoc]⟩

/-- The two indicator functions on `ZMod 5` agree: one is `1` exactly away from `x` and `0` at `x`, the other is `0` at `x` and `1` elsewhere. -/
theorem fwe_ite (x : ZMod 5) :
    (fun z : ZMod 5 => if ¬ z = x then 1 else 0) = fun z => if z = x then 0 else 1 := by
  funext z; by_cases hz : z = x <;> simp [hz]

/-- Finite check for the tower view `V3 = {0, 2, 3}`. For either orientation `o`, the offsets `z` with `3 + sign o * z` in `{0, 1, 3}` are exactly `z ∈ {0, 2, 3}`, and the offsets `z` with `1 + sign o * z` in `{1, 3, 4}` are exactly the same set. Thus a robot at position `3` or at position `1` sees the same view `V3` under both orientations. -/
theorem fwe_dT : ∀ (o : Bool) (z : ZMod 5),
    ((3 + sign o * z = 0 ∨ 3 + sign o * z = 1 ∨ 3 + sign o * z = 3) ↔ (z = 0 ∨ z = 2 ∨ z = 3)) ∧
    ((1 + sign o * z = 1 ∨ 1 + sign o * z = 3 ∨ 1 + sign o * z = 4) ↔
      (z = 0 ∨ z = 2 ∨ z = 3)) := by decide

/-- Finite checks relating a hole equation to the corresponding offset in `ZMod 5`. With base `0`, the equation `sign o * z = 2` holds exactly when `z = -2` for `o = false` and when `z = 2` for `o = true`; with base `3`, the equation `sign o * z = -3` (written as `3 + sign o * z ≠ 0`) holds exactly at those same offsets. With base `1` and `o = true`, `1 + z ≠ 0` holds exactly when `z ≠ -1`. These are the hole-missing conditions used for the `F1` and `F2` views. -/
theorem fwe_dH : ∀ z : ZMod 5,
    ((0 + sign false * z ≠ 2) ↔ ¬ z = -2) ∧ ((0 + sign true * z ≠ 2) ↔ ¬ z = 2) ∧
    ((3 + sign false * z ≠ 0) ↔ ¬ z = -2) ∧ ((3 + sign true * z ≠ 0) ↔ ¬ z = 2) ∧
    ((1 + sign true * z ≠ 0) ↔ ¬ z = -1) := by decide

/-- On `ZMod 5`, any `u ≠ 2` is one of `0`, `1`, `3` or `4`. -/
theorem fwe_ne2 : ∀ u : ZMod 5, u ≠ 2 → u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 := by decide

/-- On `ZMod 5`, any `u ≠ 0` is one of `1`, `2`, `3` or `4`. -/
theorem fwe_ne0 : ∀ u : ZMod 5, u ≠ 0 → u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by decide

/-- A robot `r` in configuration `c` seeing the tower view `V3` (the indicator of `{0, 2, 3}`) under both orientations can be sent one step forward. The hypothesis `h3` says the program does not stay on the `V3` view, and `hv` says both orientations give that view, so some orientation `o` has `dest .none alg c o r = c r + 1`. -/
theorem fwe_go_T (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hv : ∀ o, view .none c (c r) o = fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) :
    ∃ o, dest .none alg c o r = c r + 1 := by
  obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ h3 (c r) (c r + 1) (Or.inr rfl)
  exact ⟨o, by unfold dest; rw [hv o]; exact ho⟩

/-- An inner robot `r` in configuration `c` can be sent one step forward. The hypothesis `hE` says the program moves backward on the view with the hole at `-2` or forward on the view with the hole at `2`, and `hvf` and `hvt` say those are respectively the views seen under orientations `false` and `true`. The matching orientation therefore gives `dest .none alg c o r = c r + 1`. -/
theorem fwe_go_H (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hE : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd ∨
      alg.move 5 (fun z => if z = 2 then 0 else 1) = .fwd)
    (hvf : view .none c (c r) false = fun z => if z = -2 then 0 else 1)
    (hvt : view .none c (c r) true = fun z => if z = 2 then 0 else 1) :
    ∃ o, dest .none alg c o r = c r + 1 := by
  rcases hE with h | h
  · refine ⟨false, ?_⟩
    unfold dest; rw [hvf, h]; show c r + -1 * -1 = c r + 1; ring
  · refine ⟨true, ?_⟩
    unfold dest; rw [hvt, h]; show c r + 1 * 1 = c r + 1; ring

/-- An end robot `r` in configuration `c` can be sent one step forward. The hypothesis `hF1` says the program moves forward on the view with the hole at `-1`, and `hv` says that is the view seen under orientation `true`, so that orientation gives `dest .none alg c o r = c r + 1`. -/
theorem fwe_go_F1 (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hv : view .none c (c r) true = fun z => if z = -1 then 0 else 1) :
    ∃ o, dest .none alg c o r = c r + 1 :=
  ⟨true, by unfold dest; rw [hv, hF1]; show c r + 1 * 1 = c r + 1; ring⟩

/-- The class of a robot in the adversary's order: `a` first, then the robots on `0`, on `1`,
and the other robots on `3`. -/
def fwe_cls {k : ℕ} (s : Fin k → ZMod 5) (a : Fin k) (j : Fin k) : ℕ :=
  if j = a then 0 else if s j = 0 then 1 else if s j = 1 then 2 else 3

/-- Under the start-shape hypothesis `hall` (every robot starts on `0`, `1` or `3`), the class `fwe_cls s a l` of robot `l` determines its group: class `0` means `l = a`, class `1` means `s l = 0`, class `2` means `s l = 1`, and class `3` means `s l = 3`. -/
theorem fwe_cls_val {k : ℕ} (s : Fin k → ZMod 5) (a : Fin k)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (l : Fin k) :
    (fwe_cls s a l = 0 ∧ l = a) ∨ (fwe_cls s a l = 1 ∧ s l = 0) ∨
      (fwe_cls s a l = 2 ∧ s l = 1) ∨ (fwe_cls s a l = 3 ∧ s l = 3) := by
  unfold fwe_cls
  by_cases hla : l = a
  · exact Or.inl ⟨ite_eq_left hla, hla⟩
  · rw [ite_eq_right hla]
    rcases hall l with h | h | h
    · exact Or.inr (Or.inl ⟨by rw [ite_eq_left h], h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [ite_eq_right (by rw [h]; decide), ite_eq_left h], h⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨by rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide)], h⟩))

/-- For a robot `l ≠ a`, the class `fwe_cls s a l` is read off its start `s l`: starting on `0` gives class `1`, starting on `1` gives class `2`, and starting on `3` gives class `3`. -/
theorem fwe_cls_eq {k : ℕ} (s : Fin k → ZMod 5) (a l : Fin k) (hla : l ≠ a) :
    (s l = 0 → fwe_cls s a l = 1) ∧ (s l = 1 → fwe_cls s a l = 2) ∧
      (s l = 3 → fwe_cls s a l = 3) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold fwe_cls <;> rw [ite_eq_right hla, h] <;>
    decide

/-- The closed form of the run: in round `t / k`, the robots already activated in the round
are one step further. -/
def fwe_F {k : ℕ} (s : Fin k → ZMod 5) (σ : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ZMod 5 :=
  s j + ((t / k : ℕ) : ZMod 5) + if (σ.symm j).val < t % k then 1 else 0

theorem fwe_F_succ {k : ℕ} (hk : 0 < k) (s : Fin k → ZMod 5) (σ : Equiv.Perm (Fin k)) (t : ℕ) :
    fwe_F s σ (t + 1) = Function.update (fwe_F s σ t) (σ ⟨t % k, Nat.mod_lt _ hk⟩)
      (fwe_F s σ t (σ ⟨t % k, Nat.mod_lt _ hk⟩) + 1) := by
  have e : t + 1 = (t % k + 1) + k * (t / k) := by
    have := Nat.mod_add_div t k; omega
  have hdiv : (t + 1) / k = (t % k + 1) / k + t / k := by
    rw [e, Nat.add_mul_div_left _ _ hk]
  have hmod : (t + 1) % k = (t % k + 1) % k := by
    rw [e, Nat.add_mul_mod_self_left]
  have hlt := Nat.mod_lt t hk
  funext j
  have hj' := (σ.symm j).isLt
  by_cases hj : j = σ ⟨t % k, hlt⟩
  · subst hj
    rw [Function.update_self]
    unfold fwe_F
    rw [Equiv.symm_apply_apply]
    rcases Nat.lt_or_ge (t % k + 1) k with h | h
    · rw [hdiv, hmod, Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt h]
      simp
    · have h' : t % k + 1 = k := by omega
      rw [hdiv, hmod, h', Nat.div_self hk, Nat.mod_self]
      simp only [Nat.not_lt_zero, ite_false, lt_irrefl]
      push_cast; ring
  · rw [Function.update_of_ne hj]
    have hne : (σ.symm j).val ≠ t % k := fun e' =>
      hj (by rw [← Equiv.apply_symm_apply σ j]; exact congrArg σ (Fin.ext e'))
    unfold fwe_F
    rcases Nat.lt_or_ge (t % k + 1) k with h | h
    · rw [hdiv, hmod, Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt h]
      simp only [show ((σ.symm j).val < t % k + 1) ↔ ((σ.symm j).val < t % k) by omega]
    · have h' : t % k + 1 = k := by omega
      have hlt' : (σ.symm j).val < t % k := by omega
      rw [hdiv, hmod, h', Nat.div_self hk, Nat.mod_self, ite_eq_left hlt']
      simp only [Nat.not_lt_zero, ite_false]
      push_cast; ring

theorem fwe_idx {k : ℕ} (hk : 0 < k) (s : Fin k → ZMod 5) (cls : Fin k → ℕ) (t : ℕ) :
    (∀ l, cls l < cls (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) →
        fwe_F s (Tuple.sort cls) t l = ((t / k : ℕ) : ZMod 5) + (s l + 1)) ∧
    (∀ l, cls (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) < cls l →
        fwe_F s (Tuple.sort cls) t l = ((t / k : ℕ) : ZMod 5) + s l) ∧
    fwe_F s (Tuple.sort cls) t (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) =
        ((t / k : ℕ) : ZMod 5) + s (Tuple.sort cls ⟨t % k, Nat.mod_lt _ hk⟩) ∧
    (∀ l, fwe_F s (Tuple.sort cls) t l = ((t / k : ℕ) : ZMod 5) + s l ∨
        fwe_F s (Tuple.sort cls) t l = ((t / k : ℕ) : ZMod 5) + (s l + 1)) := by
  have hmono := Tuple.monotone_sort cls
  have key : ∀ l, fwe_F s (Tuple.sort cls) t l = ((t / k : ℕ) : ZMod 5) +
      (s l + if ((Tuple.sort cls).symm l).val < t % k then 1 else 0) := by
    intro l; unfold fwe_F; ring
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_, fun l => ?_⟩
  · rw [key, ite_eq_left]
    by_contra hn
    have := hmono (show (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) ≤ (Tuple.sort cls).symm l from
      Nat.le_of_not_lt hn)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  · rw [key, ite_eq_right, add_zero]
    intro hlt
    have := hmono (show (Tuple.sort cls).symm l ≤ (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) from hlt.le)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  · rw [key, Equiv.symm_apply_apply]
    simp
  · rw [key]
    by_cases h : ((Tuple.sort cls).symm l).val < t % k
    · rw [ite_eq_left h]; exact Or.inr rfl
    · rw [ite_eq_right h, add_zero]; exact Or.inl rfl

theorem fwe_ng {k : ℕ} (c s : Fin k → ZMod 5) (m : ZMod 5) (a q : Fin k) (ha : s a = 3)
    (hq : s q = 1) (Pe : ∀ l, c l = m + s l ∨ c l = m + (s l + 1)) : ¬ Gathered c := by
  intro hg
  have h := hg a q
  rcases Pe a with h1 | h1 <;> rcases Pe q with h2 | h2 <;> rw [h1, h2, ha, hq] at h <;>
    exact absurd (add_left_cancel h) (by decide)

/-- One activation: the activated robot can always be sent one step forward. -/
theorem fwe_core (alg : RingProgram) (s c : Fin alg.robots → ZMod 5) (m : ZMod 5)
    (cls : Fin alg.robots → ℕ) (a b p0 q r : Fin alg.robots)
    (hcv : ∀ l, (cls l = 0 ∧ l = a) ∨ (cls l = 1 ∧ s l = 0) ∨ (cls l = 2 ∧ s l = 1) ∨
      (cls l = 3 ∧ s l = 3))
    (ha : s a = 3) (hb : s b = 3) (hp0 : s p0 = 0) (hq : s q = 1)
    (hca : cls a = 0) (hcb : cls b = 3) (hcp : cls p0 = 1) (hcq : cls q = 2)
    (Pl : ∀ l, cls l < cls r → c l = m + (s l + 1))
    (Pg : ∀ l, cls r < cls l → c l = m + s l)
    (Pr : c r = m + s r)
    (Pe : ∀ l, c l = m + s l ∨ c l = m + (s l + 1))
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hE : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd ∨
      alg.move 5 (fun z => if z = 2 then 0 else 1) = .fwd) :
    ∃ o, dest .none alg c o r = c r + 1 := by
  have e31 : (3 : ZMod 5) + 1 = 4 := by decide
  have e01 : (0 : ZMod 5) + 1 = 1 := by decide
  have e11 : (1 : ZMod 5) + 1 = 2 := by decide
  have hPa : ∀ l, l = a → cls l < cls r → c l = m + 4 := by
    intro l hl h; rw [Pl l h, hl, ha, e31]
  rcases hcv r with ⟨hc, hra⟩ | ⟨hc, hsr⟩ | ⟨hc, hsr⟩ | ⟨hc, hsr⟩
  · -- `a`, first in the round: tower view, it steps forward
    have hsr : s r = 3 := by rw [hra]; exact ha
    have h1 : ∀ l, ∃ x, (fun u : ZMod 5 => u = 0 ∨ u = 1 ∨ u = 3) x ∧ c l = m + x := by
      intro l
      rcases hcv l with ⟨h, hl⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
      · exact ⟨3, by decide, by rw [hl, ← hra, Pr, hsr]⟩
      · exact ⟨0, by decide, by rw [Pg l (by omega), hs]⟩
      · exact ⟨1, by decide, by rw [Pg l (by omega), hs]⟩
      · exact ⟨3, by decide, by rw [Pg l (by omega), hs]⟩
    have h2 : ∀ u, (fun u : ZMod 5 => u = 0 ∨ u = 1 ∨ u = 3) u → ∃ l, c l = m + u := by
      rintro u (rfl | rfl | rfl)
      · exact ⟨p0, by rw [Pg p0 (by omega), hp0]⟩
      · exact ⟨q, by rw [Pg q (by omega), hq]⟩
      · exact ⟨r, by rw [Pr, hsr]⟩
    exact fwe_go_T alg c r h3 fun o =>
      fwe_view_rel c m 3 _ h1 h2 r (by rw [Pr, hsr]) o _ (fun z => (fwe_dT o z).1)
  · -- a robot on `0`: inner robot of the four-node state with hole `2`, it goes to its end `1`
    have h1 : ∀ l, ∃ x, (fun u : ZMod 5 => u ≠ 2) x ∧ c l = m + x := by
      intro l
      rcases hcv l with ⟨h, hl⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
      · exact ⟨4, by decide, hPa l hl (by omega)⟩
      · rcases Pe l with e | e
        · exact ⟨0, by decide, by rw [e, hs]⟩
        · exact ⟨1, by decide, by rw [e, hs, e01]⟩
      · exact ⟨1, by decide, by rw [Pg l (by omega), hs]⟩
      · exact ⟨3, by decide, by rw [Pg l (by omega), hs]⟩
    have h2 : ∀ u, (fun u : ZMod 5 => u ≠ 2) u → ∃ l, c l = m + u := by
      intro u hu
      rcases fwe_ne2 u hu with rfl | rfl | rfl | rfl
      · exact ⟨r, by rw [Pr, hsr]⟩
      · exact ⟨q, by rw [Pg q (by omega), hq]⟩
      · exact ⟨b, by rw [Pg b (by omega), hb]⟩
      · exact ⟨a, hPa a rfl (by omega)⟩
    exact fwe_go_H alg c r hE
      ((fwe_view_rel c m 0 _ h1 h2 r (by rw [Pr, hsr]) false (fun z => ¬ z = -2)
        (fun z => (fwe_dH z).1)).trans (fwe_ite _))
      ((fwe_view_rel c m 0 _ h1 h2 r (by rw [Pr, hsr]) true (fun z => ¬ z = 2)
        (fun z => (fwe_dH z).2.1)).trans (fwe_ite _))
  · -- a robot on `1`
    by_cases hl2 : ∃ l, cls l = 2 ∧ c l = m + 2
    · -- an end of the four-node state with hole `0`: it steps inward
      obtain ⟨l2, -, hl2p⟩ := hl2
      have h1 : ∀ l, ∃ x, (fun u : ZMod 5 => u ≠ 0) x ∧ c l = m + x := by
        intro l
        rcases hcv l with ⟨h, hl⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
        · exact ⟨4, by decide, hPa l hl (by omega)⟩
        · exact ⟨1, by decide, by rw [Pl l (by omega), hs, e01]⟩
        · rcases Pe l with e | e
          · exact ⟨1, by decide, by rw [e, hs]⟩
          · exact ⟨2, by decide, by rw [e, hs, e11]⟩
        · exact ⟨3, by decide, by rw [Pg l (by omega), hs]⟩
      have h2 : ∀ u, (fun u : ZMod 5 => u ≠ 0) u → ∃ l, c l = m + u := by
        intro u hu
        rcases fwe_ne0 u hu with rfl | rfl | rfl | rfl
        · exact ⟨r, by rw [Pr, hsr]⟩
        · exact ⟨l2, hl2p⟩
        · exact ⟨b, by rw [Pg b (by omega), hb]⟩
        · exact ⟨a, hPa a rfl (by omega)⟩
      exact fwe_go_F1 alg c r hF1
        ((fwe_view_rel c m 1 _ h1 h2 r (by rw [Pr, hsr]) true (fun z => ¬ z = -1)
          (fun z => (fwe_dH z).2.2.2.2)).trans (fwe_ite _))
    · -- the first robot on `1`: tower view, it steps forward
      have h1 : ∀ l, ∃ x, (fun u : ZMod 5 => u = 1 ∨ u = 3 ∨ u = 4) x ∧ c l = m + x := by
        intro l
        rcases hcv l with ⟨h, hl⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
        · exact ⟨4, by decide, hPa l hl (by omega)⟩
        · exact ⟨1, by decide, by rw [Pl l (by omega), hs, e01]⟩
        · rcases Pe l with e | e
          · exact ⟨1, by decide, by rw [e, hs]⟩
          · exact absurd ⟨l, h, by rw [e, hs, e11]⟩ hl2
        · exact ⟨3, by decide, by rw [Pg l (by omega), hs]⟩
      have h2 : ∀ u, (fun u : ZMod 5 => u = 1 ∨ u = 3 ∨ u = 4) u → ∃ l, c l = m + u := by
        rintro u (rfl | rfl | rfl)
        · exact ⟨r, by rw [Pr, hsr]⟩
        · exact ⟨b, by rw [Pg b (by omega), hb]⟩
        · exact ⟨a, hPa a rfl (by omega)⟩
      exact fwe_go_T alg c r h3 fun o =>
        fwe_view_rel c m 1 _ h1 h2 r (by rw [Pr, hsr]) o _ (fun z => (fwe_dT o z).2)
  · -- another robot on `3`: inner robot of the four-node state with hole `0`, to its end `4`
    have h1 : ∀ l, ∃ x, (fun u : ZMod 5 => u ≠ 0) x ∧ c l = m + x := by
      intro l
      rcases hcv l with ⟨h, hl⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
      · exact ⟨4, by decide, hPa l hl (by omega)⟩
      · exact ⟨1, by decide, by rw [Pl l (by omega), hs, e01]⟩
      · exact ⟨2, by decide, by rw [Pl l (by omega), hs, e11]⟩
      · rcases Pe l with e | e
        · exact ⟨3, by decide, by rw [e, hs]⟩
        · exact ⟨4, by decide, by rw [e, hs, e31]⟩
    have h2 : ∀ u, (fun u : ZMod 5 => u ≠ 0) u → ∃ l, c l = m + u := by
      intro u hu
      rcases fwe_ne0 u hu with rfl | rfl | rfl | rfl
      · exact ⟨p0, by rw [Pl p0 (by omega), hp0, e01]⟩
      · exact ⟨q, by rw [Pl q (by omega), hq, e11]⟩
      · exact ⟨r, by rw [Pr, hsr]⟩
      · exact ⟨a, hPa a rfl (by omega)⟩
    exact fwe_go_H alg c r hE
      ((fwe_view_rel c m 3 _ h1 h2 r (by rw [Pr, hsr]) false (fun z => ¬ z = -2)
        (fun z => (fwe_dH z).2.2.1)).trans (fwe_ite _))
      ((fwe_view_rel c m 3 _ h1 h2 r (by rw [Pr, hsr]) true (fun z => ¬ z = 2)
        (fun z => (fwe_dH z).2.2.2.1)).trans (fwe_ite _))

/-- **ManyFwd, sub-case End** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyFwd_end (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hE : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd ∨ alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn3, st⟩ := w
  change n = 5 at h5
  subst h5
  obtain ⟨hall, ⟨p0, -, -, hp0, -⟩, ⟨q, hq⟩, -⟩ := hn
  obtain ⟨a, b, hab, ha, hb⟩ := hc2
  have hall' : ∀ j, st alg.robots j = 0 ∨ st alg.robots j = 1 ∨ st alg.robots j = 3 := hall
  have ha' : st alg.robots a = 3 := ha
  have hb' : st alg.robots b = 3 := hb
  have hp0' : st alg.robots p0 = 0 := hp0
  have hq' : st alg.robots q = 1 := hq
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hp0a : p0 ≠ a := fun e => by rw [e, ha'] at hp0'; exact absurd hp0' (by decide)
  have hqa : q ≠ a := fun e => by rw [e, ha'] at hq'; exact absurd hq' (by decide)
  have hca : fwe_cls (st alg.robots) a a = 0 := by unfold fwe_cls; rw [ite_eq_left rfl]
  refine fwe_exec axes hm hs ho alg ⟨5, hn3, st⟩ hk (Tuple.sort (fwe_cls (st alg.robots) a))
    (fun t c => c = fwe_F (st alg.robots) (Tuple.sort (fwe_cls (st alg.robots) a)) t) ?_ ?_ ?_
  · funext j
    simp [fwe_F]
  · intro t c hc
    change c = _ at hc
    subst hc
    obtain ⟨Pl, Pg, Pr, Pe⟩ := fwe_idx hk (st alg.robots) (fwe_cls (st alg.robots) a) t
    obtain ⟨o, ho⟩ := fwe_core alg (st alg.robots) _ _ _ a b p0 q _
      (fwe_cls_val _ a hall') ha' hb' hp0' hq' hca ((fwe_cls_eq _ a b hab.symm).2.2 hb')
      ((fwe_cls_eq _ a p0 hp0a).1 hp0') ((fwe_cls_eq _ a q hqa).2.1 hq') Pl Pg Pr Pe h3 hF1 hE
    refine ⟨o, ?_⟩
    show fwe_step alg _ _ o = _
    rw [fwe_F_succ hk]
    unfold fwe_step
    rw [ho]
  · intro t c hc
    change c = _ at hc
    subst hc
    exact fwe_ng _ _ _ a q ha' hq' (fwe_idx hk (st alg.robots) (fwe_cls (st alg.robots) a) t).2.2.2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
