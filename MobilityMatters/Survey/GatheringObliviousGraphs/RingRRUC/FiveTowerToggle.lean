module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupFivetowerfreezeV0t
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TgStepMod
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring tower start: the pair robots can be sent to their partner, the robot on 3 stays

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
Adversary: the robots of `0`, `1` always move to the other node of the pair (they toggle), the
robots of `3` stay; round-robin order with one tower robot first and another tower robot last keeps
both `0` and `1` occupied at every round (a prefix of the order flipped, from the start or its mirror).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, rule case Toggle | `fiveTower_toggle` | PROVED |

Proof (hub task 1400): the order `π` has the tower robots `T₁` first and `T₂` last
(`tg_perm`).  A robot of the pair has toggled `t / k + [its index < t % k]` times by round `t`
(`tgFlips`), so its node is its start node or the other node of the pair by parity (`tgPosF`).
At round `t` with `e = t / k`: `T₂` is on `0` or `1` by the parity of `e`, and the other node holds
`T₁` (if `t % k > 0`) or a robot that started on `1` (if `t % k = 0`) (`tg_posF_pair`).  So the
occupied nodes are always `0, 1, 3`, every view is `V1`, `V2` or `V3`, and the orientation
`tgOrient` makes the active pair robot toggle (`tog_moves`); `0 ≠ 1` keeps the robots apart.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The orientation the adversary gives a robot on `p`. -/
def tgOrient {n : ℕ} (b : Bool) (p : ZMod n) : Bool :=
  if p = 0 then b else if p = 1 then !b else true

/-- Where a robot on `p` goes: the other node of the pair, or nowhere. -/
def tgTarget {n : ℕ} (p : ZMod n) : ZMod n :=
  if p = 0 then 1 else if p = 1 then 0 else p

/-- The node of a robot that started on `s0` after `m` activations. -/
def tgPosF {n : ℕ} (s0 : ZMod n) (m : ℕ) : ZMod n :=
  if s0 = 3 then s0 else if m % 2 = 1 then 1 - s0 else s0

/-- The activations of robot `j` before round `t`, for the order with index map `idx`. -/
def tgFlips {k : ℕ} (idx : Fin k → Fin k) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + (if (idx j).val < t % k then 1 else 0)

/-- The positions of the run. -/
def tgPos {n k : ℕ} (s : Fin k → ZMod n) (idx : Fin k → Fin k) (t : ℕ) (j : Fin k) : ZMod n :=
  tgPosF (s j) (tgFlips idx t j)

/-! ## Views -/

/-- **View of a robot on `0` with orientation `true`**, on the 5-ring with occupied nodes `0, 1, 3`: the occupancy view seen in frame `z` (node `0 + sign true * z`) is the view `V1`, the indicator of `{0, 1, 3}`. Proved by `decide` over `ZMod 5`. -/
theorem tg_v0t :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨
      (0 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v0t

/-- **View of a robot on `0` with orientation `false`**, on the 5-ring with occupied nodes `0, 1, 3`: the occupancy view seen in frame `z` (node `0 + sign false * z`) is the view `V2`, the indicator of `{0, 2, 4}`. Proved by `decide` over `ZMod 5`. -/
theorem tg_v0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨ (0 : ZMod 5) + sign false * z = 1 ∨
      (0 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v0f

/-- **View of a robot on `1` with orientation `true`**, on the 5-ring with occupied nodes `0, 1, 3`: the occupancy view seen in frame `z` (node `1 + sign true * z`) is the view `V2`, the indicator of `{0, 2, 4}`. Proved by `decide` over `ZMod 5`. -/
theorem tg_v1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v1t

/-- **View of a robot on `1` with orientation `false`**, on the 5-ring with occupied nodes `0, 1, 3`: the occupancy view seen in frame `z` (node `1 + sign false * z`) is the view `V1`, the indicator of `{0, 1, 3}`. Proved by `decide` over `ZMod 5`. -/
theorem tg_v1f :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign false * z = 0 ∨ (1 : ZMod 5) + sign false * z = 1 ∨
      (1 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_v1f

/-- **One activation**: with the occupied nodes `0, 1, 3`, the orientation `tgOrient b` sends a
pair robot to the other node of the pair and keeps the robot on `3` in place. -/
theorem tog_moves {n k : ℕ} (hn : n = 5) (move : (ZMod n → ℕ) → Move) (c : Fin k → ZMod n)
    (hall : ∀ j, c j = 0 ∨ c j = 1 ∨ c j = 3) (h0 : ∃ j, c j = 0) (h1 : ∃ j, c j = 1)
    (h3e : ∃ j, c j = 3)
    (h3 : move (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay) (b : Bool)
    (hb : (b = true ∧ move (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) ∨
      (b = false ∧ move (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)) (j : Fin k) :
    c j + sign (tgOrient b (c j)) * (move (view .none c (c j) (tgOrient b (c j)))).delta =
      tgTarget (c j) := by
  subst hn
  have hv := view_eq_ite_three c 0 1 3 hall h0 h1 h3e
  rcases hall j with h | h | h <;> rw [h]
  · rcases hb with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
    · rw [show tgOrient true (0 : ZMod 5) = true by decide, hv, tg_v0t, hf]
      decide
    · rw [show tgOrient false (0 : ZMod 5) = false by decide, hv, tg_v0f, hf]
      decide
  · rcases hb with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
    · rw [show tgOrient true (1 : ZMod 5) = false by decide, hv, tg_v1f, hf]
      decide
    · rw [show tgOrient false (1 : ZMod 5) = true by decide, hv, tg_v1t, hf]
      decide
  · rw [show tgOrient b (3 : ZMod 5) = true by cases b <;> decide, hv, tower5_v3_true, h3]
    decide

/-! ## Arithmetic of the toggles -/

/-- **One toggle step of `tgPosF`**: on the 5-ring, for a start node `s0` in `{0, 1, 3}` and any activation count `m`, one more activation moves the robot to `tgTarget` of its current node, so the pair nodes `0, 1` are swapped and `3` is fixed. Proved by parity of `m` and `decide`. -/
theorem tg_posF_succ {n : ℕ} (hn : n = 5) (s0 : ZMod n) (hs0 : s0 = 0 ∨ s0 = 1 ∨ s0 = 3)
    (m : ℕ) : tgPosF s0 (m + 1) = tgTarget (tgPosF s0 m) := by
  subst hn
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h' : (m + 1) % 2 = 1 := by omega
    rcases hs0 with rfl | rfl | rfl <;> (unfold tgPosF tgTarget; rw [h, h']; decide)
  · have h' : (m + 1) % 2 = 0 := by omega
    rcases hs0 with rfl | rfl | rfl <;> (unfold tgPosF tgTarget; rw [h, h']; decide)

theorem tg_posF_mem {n : ℕ} (hn : n = 5) (s0 : ZMod n) (hs0 : s0 = 0 ∨ s0 = 1 ∨ s0 = 3)
    (m : ℕ) : tgPosF s0 m = 0 ∨ tgPosF s0 m = 1 ∨ tgPosF s0 m = 3 := by
  subst hn
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
    rcases hs0 with rfl | rfl | rfl <;> (unfold tgPosF; rw [h]; decide)

theorem tg_posF_pair {n : ℕ} (hn : n = 5) (e : ℕ) :
    (tgPosF (0 : ZMod n) e = 0 ∧ tgPosF (1 : ZMod n) e = 1 ∧ tgPosF (0 : ZMod n) (e + 1) = 1) ∨
      (tgPosF (0 : ZMod n) e = 1 ∧ tgPosF (1 : ZMod n) e = 0 ∧
        tgPosF (0 : ZMod n) (e + 1) = 0) := by
  subst hn
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have h' : (e + 1) % 2 = 1 := by omega
    left
    unfold tgPosF
    rw [h, h']
    decide
  · have h' : (e + 1) % 2 = 0 := by omega
    right
    unfold tgPosF
    rw [h, h']
    decide

theorem tg_step_mod (K t : ℕ) (hK : 0 < K) :
    (t % K + 1 < K ∧ (t + 1) % K = t % K + 1 ∧ (t + 1) / K = t / K) ∨
      (t % K + 1 = K ∧ (t + 1) % K = 0 ∧ (t + 1) / K = t / K + 1) := by
  exact Shared.nat_step_mod K t hK

theorem tg_flips_step {k : ℕ} (idx : Fin k → Fin k) (hk : 0 < k) (t : ℕ) (j : Fin k) :
    tgFlips idx (t + 1) j = tgFlips idx t j + (if (idx j).val = t % k then 1 else 0) := by
  have hj := (idx j).isLt
  unfold tgFlips
  rcases tg_step_mod k t hk with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    (rw [h2, h3]; split_ifs <;> omega)

/-- **The order**: `T₁` first, `T₂` last. -/
theorem tg_perm {k : ℕ} (T1 T2 : Fin k) (hne : T1 ≠ T2) :
    ∃ (π : Equiv.Perm (Fin k)) (h0 : 0 < k), π ⟨0, h0⟩ = T1 ∧ π ⟨k - 1, by omega⟩ = T2 := by
  have h0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) T1.isLt
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (Subsingleton.elim _ _)
  let i0 : Fin k := ⟨0, h0⟩
  let il : Fin k := ⟨k - 1, by omega⟩
  let π1 : Equiv.Perm (Fin k) := Equiv.swap i0 T1
  let i2 : Fin k := π1.symm T2
  refine ⟨(Equiv.swap il i2).trans π1, h0, ?_, ?_⟩
  · have hi0l : i0 ≠ il := by
      intro h
      have := congrArg Fin.val h
      change 0 = k - 1 at this
      omega
    have hi02 : i0 ≠ i2 := by
      intro h
      apply hne
      have h' : π1 i0 = π1 i2 := by rw [h]
      rw [show π1 i2 = T2 from π1.apply_symm_apply T2] at h'
      exact (Equiv.swap_apply_left i0 T1).symm.trans h'
    show π1 (Equiv.swap il i2 i0) = T1
    rw [Equiv.swap_apply_of_ne_of_ne hi0l hi02]
    exact Equiv.swap_apply_left _ _
  · show π1 (Equiv.swap il i2 il) = T2
    rw [Equiv.swap_apply_left]
    exact π1.apply_symm_apply T2

/-- **The 5-ring tower start: the pair robots can be sent to their partner, the robot on 3 stays** ([Navarra2025Oblivious] Theorem III.3). The pair robots toggle. -/
theorem fiveTower_toggle (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (hT : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨T1, T2, hne, hT1, hT2⟩, ⟨B, hB⟩, ⟨j3, hj3⟩⟩ := hn
  obtain ⟨π, hk, hπ0, hπl⟩ := tg_perm T1 T2 hne
  obtain ⟨b, hb⟩ : ∃ b : Bool,
      (b = true ∧ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) ∨
      (b = false ∧ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) := by
    rcases hT with h | h
    exacts [⟨true, Or.inl ⟨rfl, h⟩⟩, ⟨false, Or.inr ⟨rfl, h⟩⟩]
  have hidx0 : (π.symm T1).val = 0 := by
    rw [← hπ0, Equiv.symm_apply_apply]
  have hidxl : (π.symm T2).val = alg.robots - 1 := by
    rw [← hπl, Equiv.symm_apply_apply]
  have hfT2 : ∀ t, tgFlips π.symm t T2 = t / alg.robots := by
    intro t
    unfold tgFlips
    have := Nat.mod_lt t hk
    rw [hidxl, if_neg (by omega), Nat.add_zero]
  have hfT1 : ∀ t, t % alg.robots ≠ 0 → tgFlips π.symm t T1 = t / alg.robots + 1 := by
    intro t ht
    unfold tgFlips
    rw [hidx0, if_pos (Nat.pos_of_ne_zero ht)]
  have hfB : ∀ t, t % alg.robots = 0 → tgFlips π.symm t B = t / alg.robots := by
    intro t ht
    unfold tgFlips
    rw [ht, if_neg (Nat.not_lt_zero _), Nat.add_zero]
  -- the occupied nodes are always `0, 1, 3`
  have hocc : ∀ t, (∀ j, tgPos (w.start alg.robots) π.symm t j = 0 ∨
        tgPos (w.start alg.robots) π.symm t j = 1 ∨ tgPos (w.start alg.robots) π.symm t j = 3) ∧
      (∃ j, tgPos (w.start alg.robots) π.symm t j = 0) ∧
      (∃ j, tgPos (w.start alg.robots) π.symm t j = 1) ∧
      (∃ j, tgPos (w.start alg.robots) π.symm t j = 3) := by
    intro t
    have pT2 : tgPos (w.start alg.robots) π.symm t T2 = tgPosF (0 : ZMod w.n) (t / alg.robots) := by
      unfold tgPos
      rw [hT2, hfT2]
    refine ⟨fun j => tg_posF_mem h5 _ (hall j) _, ?_, ?_, ⟨j3, ?_⟩⟩
    · by_cases hr : t % alg.robots = 0
      · have pB : tgPos (w.start alg.robots) π.symm t B = tgPosF (1 : ZMod w.n) (t / alg.robots) := by
          unfold tgPos
          rw [hB, hfB t hr]
        rcases tg_posF_pair h5 (t / alg.robots) with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩
        · exact ⟨T2, pT2.trans a1⟩
        · exact ⟨B, pB.trans a2⟩
      · have pT1 : tgPos (w.start alg.robots) π.symm t T1 =
            tgPosF (0 : ZMod w.n) (t / alg.robots + 1) := by
          unfold tgPos
          rw [hT1, hfT1 t hr]
        rcases tg_posF_pair h5 (t / alg.robots) with ⟨a1, -, -⟩ | ⟨-, -, a3⟩
        · exact ⟨T2, pT2.trans a1⟩
        · exact ⟨T1, pT1.trans a3⟩
    · by_cases hr : t % alg.robots = 0
      · have pB : tgPos (w.start alg.robots) π.symm t B = tgPosF (1 : ZMod w.n) (t / alg.robots) := by
          unfold tgPos
          rw [hB, hfB t hr]
        rcases tg_posF_pair h5 (t / alg.robots) with ⟨-, a2, -⟩ | ⟨a1, -, -⟩
        · exact ⟨B, pB.trans a2⟩
        · exact ⟨T2, pT2.trans a1⟩
      · have pT1 : tgPos (w.start alg.robots) π.symm t T1 =
            tgPosF (0 : ZMod w.n) (t / alg.robots + 1) := by
          unfold tgPos
          rw [hT1, hfT1 t hr]
        rcases tg_posF_pair h5 (t / alg.robots) with ⟨-, -, a3⟩ | ⟨a1, -, -⟩
        · exact ⟨T1, pT1.trans a3⟩
        · exact ⟨T2, pT2.trans a1⟩
    · unfold tgPos tgPosF
      rw [hj3]
      exact if_pos rfl
  refine ⟨{ pos := fun t j => tgPos (w.start alg.robots) π.symm t j
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := fun t j => tgOrient b (tgPos (w.start alg.robots) π.symm t j)
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · funext j
    simp [tgPos, tgFlips, tgPosF]
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    have hidxj : (π.symm j).val = t % alg.robots := by
      rw [hj', Equiv.symm_apply_apply]
    rw [hm]
    show tgPosF (w.start alg.robots j) (tgFlips π.symm (t + 1) j) = _
    rw [tg_flips_step π.symm hk t j, if_pos hidxj, tg_posF_succ h5 _ (hall j)]
    exact (tog_moves h5 (alg.move w.n) (fun j => tgPos (w.start alg.robots) π.symm t j)
      (hocc t).1 (hocc t).2.1 (hocc t).2.2.1 (hocc t).2.2.2 h3 b hb j).symm
  · have hidx : (π.symm j).val ≠ t % alg.robots := by
      intro h
      apply hj
      show j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩
      rw [← π.apply_symm_apply j]
      congr 1
      exact Fin.ext h
    show tgPosF (w.start alg.robots j) (tgFlips π.symm (t + 1) j) =
      tgPosF (w.start alg.robots j) (tgFlips π.symm t j)
    rw [tg_flips_step π.symm hk t j, if_neg hidx, Nat.add_zero]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j from Fin.ext htj]
  · refine not_gathers_of_forall fun t hg => ?_
    obtain ⟨j0, hj0⟩ := (hocc t).2.1
    obtain ⟨j1, hj1⟩ := (hocc t).2.2.1
    have h01 : tgPos (w.start alg.robots) π.symm t j0 = tgPos (w.start alg.robots) π.symm t j1 :=
      hg j0 j1
    rw [hj0, hj1] at h01
    haveI : Fact (1 < w.n) := ⟨by omega⟩
    exact zero_ne_one h01

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
