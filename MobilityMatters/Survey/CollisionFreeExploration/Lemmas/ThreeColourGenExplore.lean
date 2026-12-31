module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenApproach

@[expose] public section

/-!
# Three-colour protocol, general case: X's exploration

Hub task 654 (split of the general-case run of the three-colour protocol, hub task 494),
lemma file of the family `collision-free-exploration` ([Das2025Collisionfree] §2.2,
Theorem 2.2, p. 28; time: remark of §2.3, p. 29). X ends its rest and runs `E(x)` until the pebble `3`.

| source | Lean name | status |
|---|---|---|
| X's exploration | `gen_explore` | PROVED (hub task 666; from `GenOk.e_stop`, `eWalk_port`, `tcSucc`) |
| one round of X, its rest, its walk | `ge_step`, `ge_rest`, `ge_walk` | PROVED (helpers) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenExplore

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenApproach

/-- One round of X: its new memory and its new state from the transition. -/
theorem ge_step (C : GenContext) (t : ℕ) (hwake : C.w.wake C.a ≤ t)
    (hs : (C.state t C.a).stopped = false) {m : Mem} {act : CFAction}
    (htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) = (m, act)) :
    C.memory (t + 1) C.a = m ∧
      C.state (t + 1) C.a = applyAct C.w.g (C.state t C.a).pos (C.state t C.a).entry
        ((C.state t C.a).hist ++ [C.view t C.a]) act :=
  ⟨by rw [C.memoryStep t C.a hwake hs, htr], by rw [C.awakeStep t C.a hwake hs, htr]⟩

/-- X rests on `x` until its counter reaches `16 n`. -/
theorem ge_rest (C : GenContext) {t3 c : ℕ} (hwa : C.w.wake C.a ≤ t3)
    (hx : C.node t3 C.a = C.x ∧ (C.state t3 C.a).stopped = false ∧
      C.memory t3 C.a = .xRest c) :
    ∀ m, m ≤ 16 * C.w.g.n - c → (C.state (t3 + m) C.a).pos = C.x ∧
      (C.state (t3 + m) C.a).stopped = false ∧ C.memory (t3 + m) C.a = .xRest (c + m)
  | 0, _ => ⟨hx.1, hx.2.1, hx.2.2⟩
  | m + 1, hm => by
    obtain ⟨h1, h2, h3⟩ := ge_rest C hwa hx m (by omega)
    have hlt : c + m < 16 * C.w.g.n := by omega
    have htr : tr C.w.g.n (C.memory (t3 + m) C.a) (C.view (t3 + m) C.a) =
        (.xRest (c + m + 1), .stay) := by
      rw [h3]; simp only [tr, ite_eq_left hlt]
    obtain ⟨hm', hs'⟩ := ge_step C (t3 + m) (by omega) h2 htr
    rw [← Nat.add_assoc, ← Nat.add_assoc, hm', hs']
    exact ⟨h1, rfl, rfl⟩

/-- Y's parking node `C.z` is the last node of the placement list `C.P` (which is nonempty), so `C.P.getLast? = some C.z` and `C.z ∈ C.P`. -/
theorem ge_z (C : GenContext) : C.P.getLast? = some C.z ∧ C.z ∈ C.P := by
  have hne : C.P ≠ [] := by
    intro h
    have := C.placement.head
    rw [h] at this
    simp at this
  have hl : C.P.getLast? = some C.z := by
    unfold GenContext.z
    cases h : C.P.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some z => rfl
  exact ⟨hl, List.mem_of_getLast? hl⟩

/-- X follows `E(x)`: after the move out of `x` at round `T0`, at the start of round
`T0 + 1 + j` (for `j ≤ k`) X is on `eNode j` with the entry port of the walk and memory
`xE (eDfs j)`. -/
theorem ge_walk (C : GenContext) {T0 k : ℕ} (hwa : C.w.wake C.a ≤ T0)
    (hdeg : 0 < C.w.g.deg C.x)
    (hpos : (C.state T0 C.a).pos = C.x) (hs : (C.state T0 C.a).stopped = false)
    (htr0 : tr C.w.g.n (C.memory T0 C.a) (C.view T0 C.a) = (.xE ⟨1, [], 0, true⟩, .move 0))
    (hno3 : ∀ j, j < k → (eWalk C.w.g C.x j).2.2.out = true →
      C.peb (eWalk C.w.g C.x j).1 ≠ 3) :
    ∀ j, j ≤ k → (C.state (T0 + 1 + j) C.a).pos = eNode C.w.g C.x j ∧
      (C.state (T0 + 1 + j) C.a).entry = (eWalk C.w.g C.x j).2.1 ∧
      (C.state (T0 + 1 + j) C.a).stopped = false ∧
      C.memory (T0 + 1 + j) C.a = .xE (eDfs C.w.g C.x j)
  | 0, _ => by
    obtain ⟨hm', hs'⟩ := ge_step C T0 hwa hs htr0
    rw [Nat.add_zero, hm', hs']
    simp only [applyAct, CFGraph.after, hpos, ite_eq_left hdeg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  | j + 1, hj => by
    have hp := C.hw.1
    have hc := C.hw.2.1
    have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
    obtain ⟨h1, h2, h3, h4⟩ := ge_walk C hwa hdeg hpos hs htr0 hno3 j (by omega)
    have hvd : (C.view (T0 + 1 + j) C.a).deg = C.w.g.deg (eNode C.w.g C.x j) := by
      show C.w.g.deg (C.state (T0 + 1 + j) C.a).pos = _
      rw [h1]
    have hve : (C.view (T0 + 1 + j) C.a).entry = (eWalk C.w.g C.x j).2.1 := h2
    have hvp : (C.view (T0 + 1 + j) C.a).pebble = C.peb (eNode C.w.g C.x j) := by
      show C.peb (C.state (T0 + 1 + j) C.a).pos = _
      rw [h1]
    have hcond : ¬ ((eDfs C.w.g C.x j).out = true ∧
        (C.view (T0 + 1 + j) C.a).pebble = 3) := by
      rintro ⟨ho, hpb⟩
      exact hno3 j (by omega) ho (by rw [← hpb, hvp]; rfl)
    have htr : tr C.w.g.n (C.memory (T0 + 1 + j) C.a) (C.view (T0 + 1 + j) C.a) =
        (.xE (tcA C.w.g C.x j).1, .move (tcA C.w.g C.x j).2) := by
      rw [h4]; simp only [tr]; rw [ite_eq_right hcond, hvd, hve]; rfl
    have hport : (tcA C.w.g C.x j).2 < C.w.g.deg (eNode C.w.g C.x j) :=
      (eWalk_port C.w.g hp hc hn C.x j).2
    have hsucc := tcSucc C.w.g C.x j
    obtain ⟨hm', hs'⟩ := ge_step C (T0 + 1 + j) (by omega) h3 htr
    rw [← Nat.add_assoc, hm', hs']
    simp only [applyAct, CFGraph.after, h1, ite_eq_left hport]
    refine ⟨?_, ?_, by first | rfl | trivial, ?_⟩
    · show _ = (eWalk C.w.g C.x (j + 1)).1
      rw [hsucc]
    · rw [hsucc]
    · show _ = Mem.xE (eWalk C.w.g C.x (j + 1)).2.2
      rw [hsucc]

/-- **X's exploration**: X ends its rest and runs `E(x)` (`eWalk`, moves valid by `eWalk_port`)
until the pebble `3` (`GenOk.e_stop`), never on `z` (Y's parking node); it visits every node off `P` and stops
within `16 Δ ^ D + 2` rounds after the rest. -/
theorem gen_explore (C : GenContext) {t3 c : ℕ} (hc : c ≤ 16 * C.w.g.n)
    (hwa : C.w.wake C.a ≤ t3)
    (hx : C.node t3 C.a = C.x ∧ (C.state t3 C.a).stopped = false ∧
      C.memory t3 C.a = .xRest c) :
    ∃ t4, t3 ≤ t4 ∧ t4 ≤ t3 + 16 * C.w.g.n + 16 * dd C.w.g + 2 ∧
      (C.state t4 C.a).stopped = true ∧
      (∀ t, t3 ≤ t → C.node t C.a ≠ C.z) ∧
      (∀ u, u ∉ C.P → ∃ t, C.node t C.a = u) := by
  have hp := C.hw.1
  have hcn := C.hw.2.1
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  obtain ⟨hzl, hzP⟩ := ge_z C
  have hxz : C.x ≠ C.z := fun h =>
    C.placement.x_notin (by rw [show C.w.start C.a = C.z from h]; exact hzP)
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 = t3 + (16 * C.w.g.n - c) := ⟨_, rfl⟩
  have hrest := ge_rest C hwa hx
  obtain ⟨h1, h2, h3⟩ := hrest (16 * C.w.g.n - c) le_rfl
  rw [← hT0] at h1 h2 h3
  rw [show c + (16 * C.w.g.n - c) = 16 * C.w.g.n by omega] at h3
  have hpeb : (C.view T0 C.a).pebble = C.peb C.x := by
    show C.peb (C.state T0 C.a).pos = _
    rw [h1]
  -- before round `T0`, X is on `x`
  have hbefore : ∀ t, t3 ≤ t → t ≤ T0 → C.node t C.a = C.x := by
    intro t ht1 ht2
    obtain ⟨m, rfl⟩ : ∃ m, t = t3 + m := ⟨t - t3, by omega⟩
    exact (hrest m (by omega)).1
  rcases C.placement.e_stop with ⟨hp3, hall⟩ | ⟨hp0, k, hk, hout, hpk, hnz, hno3, hcov⟩
  · have htr : tr C.w.g.n (C.memory T0 C.a) (C.view T0 C.a) = (.halt, .stop) := by
      rw [h3]; simp only [tr, lt_irrefl, ite_false, xStartE, hpeb, hp3, ite_true]
    obtain ⟨-, hs'⟩ := ge_step C T0 (by omega) h2 htr
    have hst : (C.state (T0 + 1) C.a).stopped = true := by rw [hs']; rfl
    have hpos : (C.state (T0 + 1) C.a).pos = C.x := by rw [hs']; exact h1
    refine ⟨T0 + 1, by omega, by omega, hst, ?_, ?_⟩
    · intro t ht
      by_cases htT : t ≤ T0
      · rw [hbefore t ht htT]; exact hxz
      · obtain ⟨s, rfl⟩ : ∃ s, t = T0 + 1 + s := ⟨t - (T0 + 1), by omega⟩
        show (run ax algo3 C.w (T0 + 1 + s) C.a).pos ≠ C.z
        rw [run_add_of_stopped ax algo3 C.w (T0 + 1) C.a hst s]
        rw [show (run ax algo3 C.w (T0 + 1) C.a).pos = C.x from hpos]
        exact hxz
    · intro u hu
      exact ⟨t3, by rw [hall u hu]; exact hx.1⟩
  · have hdeg : 0 < C.w.g.deg C.x := (eWalk_port C.w.g hp hcn hn C.x 0).1
    have htr0 : tr C.w.g.n (C.memory T0 C.a) (C.view T0 C.a) =
        (.xE ⟨1, [], 0, true⟩, .move 0) := by
      rw [h3]
      have h03 : ¬ C.peb C.x = 3 := by
        show ¬ pebbles algo3 C.w (C.w.start C.a) = 3
        rw [hp0]; omega
      simp only [tr, lt_irrefl, ite_false, xStartE, hpeb, ite_eq_right h03]
    have hwalk := ge_walk C (k := k) (by omega) hdeg h1 h2 htr0 hno3
    obtain ⟨k1, k2, k3, k4⟩ := hwalk k le_rfl
    have hvp : (C.view (T0 + 1 + k) C.a).pebble = 3 := by
      show C.peb (C.state (T0 + 1 + k) C.a).pos = _
      rw [k1]; exact hpk
    have htr : tr C.w.g.n (C.memory (T0 + 1 + k) C.a) (C.view (T0 + 1 + k) C.a) =
        (.halt, .stop) := by
      rw [k4]; simp only [tr]; rw [ite_eq_left ⟨hout, hvp⟩]
    obtain ⟨-, hs'⟩ := ge_step C (T0 + 1 + k) (by omega) k3 htr
    have hst : (C.state (T0 + 1 + k + 1) C.a).stopped = true := by rw [hs']; rfl
    have hpos : (C.state (T0 + 1 + k + 1) C.a).pos = eNode C.w.g C.x k := by
      rw [hs']; exact k1
    have hkz : eNode C.w.g C.x k ≠ C.z := by
      intro h
      have := (C.placement.col (eNode C.w.g C.x k)).2 (h ▸ hzP)
      have h3' : pebbles algo3 C.w (eNode C.w.g C.x k) = 3 := hpk
      rw [h3'] at this
      omega
    refine ⟨T0 + 1 + k + 1, by omega, by omega, hst, ?_, ?_⟩
    · intro t ht
      by_cases htT : t ≤ T0
      · rw [hbefore t ht htT]; exact hxz
      by_cases htk : t ≤ T0 + 1 + k
      · obtain ⟨j, rfl⟩ : ∃ j, t = T0 + 1 + j := ⟨t - (T0 + 1), by omega⟩
        have hj := (hwalk j (by omega)).1
        show (C.state (T0 + 1 + j) C.a).pos ≠ C.z
        rw [hj]
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact hnz j C.z hjk hzl
        · rw [show j = k by omega]; exact hkz
      · obtain ⟨s, rfl⟩ : ∃ s, t = T0 + 1 + k + 1 + s := ⟨t - (T0 + 1 + k + 1), by omega⟩
        show (run ax algo3 C.w (T0 + 1 + k + 1 + s) C.a).pos ≠ C.z
        rw [run_add_of_stopped ax algo3 C.w (T0 + 1 + k + 1) C.a hst s]
        rw [show (run ax algo3 C.w (T0 + 1 + k + 1) C.a).pos = eNode C.w.g C.x k from hpos]
        exact hkz
    · intro u hu
      rcases hcov u hu with rfl | ⟨j, hj, hju⟩
      · exact ⟨t3, hx.1⟩
      · exact ⟨T0 + 1 + j, (hwalk j hj).1.trans hju⟩

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenExplore
