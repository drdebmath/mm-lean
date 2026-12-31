module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInBlocks

@[expose] public section

/-!
# Five-ring tower block proof: lift a block trace to a never-gathered round-robin execution

Navarra2025Oblivious, Theorem III.3, p. 5 → `liftBlockTrace` → PROVED.

The real round `t` activates robot `perm (t % k)`. Robot `perm i` sits at the position of its
block `block i` after `t / k` passes of the trace, plus one if it has already moved in the
current pass (`i < t % k`). Robots of other blocks sit at the abstract configuration
`p u`, `u = (t / k) * m + block (t % k)`; robots of the active block that already moved sit at
the destination of slot `block (t % k)`. The occupied set is therefore `nodes (p u)`, or that
set with the destination inserted, and the latter happens only for a stretchable block.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- In pass `E`, real position `E * m + x` with `x < m` is scheduled at slot `x`: the slot value is `x` itself. Used by `Lift.slot_val` and, with `x = (b _).val`, by `Lift.allowed_at` to identify the slot with the block `b (cur hk t)`. -/
theorem Lift.slot_val_lt {m : ℕ} (hm : 0 < m) (E x : ℕ) (hx : x < m) :
    (slot hm (E * m + x)).val = x := by
  show (E * m + x) % m = x
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- Slot value over a double pass: for `x < 2 * m`, `(slot hm (E * m + x)).val` is `x` when `x < m` and `x - m` otherwise (reduces to `Lift.slot_val_lt` with `E + 1` in the second case). Used in `Lift.frozen` to show that a slot different from `j` and `j + m` never schedules `j`. -/
theorem Lift.slot_val {m : ℕ} (hm : 0 < m) (E x : ℕ) (hx : x < 2 * m) :
    (slot hm (E * m + x)).val = if x < m then x else x - m := by
  split_ifs with h
  · exact slot_val_lt hm E x h
  · have e : E * m + x = (E + 1) * m + (x - m) := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e]; exact slot_val_lt hm (E + 1) (x - m) (by omega)

/-- A slot keeps its position while it is not scheduled. -/
theorem Lift.frozen {m : ℕ} (hm : 0 < m) {cross : Bool} {stretch : Fin m → Bool}
    {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p) (E a : ℕ) (j : Fin m) :
    ∀ d, a + d ≤ 2 * m → (∀ x, a ≤ x → x < a + d → x ≠ j.val ∧ x ≠ j.val + m) →
      p (E * m + a + d) j = p (E * m + a) j := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hd hx
    have h1 := ih (by omega) (fun x h1 h2 => hx x h1 (by omega))
    have hne : j ≠ slot hm (E * m + a + d) := by
      intro h
      have hs := slot_val hm E (a + d) (by omega)
      rw [← Nat.add_assoc, ← h] at hs
      have := hx (a + d) (by omega) (by omega)
      split_ifs at hs <;> omega
    exact ((trace (E * m + a + d)).2.1 j hne).trans h1

/-- Block `j` is unscheduled from position `E * m + j.val + 1` up to `(E + 1) * m + j.val` (a gap of `m - 1` steps, by `Lift.frozen`), so its abstract position at the start of the next pass equals its position right after its own move. Used by `Lift.cfg_eq` and `Lift.cfg_active`. -/
theorem Lift.next_eq {m : ℕ} (hm : 0 < m) {cross : Bool} {stretch : Fin m → Bool}
    {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p) (E : ℕ) (j : Fin m) :
    p ((E + 1) * m + j.val) j = p (E * m + j.val + 1) j := by
  have hj := j.isLt
  have h := frozen hm trace E (j.val + 1) j (m - 1) (by omega) (fun x h1 h2 => by omega)
  have e : (E + 1) * m + j.val = E * m + (j.val + 1) + (m - 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [e, h]; rfl

/-- The robot index activated in real round `t`. -/
def Lift.cur {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt t hk⟩

/-- The real configuration at round `t`. -/
def Lift.cfg {k m : ℕ} (p : ℕ → Fin m → ZMod 5) (e : Equiv.Perm (Fin k)) (b : Fin k → Fin m)
    (t : ℕ) (j : Fin k) : ZMod 5 :=
  p ((t / k + if (e.symm j).val < t % k then 1 else 0) * m + (b (e.symm j)).val) (b (e.symm j))

/-- Value of `Lift.cfg` at robot `e i`: `cfg` is defined through `e.symm`, and `Equiv.symm_apply_apply` cancels it, giving the trace position of block `b i` after `t / k` passes, plus one pass if `i.val < t % k`. Used by `Lift.cfg_eq`, `Lift.cfg_succ` and the `start` field in `liftBlockTrace`. -/
theorem Lift.cfg_perm {k m : ℕ} (p : ℕ → Fin m → ZMod 5) (e : Equiv.Perm (Fin k))
    (b : Fin k → Fin m) (t : ℕ) (i : Fin k) :
    cfg p e b t (e i) =
      p ((t / k + if i.val < t % k then 1 else 0) * m + (b i).val) (b i) := by
  simp only [cfg, Equiv.symm_apply_apply]

/-- Closed form of the real configuration at robot `e i` in round `t`, for a monotone block assignment `b`. If `i` already moved in this pass and shares the active block, it sits at the destination `p (t / k * m + (b (cur hk t)).val + 1)`; otherwise it sits at its block position in the abstract configuration `p (t / k * m + (b (cur hk t)).val)` (via `Lift.next_eq` or `Lift.frozen`). Used by `Lift.sub_nodes` and `Lift.allowed_at`. -/
theorem Lift.cfg_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {cross : Bool} {stretch : Fin m → Bool}
    {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p)
    (e : Equiv.Perm (Fin k)) {b : Fin k → Fin m} (mono : Monotone b) (t : ℕ) (i : Fin k) :
    cfg p e b t (e i) =
      if i.val < t % k ∧ b i = b (cur hk t) then
        p (t / k * m + (b (cur hk t)).val + 1) (b (cur hk t))
      else p (t / k * m + (b (cur hk t)).val) (b i) := by
  rw [cfg_perm]
  have hr : (cur hk t).val = t % k := rfl
  have hbi := (b i).isLt
  by_cases hi : i.val < t % k
  · have hle := Fin.le_iff_val_le_val.1 (mono (Fin.le_iff_val_le_val.2 (by omega) :
      i ≤ cur hk t))
    rw [ite_eq_left hi]
    by_cases hb : b i = b (cur hk t)
    · rw [ite_eq_left ⟨hi, hb⟩, hb]; exact next_eq hm trace _ _
    · rw [ite_eq_right (fun h => hb h.2)]
      have hne : (b i).val ≠ (b (cur hk t)).val := fun h => hb (Fin.ext h)
      have h := frozen hm trace (t / k) (b (cur hk t)).val (b i)
        (m + (b i).val - (b (cur hk t)).val) (by omega) (fun x h1 h2 => by omega)
      rw [← h]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
  · have hle := Fin.le_iff_val_le_val.1 (mono (Fin.le_iff_val_le_val.2 (by omega) :
      cur hk t ≤ i))
    rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), Nat.add_zero]
    have h := frozen hm trace (t / k) (b (cur hk t)).val (b i)
      ((b i).val - (b (cur hk t)).val) (by omega) (fun x h1 h2 => by omega)
    rw [← h]; congr 1; omega

theorem Lift.succ_divmod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ((t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1) ∨
      ((t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have h := Nat.div_add_mod t k
  have hr := Nat.mod_lt t hk
  rcases Nat.lt_or_ge (t % k + 1) k with h1 | h1
  · left
    have e : t + 1 = (t % k + 1) + k * (t / k) := by omega
    rw [e, Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h1,
      Nat.mod_eq_of_lt h1]
    exact ⟨Nat.zero_add _, rfl⟩
  · right
    have e : t + 1 = 0 + k * (t / k + 1) := by rw [Nat.mul_add]; omega
    refine ⟨?_, ?_, by omega⟩ <;> rw [e]
    · rw [Nat.add_mul_div_left _ _ hk]; simp
    · rw [Nat.add_mul_mod_self_left]; simp

theorem Lift.cfg_succ {k m : ℕ} (hk : 0 < k) (p : ℕ → Fin m → ZMod 5) (e : Equiv.Perm (Fin k))
    (b : Fin k → Fin m) (t : ℕ) (i : Fin k) :
    cfg p e b (t + 1) (e i) =
      if i = cur hk t then p ((t / k + 1) * m + (b i).val) (b i) else cfg p e b t (e i) := by
  rw [cfg_perm, cfg_perm]
  have hi : i = cur hk t ↔ i.val = t % k := Fin.ext_iff
  have hil := i.isLt
  have hr := Nat.mod_lt t hk
  have hc : (cur hk t).val = t % k := rfl
  have key : ((t + 1) / k + if i.val < (t + 1) % k then 1 else 0) =
      if i = cur hk t then t / k + 1 else (t / k + if i.val < t % k then 1 else 0) := by
    simp only [hi]
    rcases succ_divmod hk t with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2] <;> split_ifs <;> omega
  rw [key]
  split_ifs <;> rfl

theorem Lift.cfg_active {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {cross : Bool} {stretch : Fin m → Bool}
    {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p)
    (e : Equiv.Perm (Fin k)) (b : Fin k → Fin m) (t : ℕ) :
    cfg p e b (t + 1) (e (cur hk t)) =
      p (t / k * m + (b (cur hk t)).val + 1) (b (cur hk t)) := by
  rw [cfg_succ hk, ite_eq_left rfl]; exact next_eq hm trace _ _

theorem Lift.sub_nodes {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {cross : Bool} {stretch : Fin m → Bool}
    {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p)
    (e : Equiv.Perm (Fin k)) {b : Fin k → Fin m} (mono : Monotone b)
    (onto : Function.Surjective b) (t : ℕ) :
    nodes (p (t / k * m + (b (cur hk t)).val)) ⊆ nodes (cfg p e b t) := by
  intro x hx
  simp only [nodes, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, rfl⟩ := hx
  by_cases hj : j = b (cur hk t)
  · refine ⟨e (cur hk t), ?_⟩
    rw [cfg_eq hk hm trace e mono, ite_eq_right (fun h => lt_irrefl _ h.1), hj]
  · obtain ⟨i, hi⟩ := onto j
    refine ⟨e i, ?_⟩
    rw [cfg_eq hk hm trace e mono, ite_eq_right (fun h => hj (hi.symm.trans h.2)), hi]

theorem Lift.allowed_at {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {cross : Bool}
    {stretch : Fin m → Bool} {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p)
    (e : Equiv.Perm (Fin k)) {b : Fin k → Fin m} (mono : Monotone b)
    (onto : Function.Surjective b)
    (single : ∀ i j, b i = b j → stretch (b i) = false → i = j) (t : ℕ) :
    Allowed cross (nodes (cfg p e b t)) (cfg p e b t (e (cur hk t)))
      (cfg p e b (t + 1) (e (cur hk t))) := by
  have hu : slot hm (t / k * m + (b (cur hk t)).val) = b (cur hk t) :=
    Fin.ext (slot_val_lt hm _ _ (b _).isLt)
  have hst := trace (t / k * m + (b (cur hk t)).val)
  rw [hu] at hst
  obtain ⟨-, -, hA, hS⟩ := hst
  rw [cfg_active hk hm trace, cfg_eq hk hm trace e mono t (cur hk t),
    ite_eq_right (fun h => lt_irrefl _ h.1)]
  have hsub := sub_nodes hk hm trace e mono onto t
  by_cases hex : ∃ i : Fin k, i.val < t % k ∧ b i = b (cur hk t)
  · obtain ⟨i0, hi0, hb0⟩ := hex
    have hstr : stretch (b (cur hk t)) = true := by
      by_contra hf
      have h := single i0 (cur hk t) hb0 (by rw [hb0]; simpa using hf)
      rw [h] at hi0
      exact lt_irrefl _ hi0
    have heq : nodes (cfg p e b t) = insert (p (t / k * m + (b (cur hk t)).val + 1)
        (b (cur hk t))) (nodes (p (t / k * m + (b (cur hk t)).val))) := by
      apply Finset.Subset.antisymm
      · intro x hx
        simp only [nodes, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨j, rfl⟩ := hx
        rw [← e.apply_symm_apply j, cfg_eq hk hm trace e mono]
        split_ifs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rw [Finset.insert_subset_iff]
        refine ⟨?_, hsub⟩
        have h := cfg_eq hk hm trace e mono t i0
        rw [ite_eq_left ⟨hi0, hb0⟩] at h
        rw [← h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [heq]; exact hS hstr
  · have heq : nodes (cfg p e b t) = nodes (p (t / k * m + (b (cur hk t)).val)) := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx
      simp only [nodes, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨j, rfl⟩ := hx
      rw [← e.apply_symm_apply j, cfg_eq hk hm trace e mono,
        ite_eq_right (fun h => hex ⟨_, h⟩)]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [heq]; exact hA

theorem Lift.not_gathered {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {cross : Bool}
    {stretch : Fin m → Bool} {p : ℕ → Fin m → ZMod 5} (trace : BlockTrace hm cross stretch p)
    (e : Equiv.Perm (Fin k)) {b : Fin k → Fin m} (mono : Monotone b)
    (onto : Function.Surjective b) (t : ℕ) : ¬ Gathered (cfg p e b t) := by
  intro hg
  have h3 := (trace (t / k * m + (b (cur hk t)).val)).1
  have hsub := Finset.card_le_card (sub_nodes hk hm trace e mono onto t)
  have hle : (nodes (cfg p e b t)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [nodes, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hg i j
  omega

theorem liftBlockTrace (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hk : 0 < alg.robots) {m : ℕ} (hm' : 0 < m)
    (cross : Bool) (stretch : Fin m → Bool) (p : ℕ → Fin m → ZMod 5)
    (moves : Realizes alg cross) (trace : BlockTrace hm' cross stretch p)
    (order : BlockOrder (h5 ▸ w.start alg.robots) (p 0) stretch) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, h3, st⟩ := w
  cases h5
  have hstep : ∀ t, ∃ o, dest .none alg (Lift.cfg p order.perm order.block t) o
      (order.perm (Lift.cur hk t)) =
        Lift.cfg p order.perm order.block (t + 1) (order.perm (Lift.cur hk t)) :=
    fun t => moves _ _ _
      (Lift.allowed_at hk hm' trace order.perm order.mono order.onto order.single t)
  choose o hO using hstep
  refine ⟨{ pos := Lift.cfg p order.perm order.block
            active := fun t => {order.perm (Lift.cur hk t)}
            orient := fun t _ => o t
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, ?_⟩
  · funext j
    obtain ⟨i, rfl⟩ := order.perm.surjective j
    rw [Lift.cfg_perm]
    have hbi := (order.block i).isLt
    have h := Lift.frozen hm' trace 0 0 (order.block i) (order.block i).val (by omega)
      (fun x h1 h2 => by omega)
    simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ite_false, Nat.add_zero,
      Nat.zero_mul, Nat.zero_add] at h ⊢
    rw [h]
    exact (order.start i).symm
  · intro t j hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    rw [hm]
    exact (hO t).symm
  · intro t j hj
    rw [Set.mem_singleton_iff] at hj
    obtain ⟨i, rfl⟩ := order.perm.surjective j
    show Lift.cfg p order.perm order.block (t + 1) (order.perm i) =
      Lift.cfg p order.perm order.block t (order.perm i)
    rw [Lift.cfg_succ hk, ite_eq_right (fun h => hj (congrArg _ h))]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, ⟨order.perm, fun t j htj => ?_⟩⟩
    · intro a t
      refine ⟨alg.robots * t + (order.perm.symm a).val, ?_, ?_⟩
      · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk
        omega
      · show a ∈ ({order.perm (Lift.cur hk _)} : Set _)
        have hc : Lift.cur hk (alg.robots * t + (order.perm.symm a).val) = order.perm.symm a :=
          Fin.ext (by simp [Lift.cur, Nat.mod_eq_of_lt (order.perm.symm a).isLt])
        rw [hc, Equiv.apply_symm_apply]
        exact Set.mem_singleton a
    · show ({order.perm (Lift.cur hk t)} : Set _) = _
      rw [show Lift.cur hk t = j from Fin.ext htj]
  · exact not_gathers_of_forall (fun t => Lift.not_gathered hk hm' trace order.perm order.mono
      order.onto t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn
