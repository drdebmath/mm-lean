module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring with one hole, endpoints move into the hole

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_endOut` →
PROVED (CONDITIONAL: endpoints move into the hole).
Conditional proof piece for task #1374 under no multiplicity detection and round robin.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- At this turn only the preceding robots have taken their step in this epoch. -/
def endOut_shift {k : ℕ} (f : Fin k → ZMod 5) (i j : Fin k) : ZMod 5 :=
  f j - if j < i then 1 else 0

/-- If `x ≠ 0`, then `x - 1` does not wrap around in `ZMod 5`, so its representative is one less than `x.val`; adding `1` therefore recovers `x.val`. -/
private theorem endOut_pred_val {x : ZMod 5} (hx : x ≠ 0) :
    (x - 1).val + 1 = x.val := by
  have he := congrArg ZMod.val (sub_add_cancel x (1 : ZMod 5))
  rw [ZMod.val_add] at he
  change ((x - 1).val + 1) % 5 = x.val at he
  have hlt := (x - 1).val_lt
  have hne := mt (ZMod.val_eq_zero x).mp hx
  omega

/-- The only possible hole is just behind the active robot. It is filled if a preceding
member of the same block has already moved. -/
private theorem endOut_support {k : ℕ} (f : Fin k → ZMod 5)
    (hne : ∀ j, f j ≠ 0) (hsur : ∀ x : ZMod 5, x ≠ 0 → ∃ j, f j = x)
    (hmono : Monotone (fun i => (f i).val)) (i : Fin k) :
    (∀ v : ZMod 5, ∃ j, endOut_shift f i j = v) ∨
      (∀ v : ZMod 5, (∃ j, endOut_shift f i j = v) ↔ v ≠ f i - 1) := by
  have hother (v : ZMod 5) (hv : v ≠ f i - 1) :
      ∃ j, endOut_shift f i j = v := by
    by_cases hl : v.val < (f i).val
    · have hlt := (f i).val_lt
      have hvadd : (v + 1).val = v.val + 1 := by
        rw [ZMod.val_add]
        change (v.val + 1) % 5 = v.val + 1
        exact Nat.mod_eq_of_lt (by omega)
      have hneq : (v + 1).val ≠ (f i).val := by
        intro he
        exact hv (eq_sub_of_add_eq (ZMod.val_injective 5 he))
      obtain ⟨j, hj⟩ := hsur (v + 1) (by
        intro h
        rw [h] at hvadd
        change 0 = v.val + 1 at hvadd
        omega)
      have hji : j < i := by
        by_contra! hij
        have hle := hmono hij
        change (f i).val ≤ (f j).val at hle
        rw [hj, hvadd] at hle
        rw [hvadd] at hneq
        omega
      exact ⟨j, by simp [endOut_shift, hji, hj]⟩
    · by_cases he : v.val = (f i).val
      · exact ⟨i, by simp [endOut_shift, ZMod.val_injective 5 he]⟩
      · have hv0 : v ≠ 0 := by
          intro hz
          rw [hz] at hl he
          change ¬ 0 < (f i).val at hl
          change 0 ≠ (f i).val at he
          omega
        obtain ⟨j, hj⟩ := hsur v hv0
        have hji : ¬ j < i := by
          intro h
          have hle := hmono h.le
          change (f j).val ≤ (f i).val at hle
          rw [hj] at hle
          omega
        exact ⟨j, by simp [endOut_shift, hji, hj]⟩
  by_cases hblock : ∃ j, j < i ∧ f j = f i
  · left
    intro v
    by_cases h : v = f i - 1
    · obtain ⟨j, hj, he⟩ := hblock
      exact ⟨j, by simp [endOut_shift, hj, he, h]⟩
    · exact hother v h
  · right
    intro v
    refine ⟨?_, hother v⟩
    rintro ⟨j, hj⟩ rfl
    by_cases hji : j < i
    · simp only [endOut_shift, ite_eq_left hji] at hj
      rw [sub_eq_add_neg, sub_eq_add_neg] at hj
      exact hblock ⟨j, hji, add_right_cancel hj⟩
    · simp only [endOut_shift, ite_eq_right hji, sub_zero] at hj
      have hle := hmono (le_of_not_gt hji)
      change (f i).val ≤ (f j).val at hle
      rw [hj] at hle
      have hp := endOut_pred_val (hne i)
      omega

/-- Under no multiplicity detection (`.none`), `cap` of the number of robots at `x` is `1` when some `j` has `c j = x`, and `0` when no robot is at `x`. -/
private theorem endOut_cap {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) :
    cap .none (count c x) = if ∃ j, c j = x then 1 else 0 := by
  classical
  rw [cap]
  by_cases h : ∃ j, c j = x
  · obtain ⟨j, hj⟩ := h
    have hp : 0 < count c x := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    rw [ite_eq_left ⟨j, hj⟩, min_eq_right (by omega)]
  · have hz : count c x = 0 := by
      rw [count, Finset.card_eq_zero]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        h ⟨j, (Finset.mem_filter.mp hj).2⟩
    simp [h, hz]

/-- Full occupancy makes either orientation present the constant-one view. With a unique
hole behind the active robot, the positive orientation presents the endpoint view. -/
private theorem endOut_fullView {k : ℕ} {c : Fin k → ZMod 5}
    (h : ∀ x, ∃ j, c j = x) (p : ZMod 5) (o : Bool) :
    view .none c p o = fun _ => 1 := by
  funext z
  simp [view, endOut_cap, h]

/-- If the robots occupy exactly the nodes other than `p - 1` (the hypothesis `h`), then the view at `p` in orientation `true` is `0` at offset `-1`, the hole behind `p`, and `1` at every other offset. -/
private theorem endOut_holeView {k : ℕ} {c : Fin k → ZMod 5} {p : ZMod 5}
    (h : ∀ x, (∃ j, c j = x) ↔ x ≠ p - 1) :
    view .none c p true = fun z => if z = -1 then 0 else 1 := by
  funext z
  have he : p + z = p - 1 ↔ z = -1 := by rw [sub_eq_add_neg, add_right_inj]
  simp only [view, sign, ite_true, one_mul, endOut_cap, h, ne_eq, he]
  by_cases hz : z = -1 <;> simp [hz]

/-- The adversary-chosen orientation for configuration `c`: it is `false` exactly when every node is occupied and `alg` moves forward on the constant-one view, and `true` in all other cases. -/
noncomputable def endOut_frame (alg : RingProgram)
    (c : Fin alg.robots → ZMod 5) : Bool := by
  classical
  exact if (∀ x, ∃ j, c j = x) ∧ alg.move 5 (fun _ => 1) = .fwd then false else true

/-- If every node is occupied (`h`) and `alg` stays on the constant-one view (`ha`), then robot `j` stays at `c j` under `dest` with the frame chosen by `endOut_frame alg c`. -/
private theorem endOut_fullStay (alg : RingProgram) {c : Fin alg.robots → ZMod 5}
    (h : ∀ x, ∃ j, c j = x) (ha : alg.move 5 (fun _ => 1) = .stay) (j : Fin alg.robots) :
    dest .none alg c (endOut_frame alg c) j = c j := by
  rw [dest, endOut_fullView h, ha]
  simp [Move.delta]

/-- Given that `alg` moves backward on the hole view (`h0`) and that `c` is either fully occupied or has its unique hole behind robot `j` (`h`), either `c` is fully occupied and `alg` stays on the constant-one view, or robot `j` moves one step backward to `c j - 1`. -/
private theorem endOut_move (alg : RingProgram) {c : Fin alg.robots → ZMod 5}
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .bwd) (j : Fin alg.robots)
    (h : (∀ x, ∃ l, c l = x) ∨ (∀ x, (∃ l, c l = x) ↔ x ≠ c j - 1)) :
    ((∀ x, ∃ l, c l = x) ∧ alg.move 5 (fun _ => 1) = .stay) ∨
      dest .none alg c (endOut_frame alg c) j = c j - 1 := by
  rcases h with h | h
  · cases ha : alg.move 5 (fun _ => 1) with
    | stay => exact Or.inl ⟨h, rfl⟩
    | fwd =>
      right
      rw [dest, endOut_fullView h, ha]
      simp [endOut_frame, h, ha, sign, Move.delta, sub_eq_add_neg]
    | bwd =>
      right
      rw [dest, endOut_fullView h, ha]
      simp [endOut_frame, h, ha, sign, Move.delta, sub_eq_add_neg]
  · have hn : ¬ ∀ x, ∃ l, c l = x := fun hf => (h _).mp (hf (c j - 1)) rfl
    right
    have hf : endOut_frame alg c = true := by simp [endOut_frame, hn]
    rw [hf, dest, endOut_holeView h, h0]
    simp [sign, Move.delta, sub_eq_add_neg]

/-- The index of the robot active at turn `t`: `t % k`, which is a valid `Fin k` index because `hk : 0 < k`. -/
def endOut_cursor {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t hk⟩

/-- The predicted position of robot `j` at turn `t`: the base `y` shifted backward once per completed epoch (`t / k`), plus the shifted rank `endOut_shift f (endOut_cursor hk t) j` for the current turn. -/
def endOut_config {k : ℕ} (hk : 0 < k) (f : Fin k → ZMod 5)
    (y : ZMod 5) (t : ℕ) (j : Fin k) : ZMod 5 :=
  (y - (t / k : ℕ)) + endOut_shift f (endOut_cursor hk t) j

/-- One step of the predicted configuration: the robot at the cursor for turn `t` moves one step backward (`- 1`), and every other robot keeps its position from turn `t`. -/
private theorem endOut_next {k : ℕ} (hk : 1 < k) (f : Fin k → ZMod 5)
    (y : ZMod 5) (t : ℕ) (j : Fin k) :
    endOut_config (by omega) f y (t + 1) j =
      if j = endOut_cursor (by omega) t then endOut_config (by omega) f y t j - 1
      else endOut_config (by omega) f y t j := by
  have hrem := Nat.mod_lt t (Nat.zero_lt_of_lt hk)
  have hone := Nat.mod_eq_of_lt hk
  have hlt (s : ℕ) : j < endOut_cursor (by omega) s ↔ j.val < s % k := Iff.rfl
  have heq : j = endOut_cursor (by omega) t ↔ j.val = t % k := Fin.ext_iff
  simp only [endOut_config, endOut_shift, hlt, heq]
  by_cases h : t % k + 1 < k
  · have hsmall : t % k + 1 % k < k := by simpa only [hone] using h
    have hr : (t + 1) % k = t % k + 1 := by rw [Nat.add_mod_of_add_mod_lt hsmall, hone]
    have hq : (t + 1) / k = t / k := by
      rw [Nat.add_div_eq_of_add_mod_lt hsmall, Nat.div_eq_of_lt hk, add_zero]
    rw [hr, hq]
    split_ifs <;> first | omega | simp [add_sub_assoc]
  · have hlarge : k ≤ t % k + 1 % k := by rw [hone]; omega
    have hr : (t + 1) % k = 0 := by
      have hsum := Nat.add_mod_add_of_le_add_mod hlarge
      rw [hone] at hsum
      omega
    have hq : (t + 1) / k = t / k + 1 := by
      rw [Nat.add_div_eq_of_le_mod_add_mod hlarge (by omega), Nat.div_eq_of_lt hk, add_zero]
    rw [hr, hq]
    push_cast
    have hj := j.isLt
    split_ifs <;> first | omega | (simp only [sub_zero]; abel)

/-- The execution defined recursively from `start`: at turn `0` the robots are at `start`, and at each later turn the robot `active t` moves according to `dest .none alg c (endOut_frame alg c)` from the previous configuration `c`, while every other robot stays put. -/
noncomputable def endOut_run (alg : RingProgram) (start : Fin alg.robots → ZMod 5)
    (active : ℕ → Fin alg.robots) : ℕ → Fin alg.robots → ZMod 5
  | 0 => start
  | t + 1 => fun j =>
    let c := endOut_run alg start active t
    if j = active t then dest .none alg c (endOut_frame alg c) j else c j

/-- A round-robin adversary when endpoints move into the hole. -/
theorem fiveFour_endOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨n, hn, start⟩ := w
  change n = 5 at h5
  subst n
  change alg.move 5 (fun z => if z = -1 then 0 else 1) = .bwd at h0
  obtain ⟨y, hy, hsur⟩ := hc
  have hkpos : 0 < alg.robots := by omega
  let s := start alg.robots
  obtain ⟨π, hπ⟩ := exists_perm_monotone_rank hkpos (fun j => (s j - y).val)
  let f : Fin alg.robots → ZMod 5 := fun i => s (π i) - y
  have hf0 (i : Fin alg.robots) : f i ≠ 0 := fun h => hy (π i) (sub_eq_zero.mp h)
  have hfs (x : ZMod 5) (hx : x ≠ 0) : ∃ i, f i = x := by
    obtain ⟨j, hj⟩ := hsur (x + y) (by simpa using hx)
    change s j = x + y at hj
    exact ⟨π.symm j, by simp [f, hj]⟩
  let cursor := endOut_cursor hkpos
  let active := fun t => π (cursor t)
  let pos := endOut_run alg s active
  let C := fun t j => endOut_config hkpos f y t (π.symm j)
  have hC (t : ℕ) :
      (∀ x, ∃ j, C t j = x) ∨ (∀ x, (∃ j, C t j = x) ↔ x ≠ C t (active t) - 1) := by
    let b : ZMod 5 := y - (t / alg.robots : ℕ)
    have hpoint : C t (active t) = b + f (cursor t) := by
      simp [C, active, cursor, endOut_config, endOut_shift, b]
    have hocc (x : ZMod 5) :
        (∃ j, C t j = x) ↔ ∃ i, endOut_shift f (cursor t) i = x - b := by
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨π.symm j, ?_⟩
        change b + endOut_shift f (cursor t) (π.symm j) = x at hj
        rw [← hj]
        abel
      · rintro ⟨i, hi⟩
        refine ⟨π i, ?_⟩
        change b + endOut_shift f (cursor t) (π.symm (π i)) = x
        rw [π.symm_apply_apply, hi]
        abel
    rcases endOut_support f hf0 hfs hπ (cursor t) with h | h
    · exact Or.inl fun x => (hocc x).mpr (h (x - b))
    · right
      intro x
      rw [hocc, h, hpoint]
      constructor
      · intro hx he
        apply hx
        rw [he]
        abel
      · intro hx he
        apply hx
        rw [← sub_add_cancel x b, he]
        abel
  have hstart : pos 0 = C 0 := by
    funext j
    have hz : ¬ π.symm j < endOut_cursor hkpos 0 := by
      change ¬ (π.symm j).val < 0 % alg.robots
      simp
    simp [pos, endOut_run, C, endOut_config, endOut_shift, hz, f]
  have hrec (t : ℕ) (j : Fin alg.robots) :
      C (t + 1) j = if j = active t then C t j - 1 else C t j := by
    change endOut_config hkpos f y (t + 1) (π.symm j) = _
    rw [endOut_next (by omega)]
    have he : π.symm j = endOut_cursor hkpos t ↔ j = active t := by
      simp [active, cursor, π.symm_apply_eq]
    simp only [he]
    rfl
  have hstep (t : ℕ) (j : Fin alg.robots) :
      pos (t + 1) j =
        if j = active t then dest .none alg (pos t) (endOut_frame alg (pos t)) j else pos t j :=
    rfl
  have hinv (t : ℕ) : pos t = C t ∨
      (∀ x, ∃ j, pos t j = x) ∧ alg.move 5 (fun _ => 1) = .stay := by
    induction t with
    | zero => exact Or.inl hstart
    | succ t ih =>
      rcases ih with he | ⟨hf, ha⟩
      · rcases endOut_move alg h0 (active t) (hC t) with ⟨hf, ha⟩ | hd
        · right
          refine ⟨?_, ha⟩
          intro x
          obtain ⟨j, hj⟩ := hf x
          exact ⟨j, by simp [hstep, he, endOut_fullStay alg hf ha, hj]⟩
        · left
          funext j
          rw [hstep, hrec, he]
          split_ifs with hj
          · subst j
            exact hd
          · rfl
      · right
        refine ⟨?_, ha⟩
        intro x
        obtain ⟨j, hj⟩ := hf x
        exact ⟨j, by simp [hstep, endOut_fullStay alg hf ha, hj]⟩
  let σ : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) := fun t => {active t}
  have hσ : axes.scheduler.allows axes.order σ := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨active t, rfl⟩, ?_⟩, ⟨π, ?_⟩⟩
    · intro j t
      obtain ⟨t', ht', hj⟩ := rrSchedule_fair _ hkpos (π.symm j) t
      change π.symm j ∈ ({cursor t'} : Set _) at hj
      exact ⟨t', ht', Set.mem_singleton_iff.mpr (by
        rw [← π.apply_symm_apply j, Set.mem_singleton_iff.mp hj])⟩
    · intro t j hj
      change ({π (cursor t)} : Set _) = {π j}
      rw [show cursor t = j from Fin.ext hj]
  refine ⟨{
    pos := pos
    active := σ
    orient := fun t _ => endOut_frame alg (pos t)
    start := rfl
    step_active := fun t j hj => by
      rw [hstep, ite_eq_left (Set.mem_singleton_iff.mp hj), hm]
    step_idle := fun t j hj => by
      rw [hstep, ite_eq_right (fun he => hj (Set.mem_singleton_iff.mpr he))]
    sched := hσ
  }, not_gathers_of_forall ?_⟩
  intro t hg
  change Gathered (pos t) at hg
  have htwo (a b : ZMod 5) (hab : a ≠ b)
      (ha : ∃ j, pos t j = a) (hb : ∃ j, pos t j = b) : False := by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact hab (hi.symm.trans ((hg i j).trans hj))
  have hfull (h : ∀ x, ∃ j, pos t j = x) : False :=
    htwo 0 1 (by decide) (h 0) (h 1)
  rcases hinv t with he | ⟨hf, _⟩
  · rcases hC t with hf | hh
    · exact hfull (by rw [he]; exact hf)
    · let x := C t (active t) - 1
      refine htwo (x + 1) (x + 2) ?_ ?_ ?_
      · intro h
        exact (by decide : (1 : ZMod 5) ≠ 2) (add_left_cancel h)
      · rw [he]
        exact (hh _).mpr fun h => (by decide : (1 : ZMod 5) ≠ 0)
          (add_left_cancel (h.trans (add_zero x).symm))
      · rw [he]
        exact (hh _).mpr fun h => (by decide : (2 : ZMod 5) ≠ 0)
          (add_left_cancel (h.trans (add_zero x).symm))
  · exact hfull hf

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
