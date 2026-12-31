module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Proofs
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRr

@[expose] public section

/-!
# Gathering on rings under round robin: no rule gathers every start (12 Nov 2026)

`lb_ring_rr_every_team` (`∀ k ≥ 3`, `QuestionOnT … (Bound.exact k)`; the generated row before hub task 268):
[Navarra2025Oblivious] Theorem III.2 i), the start with two adjacent occupied nodes.

The row itself is per start since hub task 268 (joint 2b, Lean 7f88876d5) and is STATED ONLY here:
its non-vacuity witness is `lb_ring_rr_0_class_admitted` (section 6).  Its proof is assembled in
`RingRRPerStart.lean` from the seven shapes of `Models.unsolvableStart_ring_rr` in `RingRRUC/`, a
separate proof task (decoupled from the hub task 268 audit on 26 Nov 2026), so this file imports
none of those pieces.

The instance: the ring of `4` nodes, robot `j` on node `j mod 2`.  The round-robin order is the
order of the indices.  The adversary orients every robot so that the other occupied neighbour is
`+1` in its frame (`orient4`); then every robot of a two-adjacent-nodes configuration sees the
view `[1, 1, 0, 0]` (`view_canon4`), and the rule is its one answer `m` there:

* `stay`: nothing moves;
* `fwd` (toward the other node): robot `j` stands on node `(j + its activations) mod 2`
  (`posF`), and at every time two consecutive robots stand on different nodes;
* `bwd` (away): a single move never gathers — the only gathering move is a lone robot stepping
  toward the other node, and at that view the rule steps away (`bwd_step`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRR

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC (count_eq_zero_iff cap_none_eq)

/-! ## 1. Views on the ring of four nodes -/

/-- The canonical view: the robot's node and the next one occupied. -/
def V4 : ZMod 4 → ℕ := ![1, 1, 0, 0]

/-- For a base node `p` and orientation `o`, the offset `z` lands on `p` or on the next node `p + sign o` exactly when `z = 0` or `z = 1`. -/
theorem near4 : ∀ (p : ZMod 4) (o : Bool) (z : ZMod 4),
    (p + sign o * z = p ∨ p + sign o * z = p + sign o) ↔ (z = 0 ∨ z = 1) := by decide

/-- The canonical view `V4` is `1` at offsets `0` and `1` and `0` at every other offset in `ZMod 4`. -/
theorem V4_eq : ∀ z : ZMod 4, V4 z = if z = 0 ∨ z = 1 then 1 else 0 := by decide

/-- **The canonical view**: if the occupied nodes are `p` and `p + s`, the robot on `p` with the
orientation `s` sees `[1, 1, 0, 0]`. -/
theorem view_canon4 {k : ℕ} (c : Fin k → ZMod 4) (p : ZMod 4) (o : Bool)
    (hocc : ∀ l, c l = p ∨ c l = p + sign o) (h0 : ∃ l, c l = p) (h1 : ∃ l, c l = p + sign o) :
    view .none c p o = V4 := by
  funext z
  rw [V4_eq z]
  simp only [view, cap_none_eq, count_eq_zero_iff]
  have hn := near4 p o z
  by_cases hz : z = 0 ∨ z = 1
  · rw [if_pos hz, if_neg]
    rcases hn.mpr hz with hz' | hz'
    · obtain ⟨l, hl⟩ := h0; exact fun h => h l (hl.trans hz'.symm)
    · obtain ⟨l, hl⟩ := h1; exact fun h => h l (hl.trans hz'.symm)
  · rw [if_neg hz, if_pos]
    intro l hl
    rcases hocc l with h | h
    · exact hz (hn.mp (Or.inl (hl ▸ h)))
    · exact hz (hn.mp (Or.inr (hl ▸ h)))

/-- The adversary's orientation: `+1` when the next node is occupied. -/
def orient4 {k : ℕ} (c : Fin k → ZMod 4) (j : Fin k) : Bool :=
  decide (∃ l, c l = c j + 1)

/-- On two adjacent occupied nodes the orientation points to the other one. -/
theorem orient4_pair {k : ℕ} (c : Fin k → ZMod 4) (j : Fin k) (y : ZMod 4)
    (hocc : ∀ l, c l = c j ∨ c l = y) (hy : ∃ l, c l = y) (hadj : y = c j + 1 ∨ y = c j - 1) :
    y = c j + sign (orient4 c j) := by
  unfold orient4
  rcases hadj with h | h
  · rw [decide_eq_true (h ▸ hy)]; simp [sign, h]
  · have hn : ¬ ∃ l, c l = c j + 1 := by
      rintro ⟨l, hl⟩
      rcases hocc l with h' | h'
      · have : c j + 1 = c j := hl.symm.trans h'
        have := congrArg (· - c j) this; simp at this
        exact absurd this (by decide)
      · rw [h] at h'
        have : c j + 1 = c j - 1 := hl.symm.trans h'
        have h2 : (2 : ZMod 4) = 0 := by linear_combination this
        exact absurd h2 (by decide)
    rw [decide_eq_false hn]; simp [sign, h, sub_eq_add_neg]

/-! ## 2. Two adjacent occupied nodes `0, 1` -/

/-- Every robot on `0` or `1`, and both occupied. -/
def PairOK {k : ℕ} (c : Fin k → ZMod 4) : Prop :=
  (∀ l, c l = 0 ∨ c l = 1) ∧ (∃ l, c l = 0) ∧ (∃ l, c l = 1)

/-- The other node of the pair. -/
def oth (x : ZMod 4) : ZMod 4 := if x = 0 then 1 else 0

/-- If `hc : PairOK c`, then for robot `j` the orientation `orient4 c j` points from `c j` to the other occupied node `oth (c j)`, and the view of `c` at `c j` with that orientation is the canonical view `V4`. -/
theorem pair_view {k : ℕ} (c : Fin k → ZMod 4) (hc : PairOK c) (j : Fin k) :
    c j + sign (orient4 c j) = oth (c j) ∧ view .none c (c j) (orient4 c j) = V4 := by
  obtain ⟨hall, h0, h1⟩ := hc
  have hy : oth (c j) = c j + sign (orient4 c j) := by
    apply orient4_pair c j (oth (c j))
    · intro l; rcases hall l with h | h <;> rcases hall j with h' | h' <;> rw [h, h'] <;> decide
    · rcases hall j with h' | h' <;> rw [h'] <;> assumption
    · rcases hall j with h' | h' <;> rw [h'] <;> decide
  refine ⟨hy.symm, view_canon4 c _ _ ?_ ⟨j, rfl⟩ ?_⟩
  · intro l; rw [← hy]
    rcases hall l with h | h <;> rcases hall j with h' | h' <;> rw [h, h'] <;> decide
  · rw [← hy]; rcases hall j with h' | h' <;> rw [h'] <;> assumption

/-! ## 3. The run -/

/-- The number of activations of robot `j` before round `t` (round robin in index order). -/
def flips (k j t : ℕ) : ℕ := t / k + (if j < t % k then 1 else 0)

/-- With `1 < k`, the robot activated in round `t`, namely index `t % k`, has one more activation before round `t + 1` than before round `t` under `flips k`. -/
theorem flips_self (k t : ℕ) (hk1 : 1 < k) : flips k (t % k) (t + 1) = flips k (t % k) t + 1 := by
  have hk : 0 < k := by omega
  unfold flips
  have h1 := Nat.div_add_mod t k
  have h2 := Nat.div_add_mod (t + 1) k
  have h3 := Nat.mod_lt t hk
  have h4 := Nat.mod_lt (t + 1) hk
  rcases Nat.lt_or_ge (t % k + 1) k with h | h
  · have e1 : (t + 1) % k = t % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt h]
    have e2 : (t + 1) / k = t / k := by
      have : k * ((t + 1) / k) = k * (t / k) := by omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2]; simp
  · have e1 : (t + 1) % k = 0 := by
      have : t % k = k - 1 := by omega
      rw [Nat.add_mod, this, show 1 % k = 1 from Nat.mod_eq_of_lt (by omega),
        show k - 1 + 1 = k by omega, Nat.mod_self]
    have e2 : (t + 1) / k = t / k + 1 := by
      have : k * ((t + 1) / k) = k * (t / k + 1) := by rw [mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2]; simp

/-- With `1 < k` and `hj : j < k`, if `hne : j ≠ t % k`, then robot `j` is not activated in round `t`, so its `flips k j` count is unchanged from round `t` to round `t + 1`. -/
theorem flips_other (k t j : ℕ) (hk1 : 1 < k) (hj : j < k) (hne : j ≠ t % k) :
    flips k j (t + 1) = flips k j t := by
  have hk : 0 < k := by omega
  unfold flips
  have h1 := Nat.div_add_mod t k
  have h2 := Nat.div_add_mod (t + 1) k
  have h3 := Nat.mod_lt t hk
  rcases Nat.lt_or_ge (t % k + 1) k with h | h
  · have e1 : (t + 1) % k = t % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt h]
    have e2 : (t + 1) / k = t / k := by
      have : k * ((t + 1) / k) = k * (t / k) := by omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2]
    by_cases hlt : j < t % k
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]
  · have e1 : (t + 1) % k = 0 := by
      have : t % k = k - 1 := by omega
      rw [Nat.add_mod, this, show 1 % k = 1 from Nat.mod_eq_of_lt (by omega),
        show k - 1 + 1 = k by omega, Nat.mod_self]
    have e2 : (t + 1) / k = t / k + 1 := by
      have : k * ((t + 1) / k) = k * (t / k + 1) := by rw [mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2, if_neg (by omega), if_pos (by omega)]

/-- The node of parity `m`. -/
def par (m : ℕ) : ZMod 4 := if m % 2 = 0 then 0 else 1

/-- Successing the parity index moves `par` to the other node of the pair: `par (m + 1) = oth (par m)`. -/
theorem par_succ (m : ℕ) : par (m + 1) = oth (par m) := by
  unfold par oth
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_pos h, if_neg (show ¬ (m + 1) % 2 = 0 by omega)]; rfl
  · rw [if_neg (show ¬ m % 2 = 0 by omega), if_pos (show (m + 1) % 2 = 0 by omega)]; decide

/-- Every value of `par m` is one of the two nodes of the pair, `0` or `1`. -/
theorem par_cases (m : ℕ) : par m = 0 ∨ par m = 1 := by unfold par; split_ifs <;> simp

section run

variable (a : RingProgram) (hk : 3 ≤ a.robots)
include hk

/-- The robot activated in round `t`: the order of the indices. -/
def act (t : ℕ) : Fin a.robots := ⟨t % a.robots, Nat.mod_lt _ (by omega)⟩

omit hk in
/-- The start: robot `j` on node `j mod 2`. -/
def start4 (k : ℕ) : Fin k → ZMod 4 := fun j => par j.val

/-- The positions of the run. -/
def pos : ℕ → Fin a.robots → ZMod 4
  | 0 => start4 a.robots
  | t + 1 => Function.update (pos t) (act a hk t)
      (dest .none a (pos t) (orient4 (pos t) (act a hk t)) (act a hk t))

/-- The explicit run when the rule steps toward the other node. -/
def posF (t : ℕ) (j : Fin a.robots) : ZMod 4 := par (j.val + flips a.robots j.val t)

/-- For every round `t`, the explicit forward run `posF a t` satisfies `PairOK`: every robot is on `0` or `1`, and both nodes are occupied. -/
theorem posF_ok (t : ℕ) : PairOK (posF a t) := by
  have hk0 : 0 < a.robots := by omega
  refine ⟨fun l => par_cases _, ?_⟩
  obtain ⟨i, hi, hsame⟩ : ∃ i, i + 1 < a.robots ∧ flips a.robots (i + 1) t = flips a.robots i t := by
    have hr := Nat.mod_lt t hk0
    by_cases h2 : 2 ≤ t % a.robots
    · refine ⟨t % a.robots - 2, by omega, ?_⟩
      unfold flips; rw [if_pos (by omega), if_pos (by omega)]
    · refine ⟨t % a.robots, by omega, ?_⟩
      unfold flips; rw [if_neg (by omega), if_neg (by omega)]
  have hdiff : posF a t ⟨i + 1, hi⟩ = oth (posF a t ⟨i, by omega⟩) := by
    unfold posF; simp only; rw [hsame, show i + 1 + flips a.robots i t =
      i + flips a.robots i t + 1 by ring, par_succ]
  rcases par_cases (i + flips a.robots i t) with h | h
  · refine ⟨⟨⟨i, by omega⟩, h⟩, ⟨⟨i + 1, hi⟩, ?_⟩⟩
    rw [hdiff]; unfold posF; simp only; rw [h]; rfl
  · refine ⟨⟨⟨i + 1, hi⟩, ?_⟩, ⟨⟨i, by omega⟩, h⟩⟩
    rw [hdiff]; unfold posF; simp only; rw [h]; rfl

/-- The initial configuration `start4 a.robots` satisfies `PairOK`: every robot starts on `0` or `1`, and both nodes are occupied (robots `0` and `1`). -/
theorem start_ok : PairOK (start4 a.robots) :=
  ⟨fun l => par_cases _, ⟨⟨0, by omega⟩, rfl⟩, ⟨⟨1, by omega⟩, rfl⟩⟩

omit hk in
/-- The move at the canonical view. -/
def m4 : Move := a.move 4 V4

omit hk in
/-- If `hc : PairOK c`, the destination of robot `j` from `c` with orientation `orient4 c j` is `c j + sign (orient4 c j) * (m4 a).delta`, where `m4 a` is the move at the canonical view `V4`. -/
theorem dest_pair (c : Fin a.robots → ZMod 4) (hc : PairOK c) (j : Fin a.robots) :
    dest .none a c (orient4 c j) j = c j + sign (orient4 c j) * (m4 a).delta := by
  unfold dest; rw [(pair_view c hc j).2]; rfl

/-- If the move at the canonical view is `m4 a = .stay`, then for every round `t` the actual run `pos a hk t` remains the initial configuration `start4 a.robots`. -/
theorem stay_pos (hm : m4 a = .stay) : ∀ t, pos a hk t = start4 a.robots := by
  intro t; induction t with
  | zero => rfl
  | succ t ih =>
    show Function.update _ _ _ = _
    rw [ih, dest_pair a _ (start_ok a hk), hm]
    simp [Move.delta]

/-- If the move at the canonical view is `m4 a = .fwd`, then for every round `t` the actual run `pos a hk t` equals the explicit forward run `posF a t`. -/
theorem fwd_pos (hm : m4 a = .fwd) : ∀ t, pos a hk t = posF a t := by
  have hk0 : 0 < a.robots := by omega
  intro t; induction t with
  | zero =>
    funext j; show par j.val = par (j.val + flips a.robots j.val 0)
    simp [flips]
  | succ t ih =>
    show Function.update _ _ _ = _
    rw [ih, dest_pair a _ (posF_ok a hk t), hm]
    funext j
    by_cases hj : j = act a hk t
    · subst hj
      rw [Function.update_self, show (Move.fwd).delta = (1 : ZMod 4) from rfl, mul_one,
        (pair_view _ (posF_ok a hk t) _).1]
      unfold posF act; simp only
      rw [flips_self _ _ (by omega), ← add_assoc, par_succ]
    · rw [Function.update_of_ne hj]
      unfold posF
      rw [flips_other _ _ _ (by omega) j.isLt (fun h => hj (Fin.ext h))]

end run

/-! ### `bwd` -/

theorem far4 : ∀ (p : ZMod 4) (o : Bool) (m : Move), p + sign o * m.delta ≠ p + 2 := by
  intro p o m; cases o <;> cases m <;> revert p <;> decide

theorem away4 : ∀ (p : ZMod 4) (o : Bool), p + sign o * (Move.bwd).delta ≠ p + sign o := by
  intro p o; cases o <;> revert p <;> decide

theorem split4 : ∀ (p y : ZMod 4), y ≠ p → y = p + 1 ∨ y = p - 1 ∨ y = p + 2 := by decide

theorem bwd_step (a : RingProgram) (hk : 3 ≤ a.robots) (hm : m4 a = .bwd)
    (c : Fin a.robots → ZMod 4) (hc : ¬ Gathered c)
    (j : Fin a.robots) : ¬ Gathered (Function.update c j (dest .none a c (orient4 c j) j)) := by
  intro hg
  set y := dest .none a c (orient4 c j) j with hydef
  have hother : ∀ l, l ≠ j → c l = y := fun l hl => by
    have := hg l j
    rwa [Function.update_of_ne hl, Function.update_self] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l, l ≠ j := by
    by_cases h : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
  have hpy : c j ≠ y := by
    intro hp; apply hc; intro l l'
    have e : ∀ i, c i = y := fun i => by
      by_cases hi : i = j
      · rw [hi]; exact hp
      · exact hother i hi
    rw [e l, e l']
  have hocc : ∀ l, c l = c j ∨ c l = y := fun l => by
    by_cases hl : l = j
    · left; rw [hl]
    · right; exact hother l hl
  have hbwd : ∀ (hadj : y = c j + 1 ∨ y = c j - 1), False := fun hadj => by
    have ho := orient4_pair c j y hocc ⟨l₀, hother l₀ hl₀⟩ hadj
    have hv := view_canon4 c (c j) (orient4 c j) (by rw [← ho]; exact hocc) ⟨j, rfl⟩
      (by rw [← ho]; exact ⟨l₀, hother l₀ hl₀⟩)
    have : y = c j + sign (orient4 c j) * (Move.bwd).delta := by
      rw [hydef]; unfold dest; rw [hv]; exact congrArg _ (congrArg _ (congrArg _ hm))
    exact away4 (c j) (orient4 c j) (this.symm.trans ho)
  rcases split4 (c j) y (Ne.symm hpy) with h | h | h
  · exact hbwd (Or.inl h)
  · exact hbwd (Or.inr h)
  · exact far4 (c j) (orient4 c j) _ (hydef.symm.trans h)

theorem pos_never (a : RingProgram) (hk : 3 ≤ a.robots) : ∀ t, ¬ Gathered (pos a hk t) := by
  have hpair : ∀ {c : Fin a.robots → ZMod 4}, PairOK c → ¬ Gathered c := by
    rintro c ⟨-, ⟨l, hl⟩, ⟨l', hl'⟩⟩ hg
    have := hg l l'; rw [hl, hl'] at this; exact absurd this (by decide)
  rcases hm : m4 a with _ | _ | _
  · intro t; rw [stay_pos a hk hm t]; exact hpair (start_ok a hk)
  · intro t; rw [fwd_pos a hk hm t]; exact hpair (posF_ok a hk t)
  · intro t; induction t with
    | zero => exact hpair (start_ok a hk)
    | succ t ih => exact bwd_step a hk hm _ ih _

/-! ## 4. The execution and the row -/

/-- The ring of four nodes, robot `j` on node `j mod 2`. -/
def ring4 : RingInstance := ⟨4, by norm_num, fun k => start4 k⟩

theorem rr_ok (a : RingProgram) (hk : 3 ≤ a.robots) :
    Models.axes_ring_rr.scheduler.allows Models.axes_ring_rr.order
      (fun t => ({act a hk t} : Set (Fin a.robots))) := by
  have hk0 : 0 < a.robots := by omega
  refine ⟨⟨fun t => ⟨act a hk t, rfl⟩, fun j t => ⟨a.robots * t + j.val, by nlinarith, ?_⟩⟩,
    ⟨(1 : Equiv.Perm (Fin a.robots)), fun t j hj => ?_⟩⟩
  · show j ∈ ({act a hk _} : Set (Fin a.robots))
    rw [Set.mem_singleton_iff]; apply Fin.ext
    show j.val = (a.robots * t + j.val) % a.robots
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  · show ({act a hk t} : Set (Fin a.robots)) = {(1 : Equiv.Perm (Fin a.robots)) j}
    rw [Equiv.Perm.one_apply]; congr 1; exact Fin.ext hj

/-- **The execution** of the program `a` on `ring4`, round robin in index order. -/
def exec4 (a : RingProgram) (hk : 3 ≤ a.robots) : Execution Models.axes_ring_rr ring4 a where
  pos := pos a hk
  active t := {act a hk t}
  orient t j := orient4 (pos a hk t) j
  start := rfl
  step_active t j hj := by
    have hj' : j = act a hk t := hj
    subst hj'
    show Function.update _ _ _ (act a hk t) = _
    rw [Function.update_self]; rfl
  step_idle t j hj := by
    have hj' : j ≠ act a hk t := hj
    exact Function.update_of_ne hj' _ _
  sched := rr_ok a hk

theorem not_ringSolves4 (a : RingProgram) (hk : 3 ≤ a.robots) :
    ¬ ringSolves Models.axes_ring_rr a ring4 := fun h =>
  not_gathers_of_forall (pos_never a hk) (h.2 (exec4 a hk))

/-- **[Navarra2025Oblivious] Theorem III.2 i), `ring-rr`, team by team**: for every team `k ≥ 3`,
no rule gathers every admitted start under round robin.  This was the generated row
`obligation_lb_Navarra2025Oblivious_ring_rr_0` before hub task 268, which restated the row per
start on `Models.unsolvableStart_ring_rr` (STATED ONLY); the team reading stays proved here.
(Non-vacuity, a rule that gathers some non-gathered start of `k` robots under every round-robin
order, is `ring_rr_met` below, with the finalization rule `fin5`.) -/
theorem lb_ring_rr_every_team :
    ∀ k : ℕ, 3 ≤ k → QuestionOnT Models.model_ring_rr (fun _ => True) (Bound.exact k)
      Bound.finite Bound.finite Bound.finite := by
  intro k hk
  refine QuestionOnT.of_forall fun u C _ => ⟨⟨ring4, k, by omega⟩, ⟨⟨⟨rfl, trivial⟩, ?_⟩, rfl⟩,
    trivial, fun h => ?_⟩
  · show ¬ Gathered (start4 k)
    rintro hg
    have := hg ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [start4, par] at this
    exact absurd this (by decide : ((0 : ZMod 4) ≠ 1))
  · exact not_ringSolves4 (u.run k) hk h.1.2

#print axioms lb_ring_rr_every_team

/-! ## 5. Non-vacuity: a rule that gathers a start of every team under every round-robin order

The finalization of GATHERRING ([Navarra2025Oblivious] tasks T5–T7): on the ring of five nodes,
the robots on `−1` and `+1`, node `0` empty.  The rule `fin5` stays when both neighbours are
occupied, steps toward an occupied neighbour, else toward an occupied node at distance two,
else stays.  In the first epoch every activated robot is on `±1` and steps onto `0`
(`fin_dest`); round robin activates every robot once per epoch, so after one epoch all robots
are on `0`, where they stay. -/

/-- The finalizing rule. -/
def fin5 : UniformRingProgram where
  move _ v :=
    if 1 ≤ v 1 ∧ 1 ≤ v (-1) then .stay
    else if 1 ≤ v 1 then .fwd
    else if 1 ≤ v (-1) then .bwd
    else if 1 ≤ v 2 then .fwd
    else if 1 ≤ v (-2) then .bwd
    else .stay

/-- The view of flags: which of `−1, 0, 1` are occupied (nothing else is). -/
def flagView (a b c : Bool) (p : ZMod 5) (o : Bool) : ZMod 5 → ℕ := fun z =>
  if (p + sign o * z = -1 ∧ a = true) ∨ (p + sign o * z = 0 ∧ b = true) ∨
    (p + sign o * z = 1 ∧ c = true) then 1 else 0

/-- **The move of an activated robot on `±1`**: it steps onto `0`, whenever another node is
occupied. -/
theorem fin_dest : ∀ (a b c o : Bool) (p : ZMod 5), (p = -1 ∨ p = 1) →
    (p = -1 → a = true) → (p = 1 → c = true) →
    (b = true ∨ (p = -1 ∧ c = true) ∨ (p = 1 ∧ a = true)) →
    p + sign o * (fin5.move 5 (flagView a b c p o)).delta = 0 := by
  intro a b c o p hp
  rcases hp with rfl | rfl <;> cases a <;> cases b <;> cases c <;> cases o <;> decide

/-- With everybody on `0`, an activated robot stays. -/
theorem fin_stay : ∀ o : Bool, (0 : ZMod 5) + sign o * (fin5.move 5 (flagView false true false 0 o)).delta = 0 := by
  intro o; cases o <;> decide

/-- The view of a configuration on `−1, 0, 1` is its flag view. -/
theorem view_flags {k : ℕ} (c : Fin k → ZMod 5) (hc : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (p : ZMod 5) (o : Bool) :
    view .none c p o = flagView (decide (∃ l, c l = -1)) (decide (∃ l, c l = 0))
      (decide (∃ l, c l = 1)) p o := by
  funext z
  simp only [view, cap_none_eq, count_eq_zero_iff, flagView]
  by_cases h : ∃ l, c l = p + sign o * z
  · obtain ⟨l, hl⟩ := h
    rw [if_neg (fun h' => h' l hl), if_pos]
    rcases hc l with h' | h' | h'
    · left; exact ⟨hl ▸ h', decide_eq_true ⟨l, h'⟩⟩
    · right; left; exact ⟨hl ▸ h', decide_eq_true ⟨l, h'⟩⟩
    · right; right; exact ⟨hl ▸ h', decide_eq_true ⟨l, h'⟩⟩
  · push Not at h
    rw [if_pos h, if_neg]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> obtain ⟨l, hl⟩ := of_decide_eq_true h2 <;>
      exact h l (hl.trans h1.symm)

/-- The start: robot `0` on `1`, the others on `−1`. -/
def startF (k : ℕ) : Fin k → ZMod 5 := fun j => if j.val = 0 then 1 else -1

/-- The ring of five nodes with that start for every team. -/
def ringF : RingInstance := ⟨5, by norm_num, startF⟩

/-- **Every execution of a program with the rule `fin5` from `ringF` gathers.** -/
theorem fin_gathers (a : RingProgram) (ha : a.move = fin5.move) (hk : 2 ≤ a.robots)
    (e : Execution Models.axes_ring_rr ringF a) : Gathers e.pos := by
  obtain ⟨-, π, hπ⟩ := e.sched
  have hk0 : 0 < a.robots := by omega
  -- the positions, read in `ZMod 5`
  let P : ℕ → Fin a.robots → ZMod 5 := fun t j => e.pos t j
  have hP0 : ∀ j, P 0 j = startF a.robots j := fun j => congrFun e.start j
  have hidle : ∀ t j, j ∉ e.active t → P (t + 1) j = P t j := fun t j hj => e.step_idle t j hj
  have hstep : ∀ t j, j ∈ e.active t → (∀ l, P t l = -1 ∨ P t l = 0 ∨ P t l = 1) →
      P (t + 1) j = P t j + sign (e.orient t j) *
        (fin5.move 5 (flagView (decide (∃ l, P t l = -1)) (decide (∃ l, P t l = 0))
          (decide (∃ l, P t l = 1)) (P t j) (e.orient t j))).delta := by
    intro t j hj hloc
    have h1 : P (t + 1) j = P t j + sign (e.orient t j) *
        (a.move 5 (view .none (P t) (P t j) (e.orient t j))).delta := e.step_active t j hj
    rw [h1, ha, view_flags (P t) hloc]
  set τ : Fin a.robots → ℕ := fun j => (π.symm j).val with hτdef
  have hτ : ∀ j, e.active (τ j) = {j} := fun j => by
    rw [hπ (τ j) (π.symm j) (Nat.mod_eq_of_lt (π.symm j).isLt), Equiv.apply_symm_apply]
  have hact : ∀ t j, t < a.robots → j ∈ e.active t → t = τ j := fun t j ht hj => by
    have := hπ t ⟨t, ht⟩ (Nat.mod_eq_of_lt ht)
    rw [this, Set.mem_singleton_iff] at hj
    subst hj; show t = (π.symm (π ⟨t, ht⟩)).val; rw [Equiv.symm_apply_apply]
  have hs1 : ∀ j : Fin a.robots, startF a.robots j = -1 ∨ startF a.robots j = 1 := fun j => by
    unfold startF; split_ifs <;> simp
  -- the first epoch
  have inv : ∀ t, t ≤ a.robots → ∀ j, P t j = if τ j < t then 0 else startF a.robots j := by
    intro t ht
    induction t with
    | zero => intro j; rw [hP0, if_neg (by omega)]
    | succ t ih =>
      have ih' := ih (by omega)
      have hloc : ∀ l, P t l = -1 ∨ P t l = 0 ∨ P t l = 1 := fun l => by
        rw [ih' l]; split_ifs
        · right; left; rfl
        · rcases hs1 l with h | h <;> simp [h]
      intro j
      by_cases hj : j ∈ e.active t
      · have htj := hact t j (by omega) hj
        rw [hstep t j hj hloc, if_pos (by omega)]
        have hpj : P t j = startF a.robots j := by rw [ih' j, if_neg (by omega)]
        apply fin_dest
        · rw [hpj]; exact hs1 j
        · intro h; exact decide_eq_true ⟨j, h⟩
        · intro h; exact decide_eq_true ⟨j, h⟩
        · by_cases h0 : t = 0
          · subst h0
            right
            by_cases hj0 : j.val = 0
            · right
              refine ⟨by rw [hpj]; simp [startF, hj0], decide_eq_true ⟨⟨1, by omega⟩, ?_⟩⟩
              rw [ih' ⟨1, by omega⟩, if_neg (by omega)]; simp [startF]
            · left
              refine ⟨by rw [hpj]; simp [startF, hj0], decide_eq_true ⟨⟨0, by omega⟩, ?_⟩⟩
              rw [ih' ⟨0, by omega⟩, if_neg (by omega)]; simp [startF]
          · left
            refine decide_eq_true ⟨π ⟨t - 1, by omega⟩, ?_⟩
            rw [ih' _, if_pos]
            show (π.symm (π ⟨t - 1, by omega⟩)).val < t
            rw [Equiv.symm_apply_apply]; show t - 1 < t; omega
      · rw [hidle t j hj, ih' j]
        have : τ j ≠ t := fun h => hj (by rw [← h, hτ j]; rfl)
        by_cases h1 : τ j < t
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  -- after the first epoch, everybody is on `0` for good
  have hall : ∀ t, a.robots ≤ t → ∀ j, P t j = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro j; rw [inv a.robots le_rfl j, if_pos (π.symm j).isLt]
    | succ t _ ih =>
      intro j
      by_cases hj : j ∈ e.active t
      · have hloc : ∀ l, P t l = -1 ∨ P t l = 0 ∨ P t l = 1 := fun l => by
          rw [ih l]; right; left; rfl
        rw [hstep t j hj hloc]
        have h1 : decide (∃ l, P t l = -1) = false :=
          decide_eq_false fun ⟨l, hl⟩ => by rw [ih l] at hl; exact absurd hl (by decide)
        have h2 : decide (∃ l, P t l = 0) = true := decide_eq_true ⟨j, ih j⟩
        have h3 : decide (∃ l, P t l = 1) = false :=
          decide_eq_false fun ⟨l, hl⟩ => by rw [ih l] at hl; exact absurd hl (by decide)
        rw [h1, h2, h3, ih j]
        exact fin_stay _
      · rw [hidle t j hj, ih j]
  exact ⟨a.robots, 0, fun t ht j => hall t ht j⟩

/-- **Non-vacuity of `lb_Navarra2025Oblivious_ring_rr_0`**: for every team `k ≥ 2`, the rule
`fin5` gathers an admitted (non-gathered) start of that team under every round-robin order. -/
theorem ring_rr_met (k : ℕ) (hk : 2 ≤ k) :
    QuestionOnT.Met Models.model_ring_rr (fun _ => True) (Bound.exact k) := by
  have hng : ¬ Gathered (startF k) := fun hg => by
    have := hg ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [startF] at this
    exact absurd this (by decide)
  exact ⟨fin5, 0, ⟨ringF, k, by omega⟩, ⟨⟨⟨rfl, trivial⟩, hng⟩, rfl⟩, trivial,
    ⟨⟨rfl, trivial, fun e => fin_gathers (fin5.run k) rfl hk e⟩, hng⟩⟩

#print axioms ring_rr_met

/-! ## 6. The non-vacuity witness of the row per start (hub task 268)

The row `obligation_lb_Navarra2025Oblivious_ring_rr_0` is per start on `Models.unsolvableStart_ring_rr`
since the joint 2b of Lean 7f88876d5.  Its proof (from the pieces in `RingRRUC/`) is in
`RingRRPerStart.lean`; here only its class witness, which needs none of them. -/

/-- **The non-vacuity obligation of the row** (the statement of
`Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_0_at_model_inhabited`):
four robots on two adjacent nodes of the 4-ring (`start4 4`), admitted for every rule. -/
theorem lb_ring_rr_0_class_admitted :
    ∃ alg : Models.model_ring_rr.Algo, ∃ w : Models.model_ring_rr.World,
      Models.model_ring_rr.admits alg w ∧ (Models.unsolvableStart_ring_rr) w := by
  refine ⟨⟨fun _ _ => .stay⟩, ⟨ring4, 4, by norm_num⟩, ⟨⟨rfl, trivial⟩, ?_⟩,
    Or.inl ⟨show 3 ≤ 4 by norm_num, 0, fun j => ?_⟩⟩
  · show ¬ Gathered (start4 4)
    rintro hg
    have := hg ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [start4, par] at this
    exact absurd this (by decide : ((0 : ZMod 4) ≠ 1))
  · show par j.val = 0 ∨ par j.val = 0 + 1
    rw [zero_add]
    exact par_cases _

#print axioms lb_ring_rr_0_class_admitted

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRR
