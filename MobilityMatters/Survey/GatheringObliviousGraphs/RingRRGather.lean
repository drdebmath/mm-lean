module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Proofs

@[expose] public section

/-!
# GATHERRING on rings under round robin, part 1: the finalization (12 Nov 2026)

[Navarra2025Oblivious] tasks T5–T8, on every ring of `n ≥ 5` nodes, for every team, every
round-robin order and every orientation, from **any** round `t0`: if at `t0` every robot is on
one of the two neighbours `g − 1`, `g + 1` of an empty node `g`, and both are occupied, then from
round `t0 + k` on every robot is on `g` (`final_gathers`).

The rule is any rule that answers as GATHERRING at the views of this stage (`FinalRule`): a robot
on `g ∓ 1` sees its own node, possibly `g` at distance `1` and possibly `g ± 1` at distance `2`,
all on one side (`W`); it steps toward that side (task T5: toward the other occupied node across
the hole of size 1; T6: the end of three consecutive occupied nodes steps to the middle; T7:
toward the occupied neighbour); alone it stays (T8).

The argument: round robin activates every robot exactly once in the `k` rounds from `t0`
(`τ`, `tau_spec`, `tau_unique`).  Until a robot is activated it stays on `g ∓ 1`; when it is
activated, `g` is occupied (by the robot of the previous round) or, in round `t0`, the other
neighbour is; so it steps onto `g` (`final_step`).  After the `k` rounds everybody is on `g`, and
a robot alone with the others on its node stays.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
  (count_eq_zero_iff cap_none_eq two_ne_zero_of_three_le)

/-! ## 1. The views of the final stage -/

/-- The view of a robot whose own node is occupied, the node at distance `1` in direction `s`
if `b`, and the node at distance `2` in direction `s` if `c`; nothing else. -/
def W {n : ℕ} (s b c : Bool) : ZMod n → ℕ := fun z =>
  if z = 0 ∨ (z = sign s ∧ b = true) ∨ (z = 2 * sign s ∧ c = true) then 1 else 0

/-- The step toward direction `s`. -/
def toward (s : Bool) : Move := if s then .fwd else .bwd

/-- The displacement of the move `toward s`, read in `ZMod n`, is `sign s`: `fwd` gives `+1` for `s = true` and `bwd` gives `-1` for `s = false`. Holds for every ring size `n`. -/
theorem toward_delta {n : ℕ} (s : Bool) : ((toward s).delta : ZMod n) = sign s := by
  cases s <;> rfl

/-- **The rule answers as GATHERRING at the final stage.** -/
def FinalRule {n : ℕ} (mv : (ZMod n → ℕ) → Move) : Prop :=
  (∀ s b c : Bool, (b = true ∨ c = true) → mv (W s b c) = toward s) ∧
    ∀ s : Bool, mv (W s false false) = .stay

/-- Cancelling the orientation sign across an equation: for every orientation `o` and `z y : ZMod n`, `sign o * z = y` holds iff `z = sign o * y`, because `sign o * sign o = 1`. -/
theorem sign_mul_eq {n : ℕ} (o : Bool) (z y : ZMod n) : sign o * z = y ↔ z = sign o * y := by
  constructor
  · intro h; rw [← h, ← mul_assoc, sign_mul_self, one_mul]
  · intro h; rw [h, ← mul_assoc, sign_mul_self, one_mul]

/-- **The view on three consecutive nodes.**  Every robot on `g − 1`, `g`, `g + 1`; the robot
on `g − 1` with orientation `o` sees `W o [g occupied] [g + 1 occupied]`. -/
theorem view_left {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n)
    (hc : ∀ l, c l = g - 1 ∨ c l = g ∨ c l = g + 1) (o : Bool) (hp : ∃ l, c l = g - 1) :
    view .none c (g - 1) o =
      W o (decide (∃ l, c l = g)) (decide (∃ l, c l = g + 1)) := by
  funext z
  simp only [view, cap_none_eq, count_eq_zero_iff, W]
  have e0 : g - 1 + sign o * z = g - 1 ↔ z = 0 := by
    rw [add_eq_left, sign_mul_eq, mul_zero]
  have e1 : g - 1 + sign o * z = g ↔ z = sign o := by
    constructor
    · intro h
      have h' : sign o * z = 1 := by linear_combination h
      rw [(sign_mul_eq o z 1).1 h', mul_one]
    · intro h; rw [h, sign_mul_self]; ring
  have e2 : g - 1 + sign o * z = g + 1 ↔ z = 2 * sign o := by
    constructor
    · intro h
      have h' : sign o * z = 2 := by linear_combination h
      rw [(sign_mul_eq o z 2).1 h', mul_comm]
    · intro h; rw [h, mul_left_comm, sign_mul_self]; ring
  by_cases h : ∃ l, c l = g - 1 + sign o * z
  · obtain ⟨l, hl⟩ := h
    rw [if_neg (fun h' => h' l hl), if_pos]
    rcases hc l with h' | h' | h' <;> rw [h'] at hl
    · left; exact e0.1 hl.symm
    · right; left; exact ⟨e1.1 hl.symm, decide_eq_true ⟨l, h'⟩⟩
    · right; right; exact ⟨e2.1 hl.symm, decide_eq_true ⟨l, h'⟩⟩
  · push Not at h
    rw [if_pos h, if_neg]
    rintro (hz | ⟨hz, hb⟩ | ⟨hz, hb⟩)
    · obtain ⟨l, hl⟩ := hp; exact h l (hl.trans (e0.2 hz).symm)
    · obtain ⟨l, hl⟩ := of_decide_eq_true hb; exact h l (hl.trans (e1.2 hz).symm)
    · obtain ⟨l, hl⟩ := of_decide_eq_true hb; exact h l (hl.trans (e2.2 hz).symm)

/-- **The mirror view**: the robot on `g + 1` with orientation `o` sees
`W (!o) [g occupied] [g − 1 occupied]`. -/
theorem view_right {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n)
    (hc : ∀ l, c l = g - 1 ∨ c l = g ∨ c l = g + 1) (o : Bool) (hp : ∃ l, c l = g + 1) :
    view .none c (g + 1) o =
      W (!o) (decide (∃ l, c l = g)) (decide (∃ l, c l = g - 1)) := by
  funext z
  simp only [view, cap_none_eq, count_eq_zero_iff, W]
  have hs : (sign (!o) : ZMod n) = - sign o := sign_not o
  have e0 : g + 1 + sign o * z = g + 1 ↔ z = 0 := by
    rw [add_eq_left, sign_mul_eq, mul_zero]
  have e1 : g + 1 + sign o * z = g ↔ z = sign (!o) := by
    rw [hs]
    constructor
    · intro h
      have h' : sign o * z = -1 := by linear_combination h
      rw [(sign_mul_eq o z (-1)).1 h', mul_neg_one]
    · intro h; rw [h, mul_neg, sign_mul_self]; ring
  have e2 : g + 1 + sign o * z = g - 1 ↔ z = 2 * sign (!o) := by
    rw [hs]
    constructor
    · intro h
      have h' : sign o * z = -2 := by linear_combination h
      rw [(sign_mul_eq o z (-2)).1 h']; ring
    · intro h
      have := sign_mul_self (n := n) o
      rw [h]; linear_combination (-2 : ZMod n) * this
  by_cases h : ∃ l, c l = g + 1 + sign o * z
  · obtain ⟨l, hl⟩ := h
    rw [if_neg (fun h' => h' l hl), if_pos]
    rcases hc l with h' | h' | h' <;> rw [h'] at hl
    · right; right; exact ⟨e2.1 hl.symm, decide_eq_true ⟨l, h'⟩⟩
    · right; left; exact ⟨e1.1 hl.symm, decide_eq_true ⟨l, h'⟩⟩
    · left; exact e0.1 hl.symm
  · push Not at h
    rw [if_pos h, if_neg]
    rintro (hz | ⟨hz, hb⟩ | ⟨hz, hb⟩)
    · obtain ⟨l, hl⟩ := hp; exact h l (hl.trans (e0.2 hz).symm)
    · obtain ⟨l, hl⟩ := of_decide_eq_true hb; exact h l (hl.trans (e1.2 hz).symm)
    · obtain ⟨l, hl⟩ := of_decide_eq_true hb; exact h l (hl.trans (e2.2 hz).symm)

/-- **The final step**: a robot on `g ∓ 1` activated when `g` or the other neighbour is
occupied (and every robot is on `g − 1`, `g`, `g + 1`) steps onto `g`. -/
theorem final_step {n k : ℕ} (hn : 3 ≤ n) (mv : (ZMod n → ℕ) → Move) (hr : FinalRule mv)
    (c : Fin k → ZMod n) (g : ZMod n) (hc : ∀ l, c l = g - 1 ∨ c l = g ∨ c l = g + 1)
    (j : Fin k) (o : Bool) (hj : c j = g - 1 ∨ c j = g + 1)
    (hocc : (∃ l, c l = g) ∨ (c j = g - 1 ∧ ∃ l, c l = g + 1) ∨ (c j = g + 1 ∧ ∃ l, c l = g - 1)) :
    c j + sign o * (mv (view .none c (c j) o)).delta = g := by
  rcases hj with hj | hj
  · rw [hj, view_left c g hc o ⟨j, hj⟩, hr.1 o _ _ ?_, toward_delta, sign_mul_self]
    · ring
    · rcases hocc with h | ⟨-, h⟩ | ⟨h, -⟩
      · left; exact decide_eq_true h
      · right; exact decide_eq_true h
      · exfalso; rw [hj] at h
        have : (2 : ZMod n) = 0 := by linear_combination -h
        exact two_ne_zero_of_three_le hn this
  · rw [hj, view_right c g hc o ⟨j, hj⟩, hr.1 (!o) _ _ ?_, toward_delta, sign_not, mul_neg,
      sign_mul_self]
    · ring
    · rcases hocc with h | ⟨h, -⟩ | ⟨-, h⟩
      · left; exact decide_eq_true h
      · exfalso; rw [hj] at h
        have : (2 : ZMod n) = 0 := by linear_combination h
        exact two_ne_zero_of_three_le hn this
      · right; exact decide_eq_true h

/-- A robot alone with all the others on its node sees `W o false false`. -/
theorem view_alone {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n) (hc : ∀ l, c l = g) (j : Fin k)
    (o : Bool) : view .none c g o = W o false false := by
  funext z
  simp only [view, cap_none_eq, count_eq_zero_iff, W, Bool.false_eq_true, and_false, or_false]
  by_cases hz : z = 0
  · rw [if_neg (fun h => h j (by rw [hc j, hz, mul_zero, add_zero])), if_pos hz]
  · rw [if_pos (fun l hl => hz ?_), if_neg hz]
    rw [hc l] at hl
    have : sign o * z = 0 := by linear_combination -hl
    rw [(sign_mul_eq o z 0).1 this, mul_zero]

/-! ## 2. Round robin: every robot exactly once in `k` consecutive rounds -/

/-- Two rounds `s`, `s'` in the same window of `k > 0` consecutive rounds from `t0` (that is `t0 ≤ s < t0 + k`) that leave the same remainder modulo `k` are equal. So round robin activates a given position at most once per window. -/
theorem window_unique {k s s' t0 : ℕ} (hk : 0 < k) (h1 : t0 ≤ s) (h2 : s < t0 + k) (h3 : t0 ≤ s')
    (h4 : s' < t0 + k) (h : s % k = s' % k) : s = s' := by
  have e1 := Nat.div_add_mod s k
  have e2 := Nat.div_add_mod s' k
  rcases lt_trichotomy (s / k) (s' / k) with hq | hq | hq
  · have := Nat.mul_le_mul_left k (show s / k + 1 ≤ s' / k by omega)
    rw [mul_add, mul_one] at this; omega
  · rw [← e1, ← e2, hq, h]
  · have := Nat.mul_le_mul_left k (show s' / k + 1 ≤ s / k by omega)
    rw [mul_add, mul_one] at this; omega

/-- For `v < k`, the round `t0 + (v + k - t0 % k) % k` has remainder `v` modulo `k`. It is the round of the window starting at `t0` in which the round-robin slot `v` is activated. -/
theorem window_hit {k t0 v : ℕ} (hv : v < k) :
    (t0 + (v + k - t0 % k) % k) % k = v := by
  have hk : 0 < k := by omega
  have hr := Nat.mod_lt t0 hk
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show t0 % k + (v + k - t0 % k) = v + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-! ## 3. The finalization -/

/-- **[Navarra2025Oblivious] tasks T5–T8**, from any round `t0`: with every robot on `g − 1` or
`g + 1`, both occupied, a rule that answers as GATHERRING at the final stage puts every robot on
`g` from round `t0 + k` on, under every round-robin order and every orientation. -/
theorem final_gathers {axes : GatherAxes} {w : RingInstance} {a : RingProgram}
    (e : Execution axes w a) (hm : axes.multiplicity = .none) (hRR : RoundRobin e.active)
    (hr : FinalRule (a.move w.n)) (t0 : ℕ) (g : ZMod w.n)
    (hloc : ∀ j, e.pos t0 j = g - 1 ∨ e.pos t0 j = g + 1)
    (hl : ∃ j, e.pos t0 j = g - 1) (hrr : ∃ j, e.pos t0 j = g + 1) :
    ∀ t, t0 + a.robots ≤ t → ∀ j, e.pos t j = g := by
  have hk : 0 < a.robots := by obtain ⟨j, -⟩ := hl; exact Fin.pos j
  set k := a.robots with hkdef
  obtain ⟨π, hπ⟩ := hRR
  have hn : 3 ≤ w.n := w.three_le
  -- the round of robot `j` in the window
  let τ : Fin k → ℕ := fun j => t0 + ((π.symm j).val + k - t0 % k) % k
  have hτ_lo : ∀ j, t0 ≤ τ j := fun j => Nat.le_add_right _ _
  have hτ_hi : ∀ j, τ j < t0 + k := fun j => by
    have := Nat.mod_lt ((π.symm j).val + k - t0 % k) hk
    show t0 + _ < t0 + k; omega
  have hτ_act : ∀ j, e.active (τ j) = {j} := fun j => by
    rw [hπ (τ j) (π.symm j) (window_hit (π.symm j).isLt), Equiv.apply_symm_apply]
  have hτ_uniq : ∀ t j, t0 ≤ t → t < t0 + k → j ∈ e.active t → t = τ j := fun t j h1 h2 hj => by
    rw [hπ t ⟨t % k, Nat.mod_lt _ hk⟩ rfl, Set.mem_singleton_iff] at hj
    have hv : (π.symm j).val = t % k := by rw [hj, Equiv.symm_apply_apply]
    apply window_unique hk h1 h2 (hτ_lo j) (hτ_hi j)
    rw [show τ j % k = (π.symm j).val from window_hit (π.symm j).isLt, hv]
  have hstep : ∀ t j, j ∈ e.active t → e.pos (t + 1) j =
      e.pos t j + sign (e.orient t j) * (a.move w.n (view .none (e.pos t) (e.pos t j)
        (e.orient t j))).delta := fun t j hj => by
    have := e.step_active t j hj
    unfold dest at this; rw [hm] at this; exact this
  -- the window
  have inv : ∀ t, t0 ≤ t → t ≤ t0 + k → ∀ j, e.pos t j = if τ j < t then g else e.pos t0 j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _ j; rw [if_neg (by have := hτ_lo j; omega)]
    | succ t ht0 ih =>
      intro htk
      have ih' := ih (by omega)
      have hc : ∀ l, e.pos t l = g - 1 ∨ e.pos t l = g ∨ e.pos t l = g + 1 := fun l => by
        rw [ih' l]; split_ifs
        · right; left; rfl
        · rcases hloc l with h | h
          · left; exact h
          · right; right; exact h
      intro j
      by_cases hj : j ∈ e.active t
      · have htj := hτ_uniq t j ht0 (by omega) hj
        have hpj : e.pos t j = e.pos t0 j := by rw [ih' j, if_neg (by omega)]
        rw [hstep t j hj, if_pos (by omega)]
        apply final_step hn _ hr _ g hc j _ (by rw [hpj]; exact hloc j)
        by_cases h0 : t = t0
        · subst h0
          rcases hloc j with h | h
          · right; left; exact ⟨hpj.trans h, hrr⟩
          · right; right; exact ⟨hpj.trans h, hl⟩
        · left
          have hprev : π ⟨(t - 1) % k, Nat.mod_lt _ hk⟩ ∈ e.active (t - 1) := by
            rw [hπ (t - 1) ⟨(t - 1) % k, Nat.mod_lt _ hk⟩ rfl]; rfl
          have := hτ_uniq (t - 1) _ (by omega) (by omega) hprev
          refine ⟨π ⟨(t - 1) % k, Nat.mod_lt _ hk⟩, ?_⟩
          rw [ih' _, if_pos (by omega)]
      · rw [e.step_idle t j hj, ih' j]
        have : τ j ≠ t := fun h => hj (by rw [← h, hτ_act j]; rfl)
        by_cases h1 : τ j < t
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  -- after the window
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro j; rw [inv (t0 + k) (by omega) le_rfl j, if_pos (hτ_hi j)]
  | succ t _ ih =>
    intro j
    by_cases hj : j ∈ e.active t
    · rw [hstep t j hj, ih j, view_alone (e.pos t) g ih j, hr.2]
      simp [Move.delta]
    · rw [e.step_idle t j hj, ih j]

#print axioms final_gathers

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather
