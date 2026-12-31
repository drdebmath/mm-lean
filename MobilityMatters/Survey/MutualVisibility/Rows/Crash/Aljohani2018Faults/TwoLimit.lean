module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoCorner
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Mutual visibility, variant `crash`: at most one `Off` robot in the end, repaired program (O7)

Hub task #6943, obligation O7 of the design #6921.  This is about **our own repaired program**
`alProgramTwo` and **our own invariant** `Inv` (`ProgramTwo.lean`), not about the program printed in
[Aljohani2018Faults].  The shrink step is our version of Alg. 2 l. 14-18 (p. 40); the paper's own
termination argument is not used.  No survey row is booked.

**The argument.**  Suppose that two robots stay `Off`.  From round `T` on the `Off` robots stand
still.
* A robot that is not `Off` and acts is afterwards not in line with some two `Off` robots: it is
  `Green` (clause `clear` of `Inv`), or it made a shrink step, which avoids the lines through the
  `Off` robots it sees.  This is then kept, the robot sees two `Off` robots at every later action, and
  from some round `T₂` on every move is a shrink step, by a part in `[1/4, 1/2]`.
* A corner that acts only finitely often, or that is `Off`, is the crashed one, so there is at most
  one.
* A hull neighbour of a moving corner is a corner: an `Off` robot on the hull edge would become a
  corner in this round.
* Three corners keep their orientation: if every corner goes only a part `τ` of its move, it is still
  a strict corner, so the three are never on a line for `0 <= τ <= 1`.  So the cycle of the corners
  is constant.
* In each coordinate the sum of the squared differences along the cycle drops in a round by at least
  four times the sum of the squared moves, whatever robots act together.  So the moves tend to zero.
  At an accumulation point every corner but at most one is in the middle of its neighbours: near the
  point, balanced robots do not increase the largest distance to it, and a robot out of balance would
  make a long move.  This needs no bound on the delays between the actions of a robot.
* On a cycle with at most one exception this makes all corners equal.  So the hull becomes
  arbitrarily small, against two `Off` robots at a fixed distance.

| source | Lean name | status |
|---|---|---|
| the energy drops in a round (ours) | `TwoLimit.energy_step` | PROVED (hypotheses: each value stays or moves by a part in `[0, 1/2]` towards the mean of its two neighbours) |
| repeated averaging with unbounded delays (ours) | `TwoLimit.averaging` | PROVED (hypotheses: the edges `hA`, `hB`, the moves `hx`, fairness `hf`) |
| three corners keep their orientation (ours) | `TwoLimit.ori_keeps` | PROVED (hypotheses: `Inv c`, three distinct corners, moves `Mv`) |
| the corners form one cycle (ours) | `TwoLimit.connected` | PROVED (hypotheses: a set closed under `Edge`, a member, a corner) |
| hull neighbours of a moving corner are corners (ours) | `TwoLimit.nb_corner` | PROVED (hypotheses: `Inv c`, corners make moves `Mv`, the others stay, no new corner) |
| the shrink step (ours; after Alg. 2 l. 14-18, p. 40) | `TwoLimit.act_shrink` | PROVED (hypotheses: `Inv c`, not `Off`, two seen `Off` robots, no `ClsMove`) |
| O7 of #6921, our program and invariant | `limit_stmt : LimitStmt` | PROVED (no hypothesis besides those in `LimitStmt`: from `T` on `Inv`, constant `Off` set, constant corners, no `ClsMove`; no other obligation of #6921 is assumed) |
| Theorem 1.1, p. 33 (the survey row) | — | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

namespace TwoLimit

open TwoCorner Filter

/-! ## Averaging on a cycle, one coordinate -/

section Average

variable {n : ℕ}

/-- The sum of the squared differences over the edges `E`. -/
noncomputable def energy (E : Fin n → Fin n → Prop) (x : Fin n → ℝ) : ℝ :=
  open Classical in ∑ i, ∑ a, if E i a then (x i - x a) ^ 2 else 0

theorem energy_nonneg (E : Fin n → Fin n → Prop) (x : Fin n → ℝ) : 0 ≤ energy E x := by
  unfold energy
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- **One round lowers the energy** by four times the squared moves, whatever robots move together:
each moves by a part of at most `1/2` towards the middle of its two neighbours. -/
theorem energy_step {E : Fin n → Fin n → Prop} {x x' : Fin n → ℝ}
    (h : ∀ i, x' i = x i ∨ ∃ a b s, E i a ∧ E b i ∧ (∀ a', E i a' → a' = a) ∧
      (∀ b', E b' i → b' = b) ∧ 0 ≤ s ∧ s ≤ 1 / 2 ∧
      x' i = x i + s * ((x a + x b) / 2 - x i)) :
    energy E x' + 4 * ∑ i, (x' i - x i) ^ 2 ≤ energy E x := by
  classical
  have h1 : energy E x' ≤ energy E x +
      ((∑ i, ∑ a, if E i a then 2 * (x i - x a) * (x' i - x i) + 2 * (x' i - x i) ^ 2 else 0) +
      ∑ i, ∑ a, if E i a then 2 * (x a - x i) * (x' a - x a) + 2 * (x' a - x a) ^ 2 else 0) := by
    unfold energy
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · nlinarith [sq_nonneg ((x' i - x i) + (x' a - x a))]
    · simp
  rw [Finset.sum_comm (f := fun i a => if E i a then
    2 * (x a - x i) * (x' a - x a) + 2 * (x' a - x a) ^ 2 else 0), ← Finset.sum_add_distrib] at h1
  have h2 : ∑ i, ((∑ a, if E i a then 2 * (x i - x a) * (x' i - x i) + 2 * (x' i - x i) ^ 2 else 0) +
      ∑ a, if E a i then 2 * (x i - x a) * (x' i - x i) + 2 * (x' i - x i) ^ 2 else 0) ≤
      ∑ i, -(4 * (x' i - x i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases h i with h0 | ⟨a, b, s, ha, hb, ha', hb', hs0, hs, he⟩
    · simp [h0]
    · rw [Finset.sum_eq_single a (fun c _ hc => ite_eq_right fun e => hc (ha' c e)) (by simp),
        Finset.sum_eq_single b (fun c _ hc => ite_eq_right fun e => hc (hb' c e)) (by simp),
        ite_eq_left ha, ite_eq_left hb, he]
      have hs' : 0 ≤ s * (1 - 2 * s) := mul_nonneg hs0 (by linarith)
      nlinarith [mul_nonneg hs' (sq_nonneg ((x a + x b) / 2 - x i))]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
  linarith

/-- **The limit of repeated averaging.**  Every robot of `M` moves again and again, by a part in
`[1/4, 1/2]` towards the middle of its neighbours `A i` and `B i`, the others stand still; any set
moves in a round and the delays are not bounded.  Then the run comes arbitrarily close to a
configuration in which every robot of `M` is in the middle of its neighbours. -/
theorem averaging {E : Fin n → Fin n → Prop} {M : Set (Fin n)} {A B : Fin n → Fin n}
    (hA : ∀ i ∈ M, E i (A i) ∧ ∀ a, E i a → a = A i) (hB : ∀ i ∈ M, E (B i) i ∧ ∀ b, E b i → b = B i)
    {x : ℕ → Fin n → ℝ}
    (hx : ∀ t i, x (t + 1) i = x t i ∨ (i ∈ M ∧ ∃ s, 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧
      x (t + 1) i = x t i + s * ((x t (A i) + x t (B i)) / 2 - x t i)))
    (hf : ∀ i ∈ M, ∀ t, ∃ t' ≥ t, ∃ s, 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧
      x (t' + 1) i = x t' i + s * ((x t' (A i) + x t' (B i)) / 2 - x t' i)) :
    ∃ y : Fin n → ℝ, (∀ i ∈ M, y i = (y (A i) + y (B i)) / 2) ∧
      ∀ ε > 0, ∃ t, ∀ i, |x t i - y i| ≤ ε := by
  classical
  -- an average stays in an interval around a balanced point
  have avg : ∀ {s e a b ε : ℝ}, 1 / 4 ≤ s → s ≤ 1 / 2 → |e| ≤ ε → |a| ≤ ε → |b| ≤ ε →
      |e + s * ((a + b) / 2 - e)| ≤ ε := by
    intro s e a b ε h1 h2 he ha hb
    rw [abs_le] at *
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ ε - a by linarith),
      mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ ε - b by linarith),
      mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ ε + a by linarith),
      mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ ε + b by linarith),
      mul_nonneg (show 0 ≤ 1 - s by linarith) (show 0 ≤ ε - e by linarith),
      mul_nonneg (show 0 ≤ 1 - s by linarith) (show 0 ≤ ε + e by linarith)]
  -- the run is bounded
  obtain ⟨K, hK⟩ : ∃ K, ∀ t i, |x t i| ≤ K := by
    refine ⟨∑ i, |x 0 i|, fun t => ?_⟩
    induction t with
    | zero =>
      intro i
      exact Finset.single_le_sum (f := fun i => |x 0 i|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    | succ t ih =>
      intro i
      rcases hx t i with h | ⟨-, s, h1, h2, h⟩
      · rw [h]; exact ih i
      · rw [h]; exact avg h1 h2 (ih _) (ih _) (ih _)
  -- the moves tend to zero
  have hdrop : ∀ t, energy E (x (t + 1)) + 4 * ∑ i, (x (t + 1) i - x t i) ^ 2 ≤ energy E (x t) := by
    intro t
    refine energy_step fun i => ?_
    rcases hx t i with h | ⟨hi, s, h1, h2, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨A i, B i, s, (hA i hi).1, (hB i hi).1, (hA i hi).2, (hB i hi).2,
        by linarith, h2, h⟩
  have hanti : Antitone fun t => energy E (x t) := antitone_nat_of_succ_le fun t => by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x (t + 1) i - x t i)
    linarith [hdrop t]
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨t, rfl⟩; exact energy_nonneg E _⟩
  have hdiff := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hdiff
  have hsmall : ∀ η > 0, ∃ T, ∀ t ≥ T, ∀ i, |x (t + 1) i - x t i| < η := by
    intro η hη
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hdiff.eventually (gt_mem_nhds (show (0:ℝ) < η ^ 2 by positivity)))
    refine ⟨T, fun t ht i => abs_lt_of_sq_lt_sq ?_ hη.le⟩
    have h1 : energy E (x t) - energy E (x (t + 1)) < η ^ 2 := hT t ht
    have h2 := Finset.single_le_sum (f := fun i => (x (t + 1) i - x t i) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 := sq_nonneg (x (t + 1) i - x t i)
    linarith [hdrop t]
  -- an accumulation point
  obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin n => -K)
    (fun _ => K))).tendsto_subseq (x := x) fun t =>
      ⟨fun i => (abs_le.1 (hK t i)).1, fun i => (abs_le.1 (hK t i)).2⟩
  have hclose : ∀ ε > 0, ∀ T, ∃ t ≥ T, ∀ i, |x t i - y i| ≤ ε := by
    intro ε hε T
    have h1 : ∀ᶠ m in atTop, ∀ i, |x (φ m) i - y i| ≤ ε := by
      rw [eventually_all]
      intro i
      have h2 := (tendsto_pi_nhds.1 hy i).eventually (Metric.closedBall_mem_nhds (y i) hε)
      filter_upwards [h2] with m hm
      have hm' : dist (x (φ m) i) (y i) ≤ ε := hm
      rwa [Real.dist_eq] at hm'
    obtain ⟨m, hm, hmT⟩ := (h1.and (hφ.tendsto_atTop.eventually_ge_atTop T)).exists
    exact ⟨φ m, hmT, hm⟩
  refine ⟨y, ?_, fun ε hε => (hclose ε hε 0).imp fun t h => h.2⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨i₀, hi₀, hne₀⟩ := hbad
  -- the least fault of balance
  obtain ⟨i₁, hi₁, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => i ∈ M ∧ y i ≠ (y (A i) + y (B i)) / 2)
    (fun i => |(y (A i) + y (B i)) / 2 - y i|) ⟨i₀, by simp [hi₀, hne₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hmin
  set η := |(y (A i₁) + y (B i₁)) / 2 - y i₁| with hη
  have hη0 : 0 < η := abs_pos.2 (sub_ne_zero.2 (Ne.symm hi₁.2))
  obtain ⟨T, hT⟩ := hsmall (η / 8) (by positivity)
  obtain ⟨t₀, ht₀, hc₀⟩ := hclose (η / 8) (by positivity) T
  -- close to `y`, a robot out of balance would make a long move
  have hlong : ∀ t ≥ T, (∀ i, |x t i - y i| ≤ η / 8) → ∀ i ∈ M, y i ≠ (y (A i) + y (B i)) / 2 →
      ∀ s, 1 / 4 ≤ s → x (t + 1) i = x t i + s * ((x t (A i) + x t (B i)) / 2 - x t i) → False := by
    intro t ht hc i hi hne s hs he
    have h1 := hT t ht i
    have h2 := hmin i ⟨hi, hne⟩
    rw [he, add_sub_cancel_left, abs_mul, abs_of_pos (show 0 < s by linarith)] at h1
    have h3 : 3 / 4 * η ≤ |(x t (A i) + x t (B i)) / 2 - x t i| := by
      have e : (y (A i) + y (B i)) / 2 - y i = ((x t (A i) + x t (B i)) / 2 - x t i) -
          ((x t (A i) - y (A i)) / 2 + (x t (B i) - y (B i)) / 2 - (x t i - y i)) := by ring
      have a1 := abs_le.1 (hc i)
      have a2 := abs_le.1 (hc (A i))
      have a3 := abs_le.1 (hc (B i))
      have h4 : |(x t (A i) - y (A i)) / 2 + (x t (B i) - y (B i)) / 2 - (x t i - y i)| ≤ η / 4 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have h5 := abs_sub ((x t (A i) + x t (B i)) / 2 - x t i)
        ((x t (A i) - y (A i)) / 2 + (x t (B i) - y (B i)) / 2 - (x t i - y i))
      rw [← e] at h5
      linarith
    nlinarith
  have hstay : ∀ t ≥ t₀, ∀ i, |x t i - y i| ≤ η / 8 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hc₀
    | succ t h ih =>
      intro i
      rcases hx t i with h' | ⟨hi, s, h1, h2, h'⟩
      · rw [h']; exact ih i
      · by_cases hb : y i = (y (A i) + y (B i)) / 2
        · have := avg h1 h2 (ih i) (ih (A i)) (ih (B i))
          rw [h']
          convert this using 2
          linear_combination (-s) * hb
        · exact (hlong t (ht₀.trans h) ih i hi hb s h1 h').elim
  obtain ⟨t, ht, s, h1, -, h⟩ := hf i₁ hi₁.1 t₀
  exact hlong t (ht₀.trans ht) (hstay t ht) i₁ hi₁.1 hi₁.2 s h1 h

end Average

/-! ## The cycle of the corners -/

section Cycle

variable {k : ℕ} {c c' : Cfg k}

theorem crs_sub (u v w : P) : crs (v - u) (w - u) =
    (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) := by
  simp [crs]

theorem shrinkPt_apply (p a b : P) (s : ℝ) (r : Fin 2) :
    shrinkPt p a b s r = p r + s * ((a r + b r) / 2 - p r) := by
  simp only [shrinkPt, midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, invOf_eq_inv]
  ring

/-- A line has `v` and `w` strictly on one side of `u`. -/
def Str (u v w : P) : Prop := ∃ s t : ℝ, s * (v 0 - u 0) + t * (v 1 - u 1) < 0 ∧
  s * (w 0 - u 0) + t * (w 1 - u 1) < 0

/-- Three points, each strictly first in some direction, are not on a line. -/
theorem str_ne {u v w : P} (hu : Str u v w) (hv : Str v u w) (hw : Str w u v) :
    crs (v - u) (w - u) ≠ 0 := by
  intro h0
  obtain ⟨s, t, h1, h2⟩ := hu
  obtain ⟨ν, hν, he⟩ := parallel (s := s) (t := t) (u := v - u) (v := w - u)
    (by simpa using h1) (by simpa using h2) h0
  have e0 : w 0 - u 0 = ν * (v 0 - u 0) := by simpa using congrFun (congrArg (fun z : P => z.ofLp) he) 0
  have e1 : w 1 - u 1 = ν * (v 1 - u 1) := by simpa using congrFun (congrArg (fun z : P => z.ofLp) he) 1
  obtain ⟨s', t', h3, h4⟩ := hv
  obtain ⟨s₂, t₂, h5, h6⟩ := hw
  have hL : 0 < s' * (v 0 - u 0) + t' * (v 1 - u 1) := by linarith
  have h4' : (ν - 1) * (s' * (v 0 - u 0) + t' * (v 1 - u 1)) < 0 := by
    have : (ν - 1) * (s' * (v 0 - u 0) + t' * (v 1 - u 1)) =
        s' * (w 0 - v 0) + t' * (w 1 - v 1) := by linear_combination (-s') * e0 + (-t') * e1
    linarith
  have hν1 : ν < 1 := by
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (show 0 ≤ ν - 1 by linarith) hL.le]
  have h5' : 0 < ν * (s₂ * (v 0 - u 0) + t₂ * (v 1 - u 1)) := by
    have : ν * (s₂ * (v 0 - u 0) + t₂ * (v 1 - u 1)) =
        -(s₂ * (u 0 - w 0) + t₂ * (u 1 - w 1)) := by linear_combination (-s₂) * e0 + (-t₂) * e1
    linarith
  have hL2 : 0 < s₂ * (v 0 - u 0) + t₂ * (v 1 - u 1) := (mul_pos_iff_of_pos_left hν).1 h5'
  have h6' : (1 - ν) * (s₂ * (v 0 - u 0) + t₂ * (v 1 - u 1)) < 0 := by
    have : (1 - ν) * (s₂ * (v 0 - u 0) + t₂ * (v 1 - u 1)) =
        s₂ * (v 0 - w 0) + t₂ * (v 1 - w 1) := by linear_combination s₂ * e0 + t₂ * e1
    linarith
  linarith [mul_pos (show 0 < 1 - ν by linarith) hL2]

theorem corner_str {i j l : Fin k} (hi : Corner c i) (hj : j ≠ i) (hl : l ≠ i) :
    Str (pos c i) (pos c j) (pos c l) := by
  obtain ⟨s, t, h⟩ := corner_functional hi
  exact ⟨s, t, h j hj, h l hl⟩

/-- The orientation of the robots `i`, `j`, `l`. -/
noncomputable def ori (x : Config k) (i j l : Fin k) : ℝ := crs (x j - x i) (x l - x i)

theorem ori_cyc (x : Config k) (i j l : Fin k) : ori x i j l = ori x j l i := by
  unfold ori; rw [crs_sub, crs_sub]; ring

theorem ori_swap (x : Config k) (i j l : Fin k) : ori x i j l = -ori x i l j := by
  unfold ori; rw [crs_sub, crs_sub]; ring

theorem ori_ne {i j l : Fin k} (hi : Corner c i) (hj : Corner c j) (hl : Corner c l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : ori (pos c) i j l ≠ 0 :=
  str_ne (corner_str hi hij.symm hil.symm) (corner_str hj hij hjl.symm) (corner_str hl hil hjl)

/-- `q` is a point that the corner `i` reaches by a part of at most `1/2` towards the middle of its
hull neighbours. -/
def Mv (c : Cfg k) (i : Fin k) (q : P) : Prop :=
  ∃ a b s, Nb c i a b ∧ 0 ≤ s ∧ s ≤ 1 / 2 ∧ q = shrinkPt (pos c i) (pos c a) (pos c b) s

theorem mv_stay (h : Inv c) {i : Fin k} (hi : Corner c i) : Mv c i (pos c i) := by
  obtain ⟨a, b, -, -, n⟩ := exists_nb h hi
  exact ⟨a, b, 0, n, le_rfl, by norm_num, by simp [shrinkPt]⟩

/-- After such moves, also partial ones, a corner is still strictly first in a direction. -/
theorem mv_str (h : Inv c) {i j l : Fin k} (hj : Corner c j) (hl : Corner c l)
    (hij : j ≠ i) (hil : l ≠ i) {qi qj ql : P} (mi : Mv c i qi) (mj : Mv c j qj)
    (ml : Mv c l ql) : Str qi qj ql := by
  obtain ⟨a, b, s, n, hs0, hs1, rfl⟩ := mi
  have hD := n.area
  have key : ∀ j, Corner c j → j ≠ i → ∀ q, Mv c j q →
      crs (pos c a - pos c i) (pos c b - pos c i) / 2 <
        crs (q - pos c i) (pos c b - pos c i) + crs (pos c a - pos c i) (q - pos c i) := by
    rintro j hj hij _ ⟨m, l, u, n', hu0, hu1, rfl⟩
    have e : crs (shrinkPt (pos c j) (pos c m) (pos c l) u - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (shrinkPt (pos c j) (pos c m) (pos c l) u - pos c i) =
        (1 - u) * (crs (pos c j - pos c i) (pos c b - pos c i) +
          crs (pos c a - pos c i) (pos c j - pos c i)) +
        u / 2 * ((crs (pos c m - pos c i) (pos c b - pos c i) +
          crs (pos c a - pos c i) (pos c m - pos c i)) +
        (crs (pos c l - pos c i) (pos c b - pos c i) +
          crs (pos c a - pos c i) (pos c l - pos c i))) := by
      simp only [crs_sub, shrinkPt_apply]; ring
    rw [e]
    have hfar := n.corner_far hij hj
    have hpos : 0 < (crs (pos c m - pos c i) (pos c b - pos c i) +
          crs (pos c a - pos c i) (pos c m - pos c i)) +
        (crs (pos c l - pos c i) (pos c b - pos c i) +
          crs (pos c a - pos c i) (pos c l - pos c i)) := by
      have m0 := add_nonneg (n.right m) (n.left m)
      have l0 := add_nonneg (n.right l) (n.left l)
      by_cases hm : m = i
      · by_cases hl : l = i
        · have := n'.area
          rw [hm, hl] at this
          unfold crs at this
          linarith
        · linarith [n.sum_pos h hl]
      · linarith [n.sum_pos h hm]
    have k1 := mul_le_mul_of_nonneg_left hfar (show 0 ≤ 1 - u by linarith)
    rcases hu0.eq_or_lt with h0 | h0
    · subst h0; linarith
    · have k2 := mul_pos (half_pos h0) hpos
      have k3 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith) hD.le
      linarith
  have ei : crs (shrinkPt (pos c i) (pos c a) (pos c b) s - pos c i) (pos c b - pos c i) +
      crs (pos c a - pos c i) (shrinkPt (pos c i) (pos c a) (pos c b) s - pos c i) =
      s * crs (pos c a - pos c i) (pos c b - pos c i) := by
    simp only [crs_sub, shrinkPt_apply]; ring
  have hsD := mul_le_mul_of_nonneg_right hs1 hD.le
  have kj := key j hj hij qj mj
  have kl := key l hl hil ql ml
  refine ⟨pos c a 1 - pos c b 1, -(pos c a 0 - pos c b 0), ?_, ?_⟩
  · generalize shrinkPt (pos c i) (pos c a) (pos c b) s = q at *
    simp only [crs_sub] at kj ei hsD
    linarith
  · generalize shrinkPt (pos c i) (pos c a) (pos c b) s = q at *
    simp only [crs_sub] at kl ei hsD
    linarith

/-- **The orientation of three corners does not change in a round.** -/
theorem ori_keeps (h : Inv c) {i j l : Fin k} (hi : Corner c i) (hj : Corner c j)
    (hl : Corner c l) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (mi : Mv c i (pos c' i)) (mj : Mv c j (pos c' j)) (ml : Mv c l (pos c' l)) :
    0 < ori (pos c) i j l ↔ 0 < ori (pos c') i j l := by
  have part : ∀ {m q} {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → Mv c m q →
      Mv c m (pos c m + τ • (q - pos c m)) := by
    rintro m _ τ h0 h1 ⟨a, b, s, n, hs0, hs1, rfl⟩
    refine ⟨a, b, τ * s, n, mul_nonneg h0 hs0, by nlinarith, ?_⟩
    simp only [shrinkPt]
    module
  let g : ℝ → ℝ := fun τ => crs ((pos c j + τ • (pos c' j - pos c j)) -
    (pos c i + τ • (pos c' i - pos c i))) ((pos c l + τ • (pos c' l - pos c l)) -
    (pos c i + τ • (pos c' i - pos c i)))
  have hg : Continuous g := by
    have : g = fun τ => ((pos c j 0 + τ * (pos c' j 0 - pos c j 0)) -
        (pos c i 0 + τ * (pos c' i 0 - pos c i 0))) * ((pos c l 1 + τ * (pos c' l 1 - pos c l 1)) -
        (pos c i 1 + τ * (pos c' i 1 - pos c i 1))) - ((pos c j 1 + τ * (pos c' j 1 - pos c j 1)) -
        (pos c i 1 + τ * (pos c' i 1 - pos c i 1))) * ((pos c l 0 + τ * (pos c' l 0 - pos c l 0)) -
        (pos c i 0 + τ * (pos c' i 0 - pos c i 0))) := by
      funext τ
      simp only [g, crs_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [this]
    fun_prop
  have hne : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, g τ ≠ 0 := by
    intro τ hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have pi := part hτ.1 hτ.2 mi
    have pj := part hτ.1 hτ.2 mj
    have pl := part hτ.1 hτ.2 ml
    exact str_ne (mv_str h hj hl hij.symm hil.symm pi pj pl) (mv_str h hi hl hij hjl.symm pj pi pl)
      (mv_str h hi hj hil hjl pl pi pj)
  have g0 : g 0 = ori (pos c) i j l := by simp [g, ori]
  have g1 : g 1 = ori (pos c') i j l := by simp [g, ori]
  rw [← g0, ← g1]
  have hiv := intermediate_value_uIcc (hg.continuousOn (s := Set.uIcc (0 : ℝ) 1))
  have n0 := hne 0 Set.left_mem_uIcc
  have n1 := hne 1 Set.right_mem_uIcc
  constructor
  · intro hp
    by_contra hn
    obtain ⟨τ, hτ, h0⟩ := hiv (Set.mem_uIcc.2 (Or.inr ⟨not_lt.1 hn, hp.le⟩))
    exact hne τ hτ h0
  · intro hp
    by_contra hn
    obtain ⟨τ, hτ, h0⟩ := hiv (Set.mem_uIcc.2 (Or.inl ⟨not_lt.1 hn, hp.le⟩))
    exact hne τ hτ h0

/-- `a` follows `i` on the cycle of the corners. -/
def Edge (c : Cfg k) (i a : Fin k) : Prop :=
  Corner c i ∧ Corner c a ∧ a ≠ i ∧ ∀ j, Corner c j → j ≠ i → j ≠ a → 0 < ori (pos c) i a j

theorem Edge.unique_right {i a a' : Fin k} (h : Edge c i a) (h' : Edge c i a') : a' = a := by
  by_contra hne
  have h1 := h.2.2.2 a' h'.2.1 h'.2.2.1 hne
  have h2 := h'.2.2.2 a h.2.1 h.2.2.1 (Ne.symm hne)
  rw [ori_swap] at h2
  linarith

theorem Edge.unique_left {i b b' : Fin k} (h : Edge c b i) (h' : Edge c b' i) : b' = b := by
  by_contra hne
  have h1 := h.2.2.2 b' h'.1 hne h'.2.2.1.symm
  have h2 := h'.2.2.2 b h.1 (Ne.symm hne) h.2.2.1.symm
  rw [ori_cyc] at h1
  rw [ori_cyc, ori_swap] at h2
  linarith

/-- Hull neighbours that are corners are neighbours on the cycle. -/
theorem nb_edge {i a b : Fin k} (n : Nb c i a b) (hi : Corner c i) (ha : Corner c a)
    (hb : Corner c b) : Edge c i a ∧ Edge c b i := by
  have hai : a ≠ i := by
    rintro rfl
    have := n.area
    simp [crs] at this
  have hbi : b ≠ i := by
    rintro rfl
    have := n.area
    simp [crs] at this
  refine ⟨⟨hi, ha, hai, fun j hj hji hja => lt_of_le_of_ne (n.left j)
    (ori_ne hi ha hj hai.symm hji.symm hja.symm).symm⟩, hb, hi, hbi.symm, fun j hj hjb hji => ?_⟩
  rw [ori_cyc]
  exact lt_of_le_of_ne (n.right j) (ori_ne hi hj hb hji.symm hbi.symm hjb).symm

/-- **The corners form one cycle**: a set of corners that is closed under the next corner holds
every corner. -/
theorem connected {S : Set (Fin k)} (hS : ∀ i ∈ S, ∃ a ∈ S, Edge c i a) {i j : Fin k}
    (hi : i ∈ S) (hj : Corner c j) : j ∈ S := by
  classical
  by_contra hjS
  have hji : j ≠ i := fun e => hjS (e ▸ hi)
  obtain ⟨a, haS, hci, hca, hai, ha⟩ := hS i hi
  obtain ⟨s, t, hF⟩ := corner_functional hci
  let F : Fin k → ℝ := fun q => s * (pos c q 0 - pos c i 0) + t * (pos c q 1 - pos c i 1)
  let G : Fin k → ℝ := fun q => -t * (pos c q 0 - pos c i 0) + s * (pos c q 1 - pos c i 1)
  have hF' : ∀ q, q ≠ i → F q < 0 := hF
  have hst : 0 < s ^ 2 + t ^ 2 := by
    by_contra h0
    have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have := hF j hji
    simp [hs, ht] at this
  have hθ : ∀ u v, u ≠ i → v ≠ i → 0 < ori (pos c) i u v → G u / F u < G v / F v := by
    intro u v hu hv ho
    have e : (s ^ 2 + t ^ 2) * ori (pos c) i u v = F u * G v - G u * F v := by
      simp only [ori, crs_sub, F, G]; ring
    have h1 := mul_pos hst ho
    rw [← sub_pos, div_sub_div _ _ (hF' v hv).ne (hF' u hu).ne]
    exact div_pos (by linarith) (mul_pos_of_neg_of_neg (hF' v hv) (hF' u hu))
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun u => u ∈ S ∧ u ≠ i ∧ 0 < ori (pos c) i u j) (fun u => G u / F u)
    ⟨a, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨haS, hai, ha j hj hji fun e => hjS (e ▸ haS)⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmax
  obtain ⟨hlS, hli, hlj⟩ := hl
  obtain ⟨m, hmS, hcl, hcm, hml, hm⟩ := hS l hlS
  have hjl : j ≠ l := fun e => hjS (e ▸ hlS)
  have hjm : j ≠ m := fun e => hjS (e ▸ hmS)
  have h1 := hm j hj hjl hjm
  by_cases hmi : m = i
  · rw [hmi, ori_cyc, ori_swap] at h1
    linarith
  · have h2 := hm i hci (Ne.symm hli) (Ne.symm hmi)
    rw [← ori_cyc] at h2
    have h3 : ¬ 0 < ori (pos c) i m j := fun h0 =>
      absurd (hmax m ⟨hmS, hmi, h0⟩) (not_le.2 (hθ l m hli hmi h2))
    obtain ⟨s', t', hH⟩ := corner_functional hj
    have b1 := hH i hji.symm
    have b2 := hH l hjl.symm
    have b3 := hH m hjm.symm
    have e : ori (pos c) l m j * (s' * (pos c i 0 - pos c j 0) + t' * (pos c i 1 - pos c j 1)) +
        -ori (pos c) i m j * (s' * (pos c l 0 - pos c j 0) + t' * (pos c l 1 - pos c j 1)) +
        ori (pos c) i l j * (s' * (pos c m 0 - pos c j 0) + t' * (pos c m 1 - pos c j 1)) = 0 := by
      simp only [ori, crs_sub]; ring
    have k1 := mul_neg_of_pos_of_neg h1 b1
    have k2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ -ori (pos c) i m j by linarith) b2.le
    have k3 := mul_neg_of_pos_of_neg hlj b3
    linarith

/-- A function on the corners that is the mean of the two neighbours at every corner but `z` is
largest at `z`. -/
theorem mean_le {M : Set (Fin k)} {A B : Fin k → Fin k} {z : Fin k} (hz : Corner c z)
    (hM : ∀ i, Corner c i → i ≠ z → i ∈ M) (hA : ∀ i ∈ M, Edge c i (A i))
    (hB : ∀ i ∈ M, Edge c (B i) i) {y : Fin k → ℝ}
    (hy : ∀ i ∈ M, y i = (y (A i) + y (B i)) / 2) {j : Fin k} (hj : Corner c j) : y j ≤ y z := by
  classical
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => Corner c i) y
    ⟨z, by simpa using hz⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmax
  have hzS : z ∈ {i | Corner c i ∧ y i = y w} := by
    by_contra hzS
    refine hzS (connected (c := c) ?_ (i := w) ⟨hw, rfl⟩ hz)
    rintro i ⟨hi, hiw⟩
    have him := hM i hi fun e => hzS (e ▸ ⟨hi, hiw⟩)
    refine ⟨A i, ⟨(hA i him).2.1, ?_⟩, hA i him⟩
    have h1 := hmax _ (hA i him).2.1
    have h2 := hmax _ (hB i him).1
    have h3 := hy i him
    linarith
  rw [hzS.2]
  exact hmax j hj

/-- **A hull neighbour of a moving corner is a corner after the round**, when it was no corner
before (`F` is the height over the edge line, `G` the place on it). -/
theorem edge_corner (hs : ∀ j, Corner c j → Mv c j (pos c' j)) {i e : Fin k}
    (hstay : ∀ j, ¬ Corner c j → pos c' j = pos c j) (he : ¬ Corner c e) (F G : P →ₗ[ℝ] ℝ)
    (hF : ∀ j, F (pos c i) ≤ F (pos c j)) (hFe : F (pos c e) = F (pos c i))
    (hFi : F (pos c i) < F (pos c' i))
    (hG : ∀ j, j ≠ i → F (pos c j) = F (pos c i) → j ≠ e → G (pos c e) < G (pos c j))
    (hflat : ∀ u v w : P, F u = F v → F u = F w → crs (v - u) (w - u) = 0) : Corner c' e := by
  refine not_mem_hull_of_lex F G ?_
  rintro _ ⟨j, hj, rfl⟩
  have hj' : j ≠ e := hj
  rw [hstay e he, hFe]
  by_cases hji : j = i
  · rw [hji]; exact Or.inl hFi
  by_cases hcj : Corner c j
  · obtain ⟨m, l, u, n, hu0, hu1, hq⟩ := hs j hcj
    rcases hu0.eq_or_lt with h0 | h0
    · have : pos c' j = pos c j := by rw [hq, ← h0]; simp [shrinkPt]
      rw [this]
      rcases (hF j).lt_or_eq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hG j hji h1.symm hj'⟩
    · left
      have e1 : F (pos c' j) = (1 - u) * F (pos c j) + u / 2 * (F (pos c m) + F (pos c l)) := by
        rw [hq]
        simp only [shrinkPt, midpoint_eq_smul_add, map_add, map_smul, map_sub, smul_eq_mul,
          invOf_eq_inv]
        ring
      by_contra hge
      have k1 := mul_nonneg (show 0 ≤ 1 - u by linarith) (sub_nonneg.2 (hF j))
      have k2 := mul_nonneg (half_pos h0).le (sub_nonneg.2 (hF m))
      have k3 := mul_nonneg (half_pos h0).le (sub_nonneg.2 (hF l))
      have z1 : (1 - u) * (F (pos c j) - F (pos c i)) = 0 := by linarith
      have z2 : u / 2 * (F (pos c m) - F (pos c i)) = 0 := by linarith
      have z3 : u / 2 * (F (pos c l) - F (pos c i)) = 0 := by linarith
      have y1 := (mul_eq_zero.1 z1).resolve_left (by linarith)
      have y2 := (mul_eq_zero.1 z2).resolve_left (half_pos h0).ne'
      have y3 := (mul_eq_zero.1 z3).resolve_left (half_pos h0).ne'
      exact n.area.ne' (hflat _ _ _ (by linarith) (by linarith))
  · rw [hstay j hcj]
    rcases (hF j).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hG j hji h1.symm hj'⟩

/-- If the corners stay the same in a round, both hull neighbours of a corner that makes a shrink
step are corners. -/
theorem nb_corner (h : Inv c) (hs : ∀ j, Corner c j → Mv c j (pos c' j))
    (hstay : ∀ j, ¬ Corner c j → pos c' j = pos c j) (hsame : ∀ j, Corner c' j → Corner c j)
    {i a b : Fin k} (n : Nb c i a b) {s : ℝ} (hs0 : 0 < s)
    (hi : pos c' i = shrinkPt (pos c i) (pos c a) (pos c b) s) : Corner c a ∧ Corner c b := by
  have hD := n.area
  have flat : ∀ {d : P}, d ≠ 0 → ∀ u v w : P, crs d u = crs d v → crs d u = crs d w →
      crs (v - u) (w - u) = 0 := by
    intro d hd u v w h1 h2
    have h3 : d 0 * crs (v - u) (w - u) = 0 := by
      rw [crs_sub]; unfold crs at h1 h2
      linear_combination (v 0 - u 0) * (-h2) + (w 0 - u 0) * h1
    have h4 : d 1 * crs (v - u) (w - u) = 0 := by
      rw [crs_sub]; unfold crs at h1 h2
      linear_combination (v 1 - u 1) * (-h2) + (w 1 - u 1) * h1
    by_contra hne
    exact hd (pt_ext (by simpa using (mul_eq_zero.1 h3).resolve_right hne)
      (by simpa using (mul_eq_zero.1 h4).resolve_right hne))
  have hda : pos c a - pos c i ≠ 0 := fun e => by rw [e] at hD; simp [crs] at hD
  have hdb : pos c b - pos c i ≠ 0 := fun e => by rw [e] at hD; simp [crs] at hD
  have lin : ∀ d q p : P, crs d (q - p) = crs d q - crs d p := by
    intro d q p; simp [crs]; ring
  -- a robot on an edge line at the place of the neighbour is the neighbour
  have hfr := fun j => frame_eq (pos c i) (pos c a) (pos c b) (pos c j)
  constructor
  · by_contra ha
    refine ha (hsame a (edge_corner hs hstay ha (i := i) (crsL (pos c a - pos c i))
      (-crsL (pos c b - pos c i)) ?_ ?_ ?_ ?_ ?_))
    · intro j
      have := n.left j
      rw [lin] at this
      simpa using this
    · simp only [crsL_apply]; rw [← sub_eq_zero, ← lin]; simp [crs]; ring
    · simp only [crsL_apply]
      rw [← sub_pos, ← lin, hi]
      have : crs (pos c a - pos c i) (shrinkPt (pos c i) (pos c a) (pos c b) s - pos c i) =
          s / 2 * crs (pos c a - pos c i) (pos c b - pos c i) := by
        simp only [crs_sub, shrinkPt_apply]; ring
      rw [this]; positivity
    · intro j hji hj0 hja
      simp only [crsL_apply] at hj0
      have h0 : crs (pos c a - pos c i) (pos c j - pos c i) = 0 := by rw [lin, hj0, sub_self]
      have h1 := n.nearL j hji h0
      have h2 : crs (pos c a - pos c i) (pos c b - pos c i) ≠
          crs (pos c j - pos c i) (pos c b - pos c i) := by
        intro e
        have h3 := hfr j
        rw [h0, zero_smul, add_zero, ← e] at h3
        exact hja (h.inj (sub_left_injective (smul_right_injective P hD.ne' h3)))
      have h3 := lt_of_le_of_ne h1 h2
      simp only [LinearMap.neg_apply, crsL_apply]
      simp only [crs_sub] at h3
      simp only [crs, PiLp.sub_apply]
      linarith
    · simpa using flat hda
  · by_contra hb
    refine hb (hsame b (edge_corner hs hstay hb (i := i) (-crsL (pos c b - pos c i))
      (crsL (pos c a - pos c i)) ?_ ?_ ?_ ?_ ?_))
    · intro j
      have := n.right j
      rw [crs_swap, lin] at this
      simp only [LinearMap.neg_apply, crsL_apply]
      linarith
    · simp only [LinearMap.neg_apply, crsL_apply, neg_inj]
      rw [← sub_eq_zero, ← lin]; simp [crs]; ring
    · simp only [LinearMap.neg_apply, crsL_apply]
      rw [← sub_pos, hi]
      have : -crs (pos c b - pos c i) (shrinkPt (pos c i) (pos c a) (pos c b) s) -
          -crs (pos c b - pos c i) (pos c i) =
          s / 2 * crs (pos c a - pos c i) (pos c b - pos c i) := by
        simp only [crs, PiLp.sub_apply, shrinkPt_apply]; ring
      rw [this]; positivity
    · intro j hji hj0 hjb
      simp only [LinearMap.neg_apply, crsL_apply, neg_inj] at hj0
      have h0 : crs (pos c j - pos c i) (pos c b - pos c i) = 0 := by
        rw [crs_swap, lin, hj0, sub_self, neg_zero]
      have h1 := n.nearR j hji h0
      have h2 : crs (pos c a - pos c i) (pos c b - pos c i) ≠
          crs (pos c a - pos c i) (pos c j - pos c i) := by
        intro e
        have h3 := hfr j
        rw [h0, zero_smul, zero_add, ← e] at h3
        exact hjb (h.inj (sub_left_injective (smul_right_injective P hD.ne' h3)))
      have h3 := lt_of_le_of_ne h1 h2
      rw [lin, lin] at h3
      simp only [crsL_apply]
      linarith
    · intro u v w h1 h2
      simp only [LinearMap.neg_apply, crsL_apply, neg_inj] at h1 h2
      exact flat hdb u v w h1 h2

end Cycle

/-! ## The moves -/

section Moves

variable {k : ℕ} {c : Cfg k}

theorem offs_seen {i : Fin k} {x : P} (hx : x ∈ offsOf (seen c i)) :
    ∃ j, j ≠ i ∧ SeesOpaque (pos c) i j ∧ (c j).2 = cOff ∧ pos c j = x := by
  classical
  simp only [offsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨q, ⟨⟨⟨j, hs, rfl⟩, hne⟩, h0⟩, rfl⟩ := hx
  exact ⟨j, fun e => hne (by rw [e]; rfl), hs, h0, rfl⟩

/-- Two robots that a corner sees are not on one line with it. -/
theorem seen_apart (h : Inv c) {i j l : Fin k} (hi : Corner c i) (hj : j ≠ i) (hl : l ≠ i)
    (sj : SeesOpaque (pos c) i j) (sl : SeesOpaque (pos c) i l) (hjl : j ≠ l) :
    crs (pos c j - pos c i) (pos c l - pos c i) ≠ 0 := by
  have aux : ∀ {u v : Fin k} {ν : ℝ}, u ≠ v → v ≠ i → SeesOpaque (pos c) i u → 0 < ν → ν < 1 →
      pos c v - pos c i = ν • (pos c u - pos c i) → False := by
    intro u v ν huv hv su h0 h1 he
    refine su v hv huv.symm ⟨1 - ν, ν, by linarith, h0, by ring, ?_⟩
    rw [← sub_add_cancel (pos c v) (pos c i), he]
    module
  intro h0
  obtain ⟨s, t, hF⟩ := corner_functional hi
  obtain ⟨ν, hν, he⟩ := parallel (s := s) (t := t) (by simpa using hF j hj)
    (by simpa using hF l hl) h0
  rcases lt_trichotomy ν 1 with h1 | h1 | h1
  · exact aux hjl hl sj hν h1 he
  · rw [h1, one_smul] at he
    exact hjl (h.inj (sub_left_injective he)).symm
  · refine aux hjl.symm hj sl (inv_pos.2 hν) (inv_lt_one_of_one_lt₀ h1) ?_
    rw [he, smul_smul, inv_mul_cancel₀ hν.ne', one_smul]

/-- A robot that is not in line with two `Off` robots sees at least two `Off` robots. -/
theorem two_seen (h : Inv c) {i u v : Fin k} (hi : (c i).2 ≠ cOff) (hu : (c u).2 = cOff)
    (hv : (c v).2 = cOff) (huv : crs (pos c u - pos c i) (pos c v - pos c i) ≠ 0) :
    2 ≤ (offsOf (seen c i)).card := by
  classical
  have first : ∀ u, (c u).2 = cOff → ∃ r, pos c r ∈ offsOf (seen c i) ∧
      ∃ μ : ℝ, pos c r - pos c i = μ • (pos c u - pos c i) := by
    intro u hu
    have hui : u ≠ i := fun e => hi (e ▸ hu)
    by_cases hcu : Corner c u
    · obtain ⟨r, hr, hs, μ, hμ, hμ1, he⟩ := Shared.seen_first_common k (pos c) h.inj i u hui
      have hoff : (c r).2 = cOff := by
        by_contra h0
        have hur : u ≠ r := fun e => h0 (e ▸ hu)
        refine h.corner r h0 (segment_subset_convexHull (𝕜 := ℝ) (Set.mem_image_of_mem _ hr.symm)
          (Set.mem_image_of_mem _ hur) ⟨1 - μ, μ, by linarith, hμ.le, by ring, ?_⟩)
        rw [← sub_add_cancel (pos c r) (pos c i), he]
        module
      refine ⟨r, ?_, μ, he⟩
      simp only [offsOf, seen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c r, ⟨⟨⟨r, hs, rfl⟩, fun e => hr (h.inj e)⟩, hoff⟩, rfl⟩
    · obtain ⟨r, -, hr, μ, -, -, he⟩ := first_off h hui hcu
      exact ⟨r, hr, μ, he⟩
  obtain ⟨r, hr, μ, he⟩ := first u hu
  obtain ⟨r', hr', μ', he'⟩ := first v hv
  refine Finset.one_lt_card.2 ⟨_, hr, _, hr', fun e => ?_⟩
  -- one seen robot in both directions is impossible
  obtain ⟨s, t, hF⟩ := corner_functional (h.corner i hi)
  obtain ⟨m, hmi, -, -, hm⟩ := offs_seen hr
  have hrne : pos c r - pos c i ≠ 0 := by
    rw [← hm]; exact fun e0 => hmi (h.inj (sub_eq_zero.1 e0))
  have hμ0 : μ ≠ 0 := fun e0 => hrne (by rw [he, e0, zero_smul])
  have hμ0' : μ' ≠ 0 := fun e0 => hrne (by rw [e, he', e0, zero_smul])
  have h1 : crs (pos c r - pos c i) (pos c r' - pos c i) = 0 := by rw [e]; unfold crs; ring
  rw [he, he', crs_smul_left, crs_smul_right] at h1
  simp [hμ0, hμ0', huv] at h1

/-- With at most one `Off` robot in view, a robot that is not `Off` turns `Green` or stays so. -/
theorem act_few (h : Inv c) {i : Fin k} (hi : (c i).2 ≠ cOff)
    (h2 : ¬ 2 ≤ (offsOf (seen c i)).card) : (act c i).2 = cGreen := by
  show (ruleTwo (pos c i) (c i).2 (seen c i)).1 = cGreen
  rw [act_corner h (h.corner i hi)]
  unfold cornerTwo
  rw [ite_eq_right hi]
  by_cases h0 : (offsOf (seen c i)).card = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_left (by omega)]
    split_ifs <;> rfl

theorem shrinkPart_mem (j : ℕ) : 1 / 4 ≤ shrinkPart j ∧ shrinkPart j ≤ 1 / 2 := by
  unfold shrinkPart
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · have : (0 : ℝ) ≤ 1 / (4 * ((j : ℝ) + 1)) := by positivity
    linarith
  · have : 1 / (4 * ((j : ℝ) + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

theorem shrinkPart_injective : Function.Injective shrinkPart := by
  intro i j h
  unfold shrinkPart at h
  have h1 : 1 / (4 * ((i : ℝ) + 1)) = 1 / (4 * ((j : ℝ) + 1)) := by linarith
  have h2 : (4 * ((i : ℝ) + 1)) = 4 * ((j : ℝ) + 1) := by
    simpa using h1
  exact_mod_cast (show (i : ℝ) = j by linarith)

/-- **The shrink step**: a robot that sees two or more `Off` robots and does not move onto its
corner line segment goes a part in `[1/4, 1/2]` towards the middle of its hull neighbours, and is
afterwards not in line with some two `Off` robots. -/
theorem act_shrink (h : Inv c) {i : Fin k} (hi : (c i).2 ≠ cOff)
    (h2 : 2 ≤ (offsOf (seen c i)).card) (hcl : ¬ ClsMove c i) :
    ∃ a b s, Nb c i a b ∧ 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧
      (act c i).1 = shrinkPt (pos c i) (pos c a) (pos c b) s ∧
      ∃ u v, (c u).2 = cOff ∧ (c v).2 = cOff ∧
        crs (pos c u - (act c i).1) (pos c v - (act c i).1) ≠ 0 := by
  classical
  have hci := h.corner i hi
  obtain ⟨a, b, ha, hb, n⟩ := exists_nb h hci
  have hact : (act c i).1 = shrinkDest₂ (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) := by
    show (ruleTwo (pos c i) (c i).2 (seen c i)).2 = _
    rw [act_corner h hci]
    unfold cornerTwo
    rw [ite_eq_right hi, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun h3 => hcl ⟨hi, h2, h3⟩), ha, hb]
  set S := {j | ∀ x ∈ offsOf (seen c i), ∀ y ∈ offsOf (seen c i), x ≠ y →
    crs (x - shrinkPt (pos c i) (pos c a) (pos c b) (shrinkPart j))
      (y - shrinkPt (pos c i) (pos c a) (pos c b) (shrinkPart j)) ≠ 0} with hSdef
  have hS : S.Nonempty := by
    by_contra hem
    have hall : ∀ j : ℕ, ∃ q : offsOf (seen c i) × offsOf (seen c i), q.1.1 ≠ q.2.1 ∧
        crs (q.1.1 - shrinkPt (pos c i) (pos c a) (pos c b) (shrinkPart j))
          (q.2.1 - shrinkPt (pos c i) (pos c a) (pos c b) (shrinkPart j)) = 0 := by
      intro j
      by_contra hno
      push Not at hno
      exact hem ⟨j, fun x hx y hy hxy => hno (⟨x, hx⟩, ⟨y, hy⟩) hxy⟩
    choose f hf hf0 using hall
    obtain ⟨j, j', hjj, hff⟩ := Finite.exists_ne_map_eq_of_infinite f
    have e1 := hf0 j
    have e2 := hf0 j'
    rw [← hff] at e2
    obtain ⟨x, hxi, sx, -, hx⟩ := offs_seen (f j).1.2
    obtain ⟨y, hyi, sy, -, hy⟩ := offs_seen (f j).2.2
    have hxy : x ≠ y := fun e => hf j (by rw [← hx, ← hy, e])
    refine seen_apart h hci hxi hyi sx sy hxy ?_
    rw [← hx, ← hy] at e1 e2
    have hne : shrinkPart j - shrinkPart j' ≠ 0 :=
      sub_ne_zero.2 fun e => hjj (shrinkPart_injective e)
    rw [crs_sub] at e1 e2 ⊢
    simp only [shrinkPt_apply] at e1 e2
    refine (mul_eq_zero.1 (?_ : (shrinkPart j - shrinkPart j') * _ = 0)).resolve_left hne
    linear_combination (-shrinkPart j') * e1 + shrinkPart j * e2
  have hmem := Nat.sInf_mem hS
  have hpt : (act c i).1 = shrinkPt (pos c i) (pos c a) (pos c b) (shrinkPart (sInf S)) := hact
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
  obtain ⟨u, -, -, hu, rfl⟩ := offs_seen hx
  obtain ⟨v, -, -, hv, rfl⟩ := offs_seen hy
  refine ⟨a, b, shrinkPart (sInf S), n, (shrinkPart_mem _).1, (shrinkPart_mem _).2, hpt,
    u, v, hu, hv, ?_⟩
  rw [hpt]
  exact hmem _ hx _ hy hxy

end Moves

end TwoLimit

open TwoLimit TwoCorner Filter in
/-- **O7, the limit lemma**, for the repaired program and its invariant (both ours): if from round
`T` on the invariant holds, the `Off` robots and the corners stay the same and no robot moves onto a
corner line segment, then at most one robot is `Off`. -/
theorem limit_stmt : LimitStmt := by
  classical
  intro k R T hI hO hC hL u v hu hv
  by_contra huv
  -- `Off` robots and robots that are no corners stand still; an `Off` corner is never active
  have hoffc : ∀ t ≥ T, ∀ i, (R.conf T i).2 = cOff → Corner (R.conf T) i → i ∉ R.live t := by
    intro t ht i hi hci hl
    have h1 := act_off_corner (hI t ht) ((hC t ht i).2 hci) ((hO t ht i).2 hi)
    have h2 := (hO (t + 1) (Nat.le_succ_of_le ht) i).2 hi
    rw [R.acts t i hl, h1] at h2
    exact absurd (show cRed = cOff from h2) (by decide)
  have hnc : ∀ t ≥ T, ∀ i, ¬ Corner (R.conf T) i → R.conf (t + 1) i = R.conf t i := by
    intro t ht i hi
    by_cases hl : i ∈ R.live t
    · rw [R.acts t i hl, act_inner (hI t ht) fun h => hi ((hC t ht i).1 h)]
    · exact R.rests t i hl
  have hoff1 : ∀ t ≥ T, ∀ i, (R.conf T i).2 = cOff → R.conf (t + 1) i = R.conf t i := by
    intro t ht i hi
    by_cases hci : Corner (R.conf T) i
    · exact R.rests t i (hoffc t ht i hi hci)
    · exact hnc t ht i hci
  have hoff : ∀ t ≥ T, ∀ i, (R.conf T i).2 = cOff → R.conf t i = R.conf T i := by
    intro t ht i hi
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t h ih => rw [hoff1 t h i hi, ih]
  -- `V t i`: robot `i` is not in line with some two `Off` robots
  let V : ℕ → Fin k → Prop := fun t i => ∃ a b, (R.conf T a).2 = cOff ∧ (R.conf T b).2 = cOff ∧
    crs (pos (R.conf t) a - pos (R.conf t) i) (pos (R.conf t) b - pos (R.conf t) i) ≠ 0
  have hpo : ∀ t ≥ T, ∀ i, (R.conf T i).2 = cOff → pos (R.conf (t + 1)) i = pos (R.conf t) i :=
    fun t ht i hi => congrArg Prod.fst (hoff1 t ht i hi)
  have hVact : ∀ t ≥ T, ∀ i ∈ R.live t, (R.conf T i).2 ≠ cOff → V (t + 1) i := by
    intro t ht i hl hi
    have hi' : (R.conf t i).2 ≠ cOff := fun e => hi ((hO t ht i).1 e)
    by_cases h2 : 2 ≤ (offsOf (seen (R.conf t) i)).card
    · obtain ⟨-, -, -, -, -, -, -, a, b, ha, hb, hab⟩ := act_shrink (hI t ht) hi' h2 (hL t ht i hl)
      have ha' := (hO t ht a).1 ha
      have hb' := (hO t ht b).1 hb
      refine ⟨a, b, ha', hb', ?_⟩
      rw [hpo t ht a ha', hpo t ht b hb',
        show pos (R.conf (t + 1)) i = (act (R.conf t) i).1 from congrArg Prod.fst (R.acts t i hl)]
      exact hab
    · have hg := act_few (hI t ht) hi' h2
      rw [← R.acts t i hl] at hg
      have ht' : t + 1 ≥ T := Nat.le_succ_of_le ht
      exact ⟨u, v, hu, hv, (hI (t + 1) ht').clear i u v hg ((hO _ ht' u).2 hu)
        ((hO _ ht' v).2 hv) huv⟩
  have hVkeep : ∀ i, (R.conf T i).2 ≠ cOff → ∀ t₁ ≥ T, V t₁ i → ∀ t ≥ t₁, V t i := by
    intro i hi t₁ h₁ hV t ht
    induction t, ht using Nat.le_induction with
    | base => exact hV
    | succ t h ih =>
      by_cases hl : i ∈ R.live t
      · exact hVact t (h₁.trans h) i hl hi
      · obtain ⟨a, b, ha, hb, hab⟩ := ih
        refine ⟨a, b, ha, hb, ?_⟩
        rw [hpo t (h₁.trans h) a ha, hpo t (h₁.trans h) b hb,
          show pos (R.conf (t + 1)) i = pos (R.conf t) i from congrArg Prod.fst (R.rests t i hl)]
        exact hab
  -- the robots that move for ever
  let M : Set (Fin k) := {i | (R.conf T i).2 ≠ cOff ∧ ∀ t, ∃ t' ≥ t, i ∈ R.live t'}
  have hMc : ∀ i ∈ M, Corner (R.conf T) i := fun i hi => (hI T le_rfl).corner i hi.1
  have hrest : ∀ i, Corner (R.conf T) i → i ∉ M → i ∈ R.crashed := by
    intro i hci hiM
    by_contra hcr
    by_cases h0 : (R.conf T i).2 = cOff
    · obtain ⟨t', ht', hl⟩ := R.fair i hcr T
      exact hoffc t' ht' i h0 hci hl
    · exact hiM ⟨h0, R.fair i hcr⟩
  obtain ⟨T₂, hT₂, hlate⟩ : ∃ T₂ ≥ T, ∀ t ≥ T₂, ∀ i, (i ∈ M → V t i) ∧
      (i ∈ R.live t → (R.conf T i).2 ≠ cOff → i ∈ M) := by
    have h1 : ∀ᶠ t in atTop, ∀ i, (i ∈ M → V t i) ∧
        (i ∈ R.live t → (R.conf T i).2 ≠ cOff → i ∈ M) := by
      rw [eventually_all]
      intro i
      by_cases hiM : i ∈ M
      · obtain ⟨t₁, h₁, hl⟩ := hiM.2 T
        filter_upwards [eventually_ge_atTop (t₁ + 1)] with t ht
        exact ⟨fun _ => hVkeep i hiM.1 (t₁ + 1) (Nat.le_succ_of_le h₁) (hVact t₁ h₁ i hl hiM.1) t ht,
          fun _ _ => hiM⟩
      · by_cases h0 : (R.conf T i).2 = cOff
        · exact Eventually.of_forall fun t => ⟨fun h => (hiM h).elim, fun _ h => (h h0).elim⟩
        · have : ∃ t, ∀ t' ≥ t, i ∉ R.live t' := by
            by_contra hno
            push Not at hno
            exact hiM ⟨h0, hno⟩
          obtain ⟨t₁, h₁⟩ := this
          filter_upwards [eventually_ge_atTop t₁] with t ht
          exact ⟨fun h => (hiM h).elim, fun hl => (h₁ t ht hl).elim⟩
    obtain ⟨t₁, h₁⟩ := eventually_atTop.1 h1
    exact ⟨max T t₁, le_max_left _ _, fun t ht => h₁ t ((le_max_right _ _).trans ht)⟩
  -- from `T₂` on every move is a shrink step of a robot of `M`
  have hshr : ∀ t ≥ T₂, ∀ i ∈ M, i ∈ R.live t → ∃ a b s, Nb (R.conf t) i a b ∧ 1 / 4 ≤ s ∧
      s ≤ 1 / 2 ∧ pos (R.conf (t + 1)) i =
        shrinkPt (pos (R.conf t) i) (pos (R.conf t) a) (pos (R.conf t) b) s := by
    intro t ht i hiM hl
    have htT := hT₂.trans ht
    have hi' : (R.conf t i).2 ≠ cOff := fun e => hiM.1 ((hO t htT i).1 e)
    obtain ⟨a, b, ha, hb, hab⟩ := (hlate t ht i).1 hiM
    have h2 := two_seen (hI t htT) hi' ((hO t htT a).2 ha) ((hO t htT b).2 hb) hab
    obtain ⟨a, b, s, n, h3, h4, h5, -⟩ := act_shrink (hI t htT) hi' h2 (hL t htT i hl)
    exact ⟨a, b, s, n, h3, h4, (congrArg Prod.fst (R.acts t i hl)).trans h5⟩
  have hidle : ∀ t ≥ T₂, ∀ i, ¬ (i ∈ M ∧ i ∈ R.live t) →
      pos (R.conf (t + 1)) i = pos (R.conf t) i := by
    intro t ht i hi
    by_cases hl : i ∈ R.live t
    · by_cases h0 : (R.conf T i).2 = cOff
      · exact hpo t (hT₂.trans ht) i h0
      · exact (hi ⟨(hlate t ht i).2 hl h0, hl⟩).elim
    · exact congrArg Prod.fst (R.rests t i hl)
  have hmv : ∀ t ≥ T₂, ∀ i, Corner (R.conf t) i → Mv (R.conf t) i (pos (R.conf (t + 1)) i) := by
    intro t ht i hci
    by_cases hi : i ∈ M ∧ i ∈ R.live t
    · obtain ⟨a, b, s, n, h3, h4, h5⟩ := hshr t ht i hi.1 hi.2
      exact ⟨a, b, s, n, by linarith, h4, h5⟩
    · rw [hidle t ht i hi]
      exact mv_stay (hI t (hT₂.trans ht)) hci
  -- the cycle of the corners is constant
  have hCC : ∀ t ≥ T₂, ∀ i, Corner (R.conf t) i ↔ Corner (R.conf T₂) i := fun t ht i =>
    (hC t (hT₂.trans ht) i).trans (hC T₂ hT₂ i).symm
  have hori : ∀ t ≥ T₂, ∀ i j l, Corner (R.conf T₂) i → Corner (R.conf T₂) j →
      Corner (R.conf T₂) l → i ≠ j → i ≠ l → j ≠ l →
      (0 < ori (pos (R.conf t)) i j l ↔ 0 < ori (pos (R.conf T₂)) i j l) := by
    intro t ht i j l hi hj hl hij hil hjl
    induction t, ht using Nat.le_induction with
    | base => exact Iff.rfl
    | succ t h ih =>
      have ci := (hCC t h i).2 hi
      have cj := (hCC t h j).2 hj
      have cl := (hCC t h l).2 hl
      exact (ori_keeps (hI t (hT₂.trans h)) ci cj cl hij hil hjl (hmv t h i ci) (hmv t h j cj)
        (hmv t h l cl)).symm.trans ih
  have hedge : ∀ t ≥ T₂, ∀ i a, Edge (R.conf t) i a → Edge (R.conf T₂) i a := by
    rintro t ht i a ⟨h1, h2, h3, h4⟩
    refine ⟨(hCC t ht i).1 h1, (hCC t ht a).1 h2, h3, fun j hj hji hja => ?_⟩
    exact (hori t ht i a j ((hCC t ht i).1 h1) ((hCC t ht a).1 h2) hj h3.symm hji.symm
      hja.symm).1 (h4 j ((hCC t ht j).2 hj) hji hja)
  have hnbE : ∀ t ≥ T₂, ∀ i ∈ M, ∀ a b s, Nb (R.conf t) i a b → 1 / 4 ≤ s →
      pos (R.conf (t + 1)) i = shrinkPt (pos (R.conf t) i) (pos (R.conf t) a) (pos (R.conf t) b) s →
      Edge (R.conf T₂) i a ∧ Edge (R.conf T₂) b i := by
    intro t ht i hiM a b s n hs he
    have htT := hT₂.trans ht
    have hcor := nb_corner (hI t htT) (hmv t ht) (fun j hj => hidle t ht j fun h0 =>
        hj ((hC t htT j).2 (hMc j h0.1)))
      (fun j hj => (hC t htT j).2 ((hC (t + 1) (Nat.le_succ_of_le htT) j).1 hj)) n
      (by linarith) he
    have hE := nb_edge n ((hC t htT i).2 (hMc i hiM)) hcor.1 hcor.2
    exact ⟨hedge t ht _ _ hE.1, hedge t ht _ _ hE.2⟩
  have hex : ∀ i, ∃ a b, i ∈ M → Edge (R.conf T₂) i a ∧ Edge (R.conf T₂) b i := by
    intro i
    by_cases hiM : i ∈ M
    · obtain ⟨t, ht, hl⟩ := hiM.2 T₂
      obtain ⟨a, b, s, n, h3, -, h5⟩ := hshr t ht i hiM hl
      exact ⟨a, b, fun _ => hnbE t ht i hiM a b s n h3 h5⟩
    · exact ⟨i, i, fun h => (hiM h).elim⟩
  choose A B hAB using hex
  -- a coordinate in which `u` and `v` differ
  obtain ⟨r, hr⟩ : ∃ r : Fin 2, pos (R.conf T) u r ≠ pos (R.conf T) v r := by
    by_contra hall
    push Not at hall
    exact huv ((hI T le_rfl).inj (pt_ext (hall 0) (hall 1)))
  have hstep : ∀ t ≥ T₂, ∀ i ∈ M, i ∈ R.live t → ∃ s, 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧
      pos (R.conf (t + 1)) i r = pos (R.conf t) i r +
        s * ((pos (R.conf t) (A i) r + pos (R.conf t) (B i) r) / 2 - pos (R.conf t) i r) := by
    intro t ht i hiM hl
    obtain ⟨a, b, s, n, h3, h4, h5⟩ := hshr t ht i hiM hl
    have hE := hnbE t ht i hiM a b s n h3 h5
    have ea : a = A i := (hAB i hiM).1.unique_right hE.1
    have eb : b = B i := (hAB i hiM).2.unique_left hE.2
    exact ⟨s, h3, h4, by rw [h5, shrinkPt_apply, ea, eb]⟩
  obtain ⟨y, hy, hclose⟩ := averaging (E := Edge (R.conf T₂)) (M := M) (A := A) (B := B)
    (x := fun t i => pos (R.conf (T₂ + t)) i r)
    (fun i hi => ⟨(hAB i hi).1, fun a ha => (hAB i hi).1.unique_right ha⟩)
    (fun i hi => ⟨(hAB i hi).2, fun b hb => (hAB i hi).2.unique_left hb⟩)
    (fun t i => by
      by_cases hi : i ∈ M ∧ i ∈ R.live (T₂ + t)
      · exact Or.inr ⟨hi.1, hstep (T₂ + t) (Nat.le_add_right _ _) i hi.1 hi.2⟩
      · exact Or.inl (congrArg (fun p : P => p r) (hidle (T₂ + t) (Nat.le_add_right _ _) i hi)))
    (fun i hi t => by
      obtain ⟨t', ht', hl⟩ := hi.2 (T₂ + t)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show T₂ ≤ t' by omega)
      exact ⟨m, by omega, hstep (T₂ + m) (Nat.le_add_right _ _) i hi hl⟩)
  -- all corners meet in one point
  obtain ⟨z, hz, hzM⟩ : ∃ z, Corner (R.conf T₂) z ∧
      ∀ i, Corner (R.conf T₂) i → i ≠ z → i ∈ M := by
    by_cases hall : ∃ z, Corner (R.conf T₂) z ∧ z ∉ M
    · obtain ⟨z, hz, hzM⟩ := hall
      refine ⟨z, hz, fun i hi hiz => ?_⟩
      by_contra hiM
      exact hiz (R.one (hrest i ((hC T₂ hT₂ i).1 hi) hiM) (hrest z ((hC T₂ hT₂ z).1 hz) hzM))
    · push Not at hall
      have hne := mem_hull_corners (hI T₂ hT₂).inj u
      obtain ⟨_, z, hz, -⟩ := convexHull_nonempty_iff.1 ⟨_, hne⟩
      exact ⟨z, hz, fun i hi _ => hall i hi⟩
  have hyz : ∀ j, Corner (R.conf T₂) j → y j = y z := by
    intro j hj
    refine le_antisymm (mean_le hz hzM (fun i hi => (hAB i hi).1) (fun i hi => (hAB i hi).2) hy hj) ?_
    have := mean_le (y := fun i => -y i) hz hzM (fun i hi => (hAB i hi).1)
      (fun i hi => (hAB i hi).2) (fun i hi => by
        show -y i = (-y (A i) + -y (B i)) / 2
        rw [hy i hi]; ring) hj
    simpa using this
  obtain ⟨t, ht⟩ := hclose (|pos (R.conf T) u r - pos (R.conf T) v r| / 4)
    (by have := abs_pos.2 (sub_ne_zero.2 hr); positivity)
  have htT : T₂ + t ≥ T := by omega
  have hnear : ∀ w, (R.conf T w).2 = cOff → |pos (R.conf T) w r - y z| ≤
      |pos (R.conf T) u r - pos (R.conf T) v r| / 4 := by
    intro w hw
    have h1 := mem_hull_corners (hI (T₂ + t) htT).inj w
    rw [show pos (R.conf (T₂ + t)) w = pos (R.conf T) w from
      congrArg Prod.fst (hoff (T₂ + t) htT w hw)] at h1
    have hconv : Convex ℝ {p : P | |p r - y z| ≤ |pos (R.conf T) u r - pos (R.conf T) v r| / 4} := by
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      rw [abs_le] at hp hq ⊢
      have hb' : b = 1 - a := by linarith
      subst hb'
      constructor <;> nlinarith
    refine convexHull_min ?_ hconv h1
    rintro _ ⟨i, hi, rfl⟩
    have h2 := ht i
    rw [hyz i ((hCC (T₂ + t) (Nat.le_add_right _ _) i).1 hi)] at h2
    exact h2
  have h1 := abs_le.1 (hnear u hu)
  have h2 := abs_le.1 (hnear v hv)
  have h3 := abs_pos.2 (sub_ne_zero.2 hr)
  have h4 : |pos (R.conf T) u r - pos (R.conf T) v r| ≤
      |pos (R.conf T) u r - pos (R.conf T) v r| / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
