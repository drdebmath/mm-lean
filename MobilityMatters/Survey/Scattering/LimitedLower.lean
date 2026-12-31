module

public import MobilityMatters.Formalization.Previews.Scattering.Limited
public import MobilityMatters.Survey.Scattering.LimitedCoinModel
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# `scattering/limited`: conservative algorithms need `Ω(D²)` rounds (hub task #7064)

Source: [Izumi2018Connectivity] (TCS 738, 2018), §4.2, pp.49-51: Lemma 3, the configuration
`C_BAD(D)`, Lemma 4 and Theorem 4. The theorem below proves the accepted statement
`Previews.scattering.obligation_lb_Izumi2018Connectivity_limited_1` unchanged. A second theorem,
`nonblocked_lower_bound`, gives the source's own reading (the time until no robot is blocked) at the
same start. It is Theorem 4 of p.51 at a modified `C_BAD`, not at the printed one, and it books no
survey row.

| source | Lean | status |
|---|---|---|
| Observation 1, p.45 (a blocked robot does not move), for two antipodal neighbours | `eq_of_antipodal`, used in `unmoved` | PROVED (this case) |
| Lemma 3, p.50 (the blocking points are on the next circle) | `tree_norm_sq`, `dir_norm` | PROVED |
| `C_BAD(D)`, p.50, with the deviations below | `bad`, `bad_connected`, `bad_diam_le`, `le_bad_diam` | DEFINED; diameter between `m` and `2m + 1` PROVED |
| Lemma 4, p.51 (inner robots stay while outer ones are released) | `unmoved` | PROVED (level schedule) |
| Theorem 4, p.51, over scattering time (abstract p.42, p.43) | `obligation_lb_Izumi2018Connectivity_limited_1_proved` | PROVED, with `c = 9` |
| the same as the survey row | `obligation_lb_Izumi2018Connectivity_limited_1_at_model` | PROVED |
| Lemma 4, p.51 (a blocked robot at the beginning of each of the first `D²` rounds) | `bad_blocked` | PROVED at `bad m`, for the origin |
| Theorem 4, p.51, over the time until no robot is blocked, at the modified `C_BAD` | `nonblocked_lower_bound` | PROVED, with `c = 9`; books no row |
| Theorem 4 at the printed `C_BAD(D)` | none | NOT STATED |

`Blocked` (Definition 1, p.45) is `LimitedCoinModel.BlockedAt` of hub task #7063.

Deviations from the printed construction (approved by the coordinator, 25 Dec 2026):
* **The origin is a multiple point.** The paper puts one robot at the origin (p.50), so its Lemma 4
  gives no bound on the scattering time. Here every spoke has a robot at the origin (`j = 0`), so at
  least two robots stand there, and the points `(1,0)`, `(-1,0)` block them. The statement leaves the
  start free, so it is unchanged.
* The two robots of the first circle are at `(±1, 0)`, as in Fig. 7; the text of p.50 prints
  `(1,0)` and `(0,-1)`, which do not block the origin.
* A spoke has `m + 1` robots at equal steps of length at most one, `m²` being the number of circles
  (the paper: unit steps). The robots strictly inside a spoke are activated last and may move.
* One round activates a whole level, from the origin outwards; the paper activates the robots one
  by one in the same order. The two blocking robots of a robot are on the next level, so they
  are at rest when it is active.
-/

namespace MobilityMatters.Survey.Scattering.LimitedLower

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.CoinRuns

noncomputable section

/-! ## The visibility graph -/

theorem adj_iff {n : ℕ} (c : Config n) (i j : Fin n) :
    (visibilityGraph 1 c).Adj i j ↔ i ≠ j ∧ dist (c i) (c j) ≤ 1 := by
  simp only [visibilityGraph, SimpleGraph.fromRel_adj, SeesLimited, dist_comm (c j) (c i), or_self]

theorem dist_le_length {n : ℕ} (c : Config n) {i j : Fin n}
    (w : (visibilityGraph 1 c).Walk i j) : dist (c i) (c j) ≤ w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have h1 := ((adj_iff c _ _).1 h).2
    have h2 := dist_triangle (c _) (c _) (c _) |>.trans (add_le_add h1 ih)
    simpa [add_comm] using h2

/-- A point within distance one of two antipodal points of the unit circle around `p` is `p`. -/
theorem eq_of_antipodal {p u x : P} (hu : ‖u‖ = 1) (h1 : dist x (p + u) ≤ 1)
    (h2 : dist x (p - u) ≤ 1) : x = p := by
  rw [dist_eq_norm] at h1 h2
  have e1 : x - (p + u) = (x - p) - u := by abel
  have e2 : x - (p - u) = (x - p) + u := by abel
  rw [e1] at h1
  rw [e2] at h2
  have hpar := parallelogram_law_with_norm ℝ (x - p) u
  have a1 := mul_le_mul h1 h1 (norm_nonneg _) zero_le_one
  have a2 := mul_le_mul h2 h2 (norm_nonneg _) zero_le_one
  rw [hu] at hpar
  have h0 : ‖x - p‖ = 0 := by nlinarith [norm_nonneg (x - p)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-! ## Layered blocking -/

/-- The schedule of period `K + 1` that activates the level `t mod (K + 1)` in round `t`. -/
def levelSched {n : ℕ} (K : ℕ) (lev : Fin n → ℕ) : RoundSchedule (Fin n) :=
  fun t => {i | lev i = t % (K + 1)}

/-- The adversary of the lower bound: the level schedule with the global axes and unit. -/
def levelAdv {n : ℕ} (K : ℕ) (lev : Fin n → ℕ) : CoinAdv n where
  sched := levelSched K lev
  frames := fun _ _ => compassFrame
  travel := fun _ _ => 1

theorem levelAdv_unitSSync {n K : ℕ} {lev : Fin n → ℕ} (hle : ∀ i, lev i ≤ K)
    (hall : ∀ l ≤ K, ∃ i, lev i = l) : UnitSSync (levelAdv K lev) := by
  refine ⟨⟨fun t => ?_, fun i t => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨i, hi⟩ := hall (t % (K + 1)) (Nat.lt_succ_iff.1 (Nat.mod_lt _ K.succ_pos))
    exact ⟨i, hi⟩
  · refine ⟨lev i + (K + 1) * t, by nlinarith, ?_⟩
    show lev i = (lev i + (K + 1) * t) % (K + 1)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle i))]

theorem levelSched_epochs {n K : ℕ} {lev : Fin n → ℕ} (hle : ∀ i, lev i ≤ K) (m : ℕ) :
    ∀ a t, (a + m) * (K + 1) ≤ t → EpochsBetween (levelSched K lev) m (a * (K + 1)) t := by
  induction m with
  | zero => intro a t h; simpa [EpochsBetween] using h
  | succ m ih =>
    intro a t h
    refine ⟨(a + 1) * (K + 1), ⟨Nat.mul_le_mul_right _ (Nat.le_succ a), fun i => ?_⟩,
      ih (a + 1) t (by rw [show a + 1 + m = a + (m + 1) by omega]; exact h)⟩
    have hi := hle i
    refine ⟨a * (K + 1) + lev i, Nat.le_add_right _ _, by rw [Nat.succ_mul]; omega, ?_⟩
    show lev i = (a * (K + 1) + lev i) % (K + 1)
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]

/-- **Lemma 4, in general form.** If every robot below level `K` stands midway between two robots
of the next level at distance one, a robot of level `l` stays at its start during the first
`(K - l + 1) K` rounds of the level schedule, under every conservative program and all coins. -/
theorem unmoved {n K : ℕ} {lev : Fin n → ℕ} {s : Config n} (hle : ∀ i, lev i ≤ K)
    (hall : ∀ l ≤ K, ∃ i, lev i = l) (hconn : (visibilityGraph 1 s).Connected)
    (hblock : ∀ i, lev i < K → ∃ a b u, lev a = lev i + 1 ∧ lev b = lev i + 1 ∧ ‖u‖ = 1 ∧
      s a = s i + u ∧ s b = s i - u)
    {A : CoinProgram .weak} (hA : Conservative A) (ω : CoinOutcome n) :
    ∀ t i, t ≤ (K - lev i + 1) * K → limitedRun A s (levelAdv K lev) ω t i = s i := by
  intro t
  induction t with
  | zero => intro i _; rfl
  | succ t ih =>
    intro i ht
    have hstay : ∀ j, lev j ≠ t % (K + 1) →
        limitedRun A s (levelAdv K lev) ω (t + 1) j = limitedRun A s (levelAdv K lev) ω t j :=
      fun j hj => coinStep_inactive _ _ _ _ _ _ hj
    by_cases hi : lev i = t % (K + 1)
    · have hdiv := Nat.div_add_mod t (K + 1)
      rw [← hi] at hdiv
      have hli := hle i
      rcases Nat.lt_or_ge (lev i) K with hlt | hge
      · obtain ⟨a, b, u, ha, hb, hu, hsa, hsb⟩ := hblock i hlt
        obtain ⟨d, hd⟩ : ∃ d, K = lev i + 1 + d := ⟨K - lev i - 1, by omega⟩
        have hbound : t ≤ (K - (lev i + 1) + 1) * K := by
          rw [show K - lev i + 1 = d + 2 by omega] at ht
          rw [show K - (lev i + 1) + 1 = d + 1 by omega]
          have hq : t / (K + 1) ≤ d := by
            by_contra hcon
            have : (K + 1) * (d + 1) ≤ (K + 1) * (t / (K + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
            nlinarith
          have : (K + 1) * (t / (K + 1)) ≤ (K + 1) * d := Nat.mul_le_mul_left _ hq
          nlinarith
        have hti := ih i (by omega)
        have hta := ih a (by rw [ha]; exact hbound)
        have htb := ih b (by rw [hb]; exact hbound)
        have hta' := (hstay a (by omega)).trans hta
        have htb' := (hstay b (by omega)).trans htb
        have hcons := hA n s hconn _ (levelAdv_unitSSync hle hall) ω t
        have key : ∀ j, lev j = lev i + 1 → limitedRun A s (levelAdv K lev) ω t j = s j →
            limitedRun A s (levelAdv K lev) ω (t + 1) j = s j → dist (s i) (s j) ≤ 1 →
            dist (limitedRun A s (levelAdv K lev) ω (t + 1) i) (s j) ≤ 1 := by
          intro j hj h1 h2 h3
          have hadj : (visibilityGraph 1 (limitedRun A s (levelAdv K lev) ω t)).Adj i j := by
            rw [adj_iff, hti, h1]
            exact ⟨fun h => by rw [h] at hj; omega, h3⟩
          have := ((adj_iff _ _ _).1 (hcons hadj)).2
          rwa [h2] at this
        refine eq_of_antipodal hu ?_ ?_
        · rw [← hsa]; exact key a ha hta hta' (by rw [hsa, dist_eq_norm]; simp [hu])
        · rw [← hsb]; exact key b hb htb htb' (by rw [hsb, dist_eq_norm]; simp [hu])
      · exfalso
        have hK : lev i = K := le_antisymm hli hge
        rw [hK] at ht hdiv
        simp only [Nat.sub_self, zero_add, one_mul] at ht
        omega
    · rw [hstay i hi]; exact ih i (by omega)

/-- Two robots of level `0` on one point keep the team unscattered for `K` epochs. -/
theorem epochs_ge {n K : ℕ} {lev : Fin n → ℕ} {s : Config n} (hle : ∀ i, lev i ≤ K)
    (hall : ∀ l ≤ K, ∃ i, lev i = l) (hconn : (visibilityGraph 1 s).Connected)
    (hblock : ∀ i, lev i < K → ∃ a b u, lev a = lev i + 1 ∧ lev b = lev i + 1 ∧ ‖u‖ = 1 ∧
      s a = s i + u ∧ s b = s i - u)
    (htwo : ∃ i j, i ≠ j ∧ lev i = 0 ∧ lev j = 0 ∧ s i = s j)
    {A : CoinProgram .weak} (hA : Conservative A) (ω : CoinOutcome n) {t : ℕ}
    (ht : IsScattered (limitedRun A s (levelAdv K lev) ω t)) :
    K ≤ epochsUpTo (levelAdv K lev).sched t := by
  classical
  obtain ⟨i, j, hij, hi, hj, hs⟩ := htwo
  have hlt : (K + 1) * K < t := by
    by_contra hcon
    refine hij (ht ?_)
    rw [unmoved hle hall hconn hblock hA ω t i (by rw [hi]; simpa using hcon),
      unmoved hle hall hconn hblock hA ω t j (by rw [hj]; simpa using hcon), hs]
  have h := levelSched_epochs hle K 0 t (by nlinarith)
  rw [zero_mul] at h
  unfold epochsUpTo
  exact Nat.le_findGreatest (by nlinarith) h

/-! ## The tree of blocking points -/

/-- The quarter turn. -/
def rot (p : P) : P := !₂[-p 1, p 0]

/-- The unit direction of the two blocking points of a point `p` of the circle of radius `√k`:
the tangent of the circle; at the origin the first axis. -/
def dir (k : ℕ) (p : P) : P := if k = 0 then !₂[1, 0] else (√(k : ℝ))⁻¹ • rot p

/-- The points of `C_BAD`: the children of a point are its two blocking points. -/
def tree : List Bool → P
  | [] => 0
  | b :: l => tree l + (if b then (1 : ℝ) else -1) • dir l.length (tree l)

theorem norm_sq_coord (p : P) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem inv_sqrt_sq {k : ℕ} (hk : k ≠ 0) : ((√(k : ℝ))⁻¹) ^ 2 * k = 1 := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg k), inv_mul_cancel₀ h]

/-- **Lemma 3**: the points with `k` letters are on the circle of radius `√k`. -/
theorem tree_norm_sq : ∀ l : List Bool, ‖tree l‖ ^ 2 = l.length
  | [] => by simp [tree]
  | b :: l => by
    have ih := tree_norm_sq l
    rw [norm_sq_coord] at ih ⊢
    have hb : (if b then (1 : ℝ) else -1) ^ 2 = 1 := by cases b <;> simp
    by_cases hl : l.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 hl
      cases b <;> simp [tree, dir]
    · have ha := inv_sqrt_sq hl
      simp only [tree, dir, ite_eq_right hl, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        List.length_cons, Nat.cast_add, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize (if b then (1 : ℝ) else -1) = e at *
      generalize (√(l.length : ℝ))⁻¹ = a at *
      generalize tree l 0 = x at *
      generalize tree l 1 = y at *
      have : (x + e * (a * -y)) ^ 2 + (y + e * (a * x)) ^ 2
          = (x ^ 2 + y ^ 2) + e ^ 2 * (a ^ 2 * (x ^ 2 + y ^ 2)) := by ring
      rw [this, ih, ha, hb, one_mul]

theorem dir_norm (l : List Bool) : ‖dir l.length (tree l)‖ = 1 := by
  have h : ‖dir l.length (tree l)‖ ^ 2 = 1 := by
    have ih := tree_norm_sq l
    rw [norm_sq_coord] at ih ⊢
    by_cases hl : l.length = 0
    · simp [dir, hl]
    · have ha := inv_sqrt_sq hl
      simp only [dir, ite_eq_right hl, rot, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination ha + (√(l.length : ℝ))⁻¹ ^ 2 * ih
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using h)

/-! ## The bad configuration -/

/-- The robots: a tree point `l` of depth at most `m²` and a place `j ≤ m` on its spoke. -/
abbrev Idx (m : ℕ) := {l : List Bool // l.length ≤ m ^ 2} × Fin (m + 1)

instance (m : ℕ) : Finite {l : List Bool // l.length ≤ m ^ 2} :=
  (List.finite_length_le Bool (m ^ 2)).to_subtype

/-- The place of a robot: the fraction `j / m` of the segment from the origin to the tree point. -/
def pos (m : ℕ) (x : Idx m) : P := ((x.2 : ℕ) / m : ℝ) • tree x.1.1

/-- The level of a robot: its depth in the tree, `0` at the origin, and the last level `m²` for the
robots strictly inside a spoke. -/
def level (m : ℕ) (x : Idx m) : ℕ :=
  if (x.2 : ℕ) = m then x.1.1.length else if (x.2 : ℕ) = 0 then 0 else m ^ 2

theorem level_le (m : ℕ) (x : Idx m) : level m x ≤ m ^ 2 := by
  unfold level
  split_ifs
  exacts [x.1.2, Nat.zero_le _, le_rfl]

/-- The number of robots. -/
def size (m : ℕ) : ℕ := Nat.card (Idx m)

/-- The numbering of the robots. -/
def num (m : ℕ) : Fin (size m) ≃ Idx m := (Finite.equivFin (Idx m)).symm

/-- **The bad configuration** with the parameter `m`. -/
def bad (m : ℕ) : Config (size m) := fun i => pos m (num m i)

/-- The levels of the robots of `bad m`. -/
def lev (m : ℕ) (i : Fin (size m)) : ℕ := level m (num m i)

theorem pos_tip {m : ℕ} (hm : 0 < m) (l) : pos m (l, Fin.last m) = tree l.1 := by
  have : (m : ℝ) ≠ 0 := by positivity
  simp [pos, div_self this]

theorem pos_zero (m : ℕ) (l) : pos m (l, 0) = 0 := by simp [pos]

theorem level_tip (m : ℕ) (l) : level m (l, Fin.last m) = l.1.length := by simp [level]

theorem level_zero {m : ℕ} (hm : 0 < m) (l) : level m (l, 0) = 0 := by
  simp [level, hm.ne]

theorem lev_all {m : ℕ} (k : ℕ) (hk : k ≤ m ^ 2) : ∃ i, lev m i = k :=
  ⟨(num m).symm (⟨List.replicate k true, by simpa using hk⟩, Fin.last m), by
    simp [lev, level_tip]⟩

theorem bad_block {m : ℕ} (hm : 0 < m) (i : Fin (size m)) (hi : lev m i < m ^ 2) :
    ∃ a b u, lev m a = lev m i + 1 ∧ lev m b = lev m i + 1 ∧ ‖u‖ = 1 ∧
      bad m a = bad m i + u ∧ bad m b = bad m i - u := by
  obtain ⟨l, hl, hpos⟩ : ∃ l : List Bool, l.length = lev m i ∧ bad m i = tree l := by
    unfold lev bad at *
    generalize num m i = x at *
    obtain ⟨l, j⟩ := x
    by_cases hj : (j : ℕ) = m
    · obtain rfl : j = Fin.last m := Fin.ext hj
      exact ⟨l.1, (level_tip m l).symm, pos_tip hm l⟩
    · by_cases hj0 : (j : ℕ) = 0
      · obtain rfl : j = 0 := Fin.ext hj0
        exact ⟨[], (level_zero hm l).symm, pos_zero m l⟩
      · simp [level, hj, hj0] at hi
  have hlen : ∀ b : Bool, (b :: l).length ≤ m ^ 2 := fun b => by
    rw [List.length_cons]; omega
  refine ⟨(num m).symm (⟨true :: l, hlen _⟩, Fin.last m),
    (num m).symm (⟨false :: l, hlen _⟩, Fin.last m), dir l.length (tree l), ?_, ?_, dir_norm l,
    ?_, ?_⟩
  · simpa [lev, level_tip] using hl
  · simpa [lev, level_tip] using hl
  · rw [hpos]; simp [bad, pos_tip hm, tree]
  · rw [hpos]; simp [bad, pos_tip hm, tree, sub_eq_add_neg]

theorem walk_of_dist {n : ℕ} (c : Config n) (i j : Fin n) (h : dist (c i) (c j) ≤ 1) :
    ∃ w : (visibilityGraph 1 c).Walk i j, w.length ≤ 1 := by
  by_cases hij : i = j
  · subst hij; exact ⟨.nil, by simp⟩
  · exact ⟨.cons ((adj_iff c i j).2 ⟨hij, h⟩) .nil, by simp⟩

theorem tree_norm_le {m : ℕ} (l : {l : List Bool // l.length ≤ m ^ 2}) : ‖tree l.1‖ ≤ m := by
  have h := tree_norm_sq l.1
  have h2 : (l.1.length : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast l.2
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg m)).1 (h.trans_le h2)

theorem spoke_walk {m : ℕ} (hm : 0 < m) (l) (j : ℕ) (hj : j < m + 1) :
    ∃ w : (visibilityGraph 1 (bad m)).Walk ((num m).symm (l, ⟨j, hj⟩)) ((num m).symm (l, 0)),
      w.length ≤ j := by
  induction j with
  | zero => exact ⟨.nil, by simp⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨w', hw'⟩ := walk_of_dist (bad m) ((num m).symm (l, ⟨j + 1, hj⟩))
      ((num m).symm (l, ⟨j, by omega⟩)) (by
        simp only [bad, Equiv.apply_symm_apply, pos, dist_eq_norm, ← sub_smul, norm_smul]
        rw [show (((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m) = 1 / m by push_cast; ring,
          Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_one₀ hm']
        exact tree_norm_le l)
    exact ⟨w'.append w, by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem bad_walk {m : ℕ} (hm : 0 < m) (i j : Fin (size m)) :
    ∃ w : (visibilityGraph 1 (bad m)).Walk i j, w.length ≤ 2 * m + 1 := by
  obtain ⟨⟨l, a⟩, rfl⟩ := (num m).symm.surjective i
  obtain ⟨⟨l', b⟩, rfl⟩ := (num m).symm.surjective j
  obtain ⟨w1, h1⟩ := spoke_walk hm l a a.2
  obtain ⟨w2, h2⟩ := spoke_walk hm l' b b.2
  obtain ⟨w3, h3⟩ := walk_of_dist (bad m) ((num m).symm (l, 0)) ((num m).symm (l', 0))
    (by simp [bad, pos_zero])
  refine ⟨w1.append (w3.append w2.reverse), ?_⟩
  have ha := a.2
  have hb := b.2
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

theorem bad_connected {m : ℕ} (hm : 0 < m) : (visibilityGraph 1 (bad m)).Connected := by
  have : Nonempty (Fin (size m)) := ⟨(num m).symm (⟨[], Nat.zero_le _⟩, 0)⟩
  exact ⟨fun i j => ⟨(bad_walk hm i j).choose⟩⟩

theorem bad_ediam_le {m : ℕ} (hm : 0 < m) :
    (visibilityGraph 1 (bad m)).ediam ≤ ((2 * m + 1 : ℕ) : ℕ∞) :=
  SimpleGraph.ediam_le_of_edist_le fun i j => by
    obtain ⟨w, hw⟩ := bad_walk hm i j
    exact (SimpleGraph.Walk.edist_le w).trans (by exact_mod_cast hw)

theorem bad_diam_le {m : ℕ} (hm : 0 < m) : visDiam (bad m) ≤ 2 * m + 1 :=
  ENat.toNat_le_of_le_natCast (bad_ediam_le hm)

theorem le_bad_diam {m : ℕ} (hm : 0 < m) : m ≤ visDiam (bad m) := by
  have hne : (visibilityGraph 1 (bad m)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (bad_ediam_le hm)
  let o : Fin (size m) := (num m).symm (⟨[], Nat.zero_le _⟩, 0)
  let q : Fin (size m) :=
    (num m).symm (⟨List.replicate (m ^ 2) true, by simp⟩, Fin.last m)
  obtain ⟨w, hw⟩ := (bad_connected hm).exists_walk_length_eq_dist q o
  have h1 := dist_le_length (bad m) w
  have h2 : dist (bad m q) (bad m o) = m := by
    have h := tree_norm_sq (List.replicate (m ^ 2) true)
    have : ‖tree (List.replicate (m ^ 2) true)‖ = m :=
      (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg m)).1 (by simpa using h)
    simp [bad, o, q, pos_zero, pos_tip hm, this]
  rw [h2, hw] at h1
  exact (Nat.cast_le.1 h1).trans (SimpleGraph.dist_le_diam hne)

/-- Two robots stand at the origin, on level `0`. -/
theorem bad_two {m : ℕ} (hm : 0 < m) :
    ∃ i j, i ≠ j ∧ lev m i = 0 ∧ lev m j = 0 ∧ bad m i = bad m j := by
  have h1 : [true].length ≤ m ^ 2 := Nat.pow_pos hm
  refine ⟨(num m).symm (⟨[], Nat.zero_le _⟩, 0), (num m).symm (⟨[true], h1⟩, 0), ?_, ?_, ?_, ?_⟩
  · intro h
    simpa using (num m).symm.injective h
  · simp [lev, level_zero hm]
  · simp [lev, level_zero hm]
  · simp [bad, pos_zero]

/-- **[Izumi2018Connectivity] Theorem 4 (p.51), over scattering time**: from `bad (N + 1)`, under the
level schedule, every conservative program needs at least `(N + 1)²` epochs before a scattered
configuration, for all coins, while the diameter is at most `2 (N + 1) + 1`. -/
theorem obligation_lb_Izumi2018Connectivity_limited_1_proved :
    Previews.scattering.obligation_lb_Izumi2018Connectivity_limited_1 := by
  refine ⟨9, by norm_num, fun N => ?_⟩
  have hm : 0 < N + 1 := N.succ_pos
  have hle : ∀ i, lev (N + 1) i ≤ (N + 1) ^ 2 := fun i => level_le _ _
  refine ⟨size (N + 1), bad (N + 1), bad_connected hm, by have := le_bad_diam hm; omega,
    levelAdv ((N + 1) ^ 2) (lev (N + 1)), levelAdv_unitSSync hle lev_all, ?_⟩
  intro A hA ω t ht
  have h := epochs_ge hle lev_all (bad_connected hm) (bad_block hm) (bad_two hm) hA ω ht
  have hd := bad_diam_le hm
  calc visDiam (bad (N + 1)) ^ 2 ≤ (3 * (N + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 9 * (N + 1) ^ 2 := by ring
    _ ≤ _ := by omega

/-- **The survey's row** `Ω(g²)` of [Izumi2018Connectivity]: the generated claim repeats the preview,
and does not read the model. -/
theorem obligation_lb_Izumi2018Connectivity_limited_1_at_model :
    Claims.scattering.obligation_lb_Izumi2018Connectivity_limited_1
      LimitedCoinModel.model_limited_coins LimitedCoinModel.model_limited_coins_assumptions :=
  obligation_lb_Izumi2018Connectivity_limited_1_proved

/-! ## The time until no robot is blocked -/

/-- A robot midway between two robots at distance one is blocked (Definition 1, p.45). -/
theorem blockedAt_of_antipodal {n : ℕ} {c : Config n} {i a b : Fin n} {u : P} (hu : ‖u‖ = 1)
    (ha : c a = c i + u) (hb : c b = c i - u) : LimitedCoinModel.BlockedAt c i := by
  unfold LimitedCoinModel.BlockedAt LimitedCoinModel.Blocked
  have h1 : u ∈ LimitedCoinModel.border {r | ∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i} :=
    ⟨⟨a, by rw [ha, dist_eq_norm]; simp [hu], by rw [ha]; abel⟩, hu⟩
  have h2 : -u ∈ LimitedCoinModel.border {r | ∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i} :=
    ⟨⟨b, by rw [hb, dist_eq_norm]; simp [hu], by rw [hb]; abel⟩, by rw [norm_neg, hu]⟩
  have h := convex_convexHull ℝ _ (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using h

/-- **Lemma 4 at `bad m`**: with `K = m²`, the robots at the origin are blocked during the first
`K²` rounds of the level schedule, under every conservative program and all coins. These rounds
contain the beginnings `(k - 1)(K + 1)` of the epochs `k = 1, …, K`. -/
theorem bad_blocked {m : ℕ} (hm : 0 < m) {A : CoinProgram .weak} (hA : Conservative A)
    (ω : CoinOutcome (size m)) {t : ℕ} (ht : t ≤ m ^ 2 * m ^ 2) :
    ∃ i, LimitedCoinModel.BlockedAt (limitedRun A (bad m) (levelAdv (m ^ 2) (lev m)) ω t) i := by
  have hK : 0 < m ^ 2 := Nat.pow_pos hm
  have hle : ∀ i, lev m i ≤ m ^ 2 := fun i => level_le _ _
  obtain ⟨i, -, -, hi, -, -⟩ := bad_two hm
  obtain ⟨a, b, u, ha, hb, hu, hsa, hsb⟩ := bad_block hm i (by omega)
  have hrest : ∀ j, lev m j ≤ 1 →
      limitedRun A (bad m) (levelAdv (m ^ 2) (lev m)) ω t j = bad m j := fun j hj =>
    unmoved hle lev_all (bad_connected hm) (bad_block hm) hA ω t j
      (ht.trans (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨i, blockedAt_of_antipodal (a := a) (b := b) hu ?_ ?_⟩
  · rw [hrest a (by omega), hrest i (by omega), hsa]
  · rw [hrest b (by omega), hrest i (by omega), hsb]

/-- **[Izumi2018Connectivity] Theorem 4 (p.51), over the time until no robot is blocked, at a
modified `C_BAD`** (`bad`, with several robots at the origin; not the printed configuration): there
are starts of arbitrarily large diameter `D` and one fair schedule each, such that every
conservative program needs at least `D² / 9 - 1` epochs before a configuration without a blocked
robot, for all coins. It books no survey row. -/
theorem nonblocked_lower_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ (k : ℕ) (s : Config k),
      (visibilityGraph 1 s).Connected ∧ N ≤ visDiam s ∧
      ∃ adv : CoinAdv k, UnitSSync adv ∧
        ∀ A : CoinProgram .weak, Conservative A →
          ∀ (ω : CoinOutcome k) (t : ℕ),
            (∀ i, ¬ LimitedCoinModel.BlockedAt (limitedRun A s adv ω t) i) →
            visDiam s ^ 2 ≤ c * epochsUpTo adv.sched t + c := by
  classical
  refine ⟨9, by norm_num, fun N => ?_⟩
  have hm : 0 < N + 1 := N.succ_pos
  have hle : ∀ i, lev (N + 1) i ≤ (N + 1) ^ 2 := fun i => level_le _ _
  refine ⟨size (N + 1), bad (N + 1), bad_connected hm, by have := le_bad_diam hm; omega,
    levelAdv ((N + 1) ^ 2) (lev (N + 1)), levelAdv_unitSSync hle lev_all, ?_⟩
  intro A hA ω t ht
  have hlt : (N + 1) ^ 2 * (N + 1) ^ 2 < t := by
    by_contra hcon
    obtain ⟨i, hi⟩ := bad_blocked hm hA ω (not_lt.1 hcon)
    exact ht i hi
  have h : (N + 1) ^ 2 ≤ epochsUpTo (levelAdv ((N + 1) ^ 2) (lev (N + 1))).sched t + 1 := by
    obtain ⟨d, hd⟩ : ∃ d, (N + 1) ^ 2 = d + 1 := ⟨(N + 1) ^ 2 - 1, by
      have : 0 < (N + 1) ^ 2 := Nat.pow_pos hm
      omega⟩
    rw [hd] at hle hlt ⊢
    have h := levelSched_epochs hle d 0 t (by nlinarith)
    rw [zero_mul] at h
    exact Nat.succ_le_succ (Nat.le_findGreatest (by nlinarith) h)
  have hd := bad_diam_le hm
  calc visDiam (bad (N + 1)) ^ 2 ≤ (3 * (N + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 9 * (N + 1) ^ 2 := by ring
    _ ≤ _ := by omega

end

end MobilityMatters.Survey.Scattering.LimitedLower
