module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoCorner

@[expose] public section

/-!
# Mutual visibility, variant `crash`: a corner-line move makes a new corner, repaired program (O6)

Hub task #6942, obligation O6 of the design #6921.  This is about **our own repaired program**
`alProgramTwo` and **our own invariant** `Inv` (`ProgramTwo.lean`), not about the program printed in
[Aljohani2018Faults].  The move is our version of Alg. 2 l. 16-21 (p. 40), with ties on the corner
line segment going to the robot nearest to its end `z`.  No survey row is booked.

**The argument.**  Let `p` be the corner that moves, `a` and `b` its hull neighbours, `D` the area of
`a - p` and `b - p`, and `X`, `Y` the coordinates of a point in the frame `p, a, b`, scaled by `D`.
Let `H <= D/2` be the least `X + Y` of an `Off` robot that `p` sees.
* The robot `q` that the move aims at has `X + Y = H` and `X > 0`.  It is no corner, because every
  other corner has `X + Y >= D`.  The new point of `p` has `X + Y = H` and half the `X` of `q`.
* Every robot that is no corner stays and has `X + Y >= H`.
* Every other corner has `X + Y > D/2 >= H` after the round, whether it acts or not.
So on the line `X + Y = H`, the lowest one after the round, there are the new point of `p` and at
least one robot that was no corner.  The one of these with the largest `X` is the unique first robot
in the order `(X + Y, -X)`, hence a strict corner after the round.

| source | Lean name | status |
|---|---|---|
| another corner stays above half the height of its neighbours' line (ours) | `TwoCls.corner_above` | PROVED (hypotheses: `Inv c`, `Nb c i a b`, `Corner c j`, `Goes c j x`) |
| where the move onto the corner line segment ends (ours; after Alg. 2 l. 16-21, p. 40) | `TwoCls.cls_facts` | PROVED (hypotheses: `Inv c`, `Nb c i a b`, a seen `Off` robot, `ClsCase`) |
| O6 of #6921, our program and invariant | `cls_step : ClsStep` | PROVED (no hypothesis besides those in `ClsStep`: `Inv c`, `Step c c'`, some robot makes a `ClsMove`; `CornerStep` is not assumed) |
| Theorem 1.1, p. 33 (the survey row) | — | NOT STATED here |
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

namespace TwoCls

open TwoCorner

variable {k : ℕ} {c c' : Cfg k}

/-- Wherever another corner `j` goes in the round, its coordinate sum in the frame of `i` stays
above half the area `D` of the frame. -/
theorem corner_above (h : Inv c) {i a b j : Fin k} (n : Nb c i a b) (hj : j ≠ i)
    (hc : Corner c j) {x : P} (hx : Goes c j x) :
    crs (pos c a - pos c i) (pos c b - pos c i) / 2 <
      crs (x - pos c i) (pos c b - pos c i) + crs (pos c a - pos c i) (x - pos c i) := by
  obtain ⟨m, l, γ, δ, n', hγ, hγ1, hδ, hδ1, hγδ, he, -⟩ := hx
  have hml : m ≠ i ∨ l ≠ i := by
    by_contra hcon
    push Not at hcon
    have h1 := n'.area
    rw [hcon.1, hcon.2] at h1
    unfold crs at h1
    linarith
  have e : crs (x - pos c i) (pos c b - pos c i) + crs (pos c a - pos c i) (x - pos c i) =
      (1 - γ - δ) * (crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i)) +
      γ * (crs (pos c m - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c m - pos c i)) +
      δ * (crs (pos c l - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c l - pos c i)) := by
    rw [he]; simp [crs]; ring
  rw [e]
  have hD := n.area
  have hfar := n.corner_far hj hc
  have k1 := mul_le_mul_of_nonneg_left hfar (show 0 ≤ 1 - γ - δ by linarith)
  have k2 := mul_nonneg hγ (add_nonneg (n.right m) (n.left m))
  have k3 := mul_nonneg hδ (add_nonneg (n.right l) (n.left l))
  have k4 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - γ - δ by linarith) hD.le
  rcases hγδ.lt_or_eq with h1 | h1
  · have := mul_lt_mul_of_pos_right (show 1 / 2 < 1 - γ - δ by linarith) hD
    linarith
  · rcases hml with h2 | h2
    · have := mul_pos (show 0 < γ by linarith) (n.sum_pos h h2)
      linarith
    · have := mul_pos (show 0 < δ by linarith) (n.sum_pos h h2)
      linarith

/-- **Where the move onto the corner line segment ends.**  There are a height `H`, at most half the
height of the neighbours, and a robot `q` at height `H` that is no corner.  No robot that is no
corner is below `H`, and the move ends at height `H` with half the first coordinate of `q`. -/
theorem cls_facts (h : Inv c) {i a b : Fin k} (n : Nb c i a b)
    (hne : (offsOf (seen c i)).Nonempty)
    (hcl : ClsCase (pos c i) (pos c a) (pos c b) (offsOf (seen c i))) :
    ∃ H : ℝ, ∃ q : Fin k, H ≤ crs (pos c a - pos c i) (pos c b - pos c i) / 2 ∧
      ¬ Corner c q ∧ 0 < crs (pos c q - pos c i) (pos c b - pos c i) ∧
      crs (pos c q - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c q - pos c i) = H ∧
      (∀ j, j ≠ i → ¬ Corner c j → H ≤ crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i)) ∧
      crs (clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) - pos c i)
        (pos c b - pos c i) = crs (pos c q - pos c i) (pos c b - pos c i) / 2 ∧
      crs (clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) - pos c i)
          (pos c b - pos c i) +
        crs (pos c a - pos c i)
          (clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) - pos c i) = H := by
  classical
  have hself : ∀ u : P, crs u u = 0 := fun u => by unfold crs; ring
  have hD := n.area
  have hb := n.ht_eq b
  rw [hself, zero_add] at hb
  obtain ⟨hq0, hmin⟩ := argminOn_spec hne (ht (pos c i) (pos c a) (pos c b)) (pos c i)
  change ∀ z ∈ _, offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) ≤ _ at hmin
  unfold ClsCase at hcl
  rw [hb] at hcl
  have hm := (argminOn_spec (s := (offsOf (seen c i)).filter fun q =>
      ht (pos c i) (pos c a) (pos c b) q =
        offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))
    ⟨_, Finset.mem_filter.2 ⟨hq0, rfl⟩⟩
    (fun q => dist q (clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))) (pos c i)).1
  have hdest : clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) =
      midpoint ℝ (argminOn ((offsOf (seen c i)).filter fun q =>
        ht (pos c i) (pos c a) (pos c b) q =
          offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))
        (fun q => dist q (clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i)))) (pos c i))
        (clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i))) := by
    unfold clsDest; congr!
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
  obtain ⟨q, hqi, hqe⟩ := mem_offs_index hm1
  rw [← hqe] at hm2 hdest
  rw [n.ht_eq q] at hm2
  have hz : clsEnd (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) =
      pos c i + (offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) /
        crs (pos c a - pos c i) (pos c b - pos c i)) • (pos c b - pos c i) := by
    unfold clsEnd; rw [hb]
  have hmid : ∀ t : ℝ, midpoint ℝ (pos c q) (pos c i + t • (pos c b - pos c i)) - pos c i =
      (1 / 2 : ℝ) • (pos c q - pos c i) + (t / 2) • (pos c b - pos c i) := by
    intro t
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hX : ∀ (s t : ℝ) (u v w : P), crs (s • u + t • v) w = s * crs u w + t * crs v w := by
    intro s t u v w; simp [crs]; ring
  have hY : ∀ (s t : ℝ) (u v w : P), crs w (s • u + t • v) = s * crs w u + t * crs w v := by
    intro s t u v w; simp [crs]; ring
  rw [hdest, hz, hmid, hX, hY, hself]
  set H := offHt (pos c i) (pos c a) (pos c b) (offsOf (seen c i))
  refine ⟨H, q, by linarith, fun hc => ?_, ?_, hm2, fun j hj hn => ?_, by ring, ?_⟩
  · have := n.corner_far hqi hc
    linarith
  · refine lt_of_le_of_ne (n.right q) fun h0 => ?_
    have := n.nearR q hqi h0.symm
    linarith
  · obtain ⟨r, -, hro, μ, hμ, hμ1, he⟩ := first_off h hj hn
    have h1 := hmin _ hro
    rw [n.ht_eq r, he, crs_smul_left, crs_smul_right] at h1
    have h2 := n.sum_pos h hj
    nlinarith
  · have h3 : H / crs (pos c a - pos c i) (pos c b - pos c i) / 2 *
        crs (pos c a - pos c i) (pos c b - pos c i) = H / 2 := by
      field_simp
    rw [h3]
    linarith

/-- A move onto the corner line segment ends at `clsDest`, for the hull neighbours `a` and `b`. -/
theorem act_cls (h : Inv c) {i : Fin k} (hm : ClsMove c i) :
    (act c i).1 = clsDest (pos c i) (ccwNb (pos c i) (ptsOf (seen c i)))
      (cwNb (pos c i) (ptsOf (seen c i))) (offsOf (seen c i)) := by
  obtain ⟨h0, h2, h3⟩ := hm
  show (ruleTwo (pos c i) (c i).2 (seen c i)).2 = _
  rw [act_corner h (h.corner i h0)]
  unfold cornerTwo
  rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]

/-- **A move onto a corner line segment makes a new corner**, whatever the others do. -/
theorem cls_new (h : Inv c) (hs : Step c c') {i : Fin k} (hi : c' i = act c i)
    (hm : ClsMove c i) : ∃ j, ¬ Corner c j ∧ Corner c' j := by
  classical
  have hci := h.corner i hm.1
  obtain ⟨a, b, ha, hb, n⟩ := exists_nb h hci
  have hpi : pos c' i = clsDest (pos c i) (pos c a) (pos c b) (offsOf (seen c i)) := by
    rw [show pos c' i = (act c i).1 from congrArg Prod.fst hi, act_cls h hm, ha, hb]
  have hcl := hm.2.2
  rw [ha, hb] at hcl
  obtain ⟨H, q, hH, hq, hq0, hqH, hlow, hX, hS⟩ := cls_facts h n
    (Finset.card_pos.1 (by have := hm.2.1; omega)) hcl
  rw [← hpi] at hX hS
  -- the robot with the largest first coordinate on the lowest line
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => ¬ Corner c j ∧
      crs (pos c j - pos c i) (pos c b - pos c i) +
        crs (pos c a - pos c i) (pos c j - pos c i) = H)
    (fun j => crs (pos c j - pos c i) (pos c b - pos c i))
    ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hqH⟩⟩
  obtain ⟨-, hjc, hjH⟩ := Finset.mem_filter.1 hj
  have hjq := hmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hqH⟩)
  refine ⟨j, hjc, ?_⟩
  have lX : ∀ x : P, crsL (pos c b - pos c i) x =
      -crs (x - pos c i) (pos c b - pos c i) + crs (pos c b - pos c i) (pos c i) := by
    intro x; simp [crs]; ring
  have lS : ∀ x : P, crsL (pos c a - pos c b) x =
      crs (x - pos c i) (pos c b - pos c i) + crs (pos c a - pos c i) (x - pos c i) +
        crs (pos c a - pos c b) (pos c i) := by
    intro x; simp [crs]; ring
  unfold Corner
  refine not_mem_hull_of_lex (crsL (pos c a - pos c b)) (crsL (pos c b - pos c i)) ?_
  rintro _ ⟨l, hl, rfl⟩
  rw [lS, lS, lX, lX, (step_goes h hs j).1 hjc]
  by_cases hli : l = i
  · right
    rw [hli]
    exact ⟨by linarith, by linarith⟩
  by_cases hlc : Corner c l
  · left
    have := corner_above h n hli hlc ((step_goes h hs l).2 hlc)
    linarith
  rw [(step_goes h hs l).1 hlc]
  rcases (hlow l hli hlc).lt_or_eq with h1 | h1
  · left; linarith
  right
  refine ⟨by linarith, ?_⟩
  have h2 := hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlc, h1.symm⟩)
  rcases h2.lt_or_eq with h3 | h3
  · linarith
  -- equal coordinates: the same robot
  refine absurd (h.inj ?_) hl
  have e1 := frame_eq (pos c i) (pos c a) (pos c b) (pos c l)
  have e2 := frame_eq (pos c i) (pos c a) (pos c b) (pos c j)
  rw [h3, show crs (pos c a - pos c i) (pos c l - pos c i) =
    crs (pos c a - pos c i) (pos c j - pos c i) by linarith, ← e2] at e1
  exact sub_left_injective (smul_right_injective P n.area.ne' e1)

end TwoCls

/-- **O6, a move onto a corner line segment makes a new corner**, whatever the other robots do in the
round, for the repaired program and its invariant (both ours, not the printed algorithm of
[Aljohani2018Faults]). -/
theorem cls_step : ClsStep := fun _ _ _ h hs ⟨_, hi, hm⟩ => TwoCls.cls_new h hs hi hm

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
