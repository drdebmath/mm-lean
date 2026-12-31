module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoSight

@[expose] public section

/-!
# [Bose2020Fat] Stage 2 for the repaired program: the pattern from a leader configuration

Hub task 6932 (`StageTwoTwo` of the design 6920).  **The rule and its invariant are our own
(repaired) Stage 2, not the printed Algorithm 4**; no survey row is booked here.  The model is
that of `ProtocolTwo`: ASYNC, unit discs, boundary sight, non-rigid moves with `δ = 1`, one-axis
frames of scale `1` chosen again at every *Look*.

*Rule* (`stageRule`), in coordinates relative to the leader: height above it, on the side of the
`off` robots, and offset to its right.  The targets (`Targets`) are a similar copy of the pattern
computed from the pattern alone: heights with gaps at least `4`, target `0` the highest and level
with the leader, and `height + offset ≥ 4`.
* An `off` robot that sees the leader stays if it sees a `terminal` robot, or an `off` robot that is
  lower, or level and further left.  Otherwise it goes down to height `2`, right to offset `2`, and
  then, with light `terminal`, straight to the next target.
* A `terminal` (travelling) robot goes to the next target and turns `done` there.  The next target
  is the one above the highest `done` robot in sight, so the targets are filled from the lowest up.
* The leader stays until it sees a `done` robot at the depth of target `1`, which is filled last;
  then it moves horizontally to target `0`.  So it is strictly leftmost while an `off` robot exists.

*Differences from the printed Algorithm 4* (p. 9; App. B, pp. 18-19): the robots do not line up on
the line of the leader first; the targets are filled from the lowest up, not from the top down; the
light `terminal` marks the travelling robot; the leader keeps the light `leader`.

*Invariant* (`Inv`, `Base`): the targets above `k` hold the `done` robots, one mover `r` is on its
way (`Way`), and every other robot rests; `Last` is the invariant of the move of the leader.

Helpers are in the namespace `Stage2`, the result in `Two`.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2020Fat §3.4 p.8, embedding of the pattern | `Targets`, `exists_targets`, `tgt` | PROVED (hypothesis: `F.Nodup`; our own embedding) |
| Bose2020Fat Algorithm 4 p.9 | `offRule`, `travelRule`, `leadRule`, `stageRule`, `stageTwoRule` | DEFINED (our own rule) |
| sight in Stage 2 (ours) | `sees_lower`, `sees_level`, `sees_travel`, `lowest_sees_leader`, `travel_sees_leader`, `travel_sees_done` | PROVED (hypotheses on the positions in each statement) |
| one event keeps the invariant (ours) | `Inv.step`, `Last.step` | PROVED (hypotheses: `F.card = n`, `3 ≤ n`) |
| Bose2020Fat Thm 7 p.18, for our program | `stageTwoTwo : StageTwoTwo` | PROVED for the repaired program (hypotheses, all in `StageTwoTwo`: `F.card = n`, `3 ≤ n`, `F.Nodup`, `FatRun`, `OneAxisUnit`, `LeaderBoundary` and `Fresh` at the start) |
| Bose2020Fat Algorithm 4 and Thm 7 as printed | | NOT STATED |

**Tests** (evidence, not proof; notes of hub task 6932): random adversary with held *Looks*,
reflected frames and non-rigid stops for 3, 4, 5 and 7 robots, no failure.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

namespace Stage2

/-! ## The targets -/

/-- The targets of Stage 2, relative to the leader (`T j 0` is the height above the leader, `T j 1`
the offset along the agreed axis): a similar copy of the pattern, sorted by height with gaps at
least `4`, the topmost at the height of the leader, all to the right of the line
`height + offset = 4`. -/
structure Targets (F : Multiset P) (T : ℕ → P) : Prop where
  top : T 0 0 = 0
  gap : ∀ i j, i < j → j < F.card → T j 0 + 4 ≤ T i 0
  right : ∀ j, j < F.card → 4 ≤ T j 0 + T j 1
  sim : ∃ σ, Specs.IsSimilarity σ ∧ F.map σ = (Multiset.range F.card).map T

private theorem sq_dist2 (p q : P) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 :=
  Shared.dist_sq_coordinates p q

/-- Points with distinct heights `f` can be listed by decreasing height. -/
private theorem exists_sorted (f : P → ℝ) : ∀ (n : ℕ) (S : Multiset P), S.card = n → S.Nodup →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → f p ≠ f q) →
    ∃ T : ℕ → P, S = (Multiset.range n).map T ∧ ∀ i j, i < j → j < n → f (T j) < f (T i) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ _
    exact ⟨fun _ => 0, by simpa using hS, fun i j _ h => by omega⟩
  | succ n ih =>
    intro S hS hnd hf
    have hne : S.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < S.card)
      exact ⟨x, by simpa using hx⟩
    obtain ⟨m, hm, hmin⟩ := S.toFinset.exists_min_image f hne
    have hmS : m ∈ S := by simpa using hm
    obtain ⟨T, hT, hord⟩ := ih (S.erase m) (by rw [Multiset.card_erase_of_mem hmS, hS]; rfl)
      (hnd.erase m) fun p hp q hq =>
        hf p (Multiset.mem_of_mem_erase hp) q (Multiset.mem_of_mem_erase hq)
    refine ⟨fun k => if k = n then m else T k, ?_, fun i j hij hj => ?_⟩
    · rw [Multiset.range_succ, Multiset.map_cons, ite_eq_left rfl]
      have : (Multiset.range n).map (fun k => if k = n then m else T k) =
          (Multiset.range n).map T :=
        Multiset.map_congr rfl fun k hk => ite_eq_right (by have := Multiset.mem_range.1 hk; omega)
      rw [this, ← hT, Multiset.cons_erase hmS]
    · have hi : i ≠ n := by omega
      simp only [ite_eq_right hi]
      split_ifs with h
      · have hTi : T i ∈ S.erase m := by
          rw [hT]; exact Multiset.mem_map_of_mem T (Multiset.mem_range.2 (by omega))
        have h1 : T i ≠ m := fun e => by
          rw [e] at hTi; exact (hnd.notMem_erase) hTi
        have h2 := Multiset.mem_of_mem_erase hTi
        exact lt_of_le_of_ne (hmin _ (by simpa using h2)) (hf m hmS _ h2 h1.symm)
      · exact hord i j hij (by omega)

/-- Every pattern without multiplicity has targets. -/
theorem exists_targets {F : Multiset P} (hF : F.Nodup) : ∃ T, Targets F T := by
  -- a direction in which no two pattern points are level
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    ((F.toFinset ×ˢ F.toFinset).image fun r => -(r.1 0 - r.2 0) / (r.1 1 - r.2 1))
  have hf : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → p 0 + m * p 1 ≠ q 0 + m * q 1 := by
    intro p hp q hq hpq he
    by_cases h1 : p 1 = q 1
    · exact hpq (ext2 (by rw [h1] at he; linarith) h1)
    · refine hm (Finset.mem_image.2 ⟨(p, q), by simp [hp, hq], ?_⟩)
      have : p 1 - q 1 ≠ 0 := sub_ne_zero.2 h1
      rw [div_eq_iff this]; linarith
  obtain ⟨T, hT, hord⟩ := exists_sorted (fun p => p 0 + m * p 1) _ F rfl hF hf
  obtain ⟨M, hM⟩ := ((Finset.range F.card ×ˢ Finset.range F.card).image fun r =>
    4 / ((T r.1 0 + m * T r.1 1) - (T r.2 0 + m * T r.2 1))).exists_le
  set r := max M 1 with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  set h0 := r * (T 0 0 + m * T 0 1) with hh0
  obtain ⟨s, hs⟩ := ((Finset.range F.card).image fun j =>
    4 - (r * (T j 0 + m * T j 1) - h0) - r * (T j 1 - m * T j 0)).exists_le
  let σ : P → P := fun p => pt2 (r * (p 0 + m * p 1) - h0) (r * (p 1 - m * p 0) + s)
  have s0 : ∀ p, σ p 0 = r * (p 0 + m * p 1) - h0 := fun _ => rfl
  have s1 : ∀ p, σ p 1 = r * (p 1 - m * p 0) + s := fun _ => rfl
  refine ⟨fun j => σ (T j), ?_, fun i j hij hj => ?_, fun j hj => ?_, σ, ⟨r * √(1 + m ^ 2),
    by positivity, fun x y => ?_⟩, ?_⟩
  · simp only [s0, hh0]; ring
  · have h1 := hM _ (Finset.mem_image.2 ⟨(i, j), by simp; omega, rfl⟩)
    have h2 := hord i j hij hj
    simp only at h1 h2
    have h3 := (div_le_iff₀ (by linarith)).1 (h1.trans (le_max_left M 1))
    simp only [s0]; rw [← hr] at h3; linarith
  · have h1 := hs _ (Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩)
    simp only [s0, s1]; linarith
  · refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_dist2, sq_dist2]
    simp only [s0, s1]; ring
  · conv_lhs => rw [hT]
    rw [Multiset.map_map]; rfl

/-- The targets used by the program. -/
def tgt (F : Multiset P) : ℕ → P := if h : F.Nodup then (exists_targets h).choose else fun _ => 0

/-- The chosen targets have the properties of `Targets`. -/
theorem tgt_spec {F : Multiset P} (h : F.Nodup) : Targets F (tgt F) := by
  unfold tgt; rw [dite_eq_left h]; exact (exists_targets h).choose_spec

/-! ## The rule -/

/-- The point at height `w 0` above and offset `w 1` right of `L`, where `e = ± 1` says which side
is up. -/
def fromL (L : P) (e : ℝ) (w : P) : P := pt2 (L 0 + e * w 0) (L 1 + w 1)

/-- The position of the robot with light `leader` in sight. -/
def leadPos {n : ℕ} (v : FView n) : P :=
  if h : ∃ q ∈ lights v, q.2 = leader then h.choose.1 else v.own

/-- The index of the next target: one less than that of the highest `done` robot in sight. -/
def nextIdx {n : ℕ} (T : ℕ → P) (N : ℕ) (L : P) (e : ℝ) (v : FView n) : ℕ :=
  if h : ∃ j, 1 ≤ j ∧ j < N ∧ (fromL L e (T j), done) ∈ lights v then Nat.find h - 1 else N - 1

/-- An `off` robot that sees the leader: only the lowest (then leftmost) one moves, down to height
`2`, then right to offset `2`, then with light `terminal` to the next target. -/
def offRule {n : ℕ} (T : ℕ → P) (N : ℕ) (L : P) (v : FView n) : Fin 10 × P :=
  let e : ℝ := if L 0 < v.own 0 then 1 else -1
  if ∃ q ∈ lights v, q.2 = terminal ∨ (q.2 = off ∧ (e * (q.1 0 - L 0) < e * (v.own 0 - L 0) ∨
      (q.1 0 = v.own 0 ∧ q.1 1 < v.own 1))) then stay v
  else if 2 < e * (v.own 0 - L 0) then (off, pt2 (L 0 + 2 * e) (v.own 1))
  else if v.own 1 - L 1 < 2 then (off, pt2 (v.own 0) (L 1 + 2))
  else (terminal, fromL L e (T (nextIdx T N L e v)))

/-- Which side is up for a travelling robot: away from the `done` robots, towards the `off` ones. -/
def upSign {n : ℕ} (L : P) (v : FView n) : ℝ :=
  if ∃ q ∈ lights v, (q.2 = done ∧ q.1 0 < L 0) ∨ (q.2 = off ∧ L 0 < q.1 0) then 1 else -1

/-- A travelling robot (light `terminal`) goes to the next target and turns `done` there. -/
def travelRule {n : ℕ} (T : ℕ → P) (N : ℕ) (L : P) (v : FView n) : Fin 10 × P :=
  let D := fromL L (upSign L v) (T (nextIdx T N L (upSign L v) v))
  if v.own = D then (done, v.own) else (terminal, D)

/-- The leader waits for the target `1` to be filled and then moves horizontally to target `0`. -/
def leadRule {n : ℕ} (T : ℕ → P) (v : FView n) : Fin 10 × P :=
  if h : ∃ q ∈ lights v, q.2 = done ∧ |q.1 0 - v.own 0| = -(T 1 0) then
    (leader, pt2 (v.own 0) (h.choose.1 1 + (T 0 1 - T 1 1))) else stay v

/-- **Stage 2 of our repaired program** (after Algorithm 4 of [Bose2020Fat]). -/
def stageRule {n : ℕ} (T : ℕ → P) (N : ℕ) (v : FView n) : Fin 10 × P :=
  if light v = leader then leadRule T v
  else if light v = off ∧ sees v leader then offRule T N (leadPos v) v
  else if light v = terminal ∧ sees v leader then travelRule T N (leadPos v) v
  else stay v

/-- The Stage 2 rule for a pattern. -/
def stageTwoRule : PatternRule := fun F v => stageRule (tgt F) F.card v

/-! ## Coordinates relative to the leader -/

/-- Height above and offset right of `L`. -/
def rel (L : P) (e : ℝ) (x : P) : P := pt2 (e * (x 0 - L 0)) (x 1 - L 1)

@[simp] theorem rel_zero (L : P) (e : ℝ) (x : P) : rel L e x 0 = e * (x 0 - L 0) := rfl
@[simp] theorem rel_one (L : P) (e : ℝ) (x : P) : rel L e x 1 = x 1 - L 1 := rfl
@[simp] theorem fromL_zero (L : P) (e : ℝ) (x : P) : fromL L e x 0 = L 0 + e * x 0 := rfl
@[simp] theorem fromL_one (L : P) (e : ℝ) (x : P) : fromL L e x 1 = L 1 + x 1 := rfl
@[simp] theorem pt2_zero (y x : ℝ) : pt2 y x 0 = y := rfl
@[simp] theorem pt2_one (y x : ℝ) : pt2 y x 1 = x := rfl

section Rel
variable {L : P} {e : ℝ} (he : e = 1 ∨ e = -1)
include he

/-- `fromL` undoes `rel`. -/
theorem fromL_rel (x : P) : fromL L e (rel L e x) = x :=
  ext2 (by rcases he with rfl | rfl <;> simp) (by simp)

/-- `rel` undoes `fromL`. -/
theorem rel_fromL (x : P) : rel L e (fromL L e x) = x :=
  ext2 (by rcases he with rfl | rfl <;> simp) (by simp)

/-- `fromL` is injective. -/
theorem fromL_inj {x y : P} (h : fromL L e x = fromL L e y) : x = y := by
  rw [← rel_fromL he (L := L) x, h, rel_fromL he]

/-- Relative coordinates keep distances. -/
theorem dist_rel (x y : P) : dist (rel L e x) (rel L e y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [sq_dist2, sq_dist2]
  rw [rel_zero, rel_zero, rel_one, rel_one]
  rcases he with rfl | rfl <;> ring

/-- `fromL` keeps distances. -/
theorem dist_fromL (x y : P) : dist (fromL L e x) (fromL L e y) = dist x y := by
  rw [← dist_rel he (L := L), rel_fromL he, rel_fromL he]
end Rel

/-- A point of a segment from its coordinates. -/
private theorem mem_seg {p q x : P} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hx : ∀ k, x k = p k + s * (q k - p k)) : x ∈ segment ℝ p q :=
  ⟨1 - s, s, by linarith, h0, by ring, by
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx k]; ring⟩

/-- Relative coordinates map segments to segments. -/
theorem rel_mem_segment {L : P} {e : ℝ} {p q x : P} (h : x ∈ segment ℝ p q) :
    rel L e x ∈ segment ℝ (rel L e p) (rel L e q) := by
  obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord h
  refine mem_seg h0 h1 fun k => ?_
  fin_cases k
  · simp only [Fin.zero_eta, rel_zero, hx]; ring
  · simp only [Fin.mk_one, rel_one, hx]; ring

/-- Sight does not change under a distance-preserving affine map `f` with right inverse `f'`. -/
private theorem sees_of_iso {n : ℕ} {c : Config n} {i j : Fin n} (f f' : P → P)
    (hd : ∀ x y, dist (f x) (f y) = dist x y) (hff : ∀ x, f (f' x) = x)
    (hs : ∀ p q x, x ∈ segment ℝ p q → f x ∈ segment ℝ (f p) (f q))
    (h : SeesFatBoundary (fun l => f (c l)) i j) : SeesFatBoundary c i j := by
  obtain ⟨p, hp, q, hq, hl⟩ := h
  refine ⟨f' p, ?_, f' q, ?_, fun l hi hj => Set.eq_empty_iff_forall_notMem.2 ?_⟩
  · rw [Metric.mem_sphere] at hp ⊢; rw [← hd, hff]; exact hp
  · rw [Metric.mem_sphere] at hq ⊢; rw [← hd, hff]; exact hq
  · rintro x ⟨hx, hxl⟩
    have h1 := hs _ _ _ hx
    rw [hff, hff] at h1
    refine Set.eq_empty_iff_forall_notMem.1 (hl l hi hj) (f x) ⟨h1, ?_⟩
    rw [Metric.mem_closedBall] at hxl ⊢; rw [hd]; exact hxl

/-- Sight is the same in relative coordinates. -/
theorem sees_rel {n : ℕ} {c : Config n} {i j : Fin n} {L : P} {e : ℝ} (he : e = 1 ∨ e = -1) :
    SeesFatBoundary (fun l => rel L e (c l)) i j ↔ SeesFatBoundary c i j := by
  constructor
  · exact sees_of_iso _ (fromL L e) (dist_rel he) (rel_fromL he) fun _ _ _ => rel_mem_segment
  · intro h
    refine sees_of_iso (fromL L e) (rel L e) (dist_fromL he) (fromL_rel he) (fun p q x hx => ?_)
      (by simpa only [fromL_rel he] using h)
    obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord hx
    refine mem_seg h0 h1 fun k => ?_
    fin_cases k <;> simp [hx] <;> ring

/-! ## Sight in Stage 2 -/

section Sight
variable {n : ℕ} {c : Config n}

/-- Sight along a segment given in coordinates. -/
private theorem sees_of_path {i j : Fin n} (p q : P)
    (hp : (p 0 - c i 0) ^ 2 + (p 1 - c i 1) ^ 2 = 1)
    (hq : (q 0 - c j 0) ^ 2 + (q 1 - c j 1) ^ 2 = 1)
    (h : ∀ l, l ≠ i → l ≠ j → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      1 < (p 0 + s * (q 0 - p 0) - c l 0) ^ 2 + (p 1 + s * (q 1 - p 1) - c l 1) ^ 2) :
    SeesFatBoundary c i j := by
  have key : ∀ x y : P, (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 → x ∈ Metric.sphere y 1 :=
    fun x y h => by
      rw [Metric.mem_sphere]
      have h1 := sq_dist2 x y
      rw [h] at h1
      nlinarith [dist_nonneg (x := x) (y := y)]
  refine ⟨p, key _ _ hp, q, key _ _ hq, fun l hi hj => Set.eq_empty_iff_forall_notMem.2 ?_⟩
  rintro x ⟨hx, hxl⟩
  obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord hx
  have h2 := h l hi hj s h0 h1
  rw [← hx 0, ← hx 1, ← sq_dist2] at h2
  have h3 := Metric.mem_closedBall.1 hxl
  nlinarith [dist_nonneg (x := x) (y := c l)]

private theorem sees_comm {i j : Fin n} (h : SeesFatBoundary c i j) : SeesFatBoundary c j i := by
  obtain ⟨p, hp, q, hq, hl⟩ := h
  exact ⟨q, hq, p, hp, fun l h1 h2 => by rw [segment_symm]; exact hl l h2 h1⟩

private theorem swap_dist (x y : P) : dist (pt2 (x 1) (x 0)) (pt2 (y 1) (y 0)) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [sq_dist2, sq_dist2]; simp; ring

/-- A robot above height `2` with some robot lower than it but above height `0` sees such a
robot. -/
theorem sees_lower (hc : FatConfig c) {i j : Fin n} (hi : 2 < c i 0) (hj0 : 0 < c j 0)
    (hj : c j 0 < c i 0) : ∃ m, (0 < c m 0 ∧ c m 0 < c i 0) ∧ SeesFatBoundary c i m := by
  obtain ⟨X, h1, h2⟩ := exists_between
    (show max 1 (c i 0 - c j 0 - 1) < min (c i 0 - 1) (c i 0 - c j 0 + 1) from
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h2
  have hc' : FatConfig fun l => pt2 (c l 1) (c l 0) := fun a b hab => by
    rw [swap_dist]; exact hc a b hab
  obtain ⟨m, hm, hs⟩ := sees_first_blocker hc' (i := i) (j := j) (d := -1) (X := X)
    (Or.inr rfl) (fun l => 0 < c l 0 ∧ c l 0 < c i 0) h3
    (fun h => by rw [h] at hj; exact lt_irrefl _ hj)
    (abs_lt.2 ⟨by simp only [pt2_one]; linarith, by simp only [pt2_one]; linarith⟩)
    fun l _ hl => by
      simp only [pt2_one]
      rcases le_or_gt (c l 0) 0 with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith [not_lt.1 fun h' => hl ⟨h, h'⟩])
  refine ⟨m, hm, sees_of_iso (fun x => pt2 (x 1) (x 0)) (fun x => pt2 (x 1) (x 0)) swap_dist
    (fun x => ext2 rfl rfl) (fun p q x hx => ?_) hs⟩
  obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord hx
  refine mem_seg h0 h1 fun k => ?_
  fin_cases k <;> simp [hx]

/-- A robot sees its nearest level robot on the left when nobody else is just below. -/
theorem sees_level {i j : Fin n} (hij : c j 0 = c i 0) (hx : c j 1 < c i 1)
    (h : ∀ l, l ≠ i → l ≠ j → c l 0 < c i 0 - 2 ∨ c i 0 < c l 0 ∨
      (c l 0 = c i 0 ∧ (c l 1 < c j 1 ∨ c i 1 < c l 1))) : SeesFatBoundary c i j := by
  refine sees_of_path (pt2 (c i 0 - 1) (c i 1)) (pt2 (c i 0 - 1) (c j 1)) (by simp)
    (by simp [hij]) fun l h1 h2 s s0 s1 => ?_
  simp only [pt2_zero, pt2_one]
  have a1 : 0 ≤ s * (c i 1 - c j 1) := mul_nonneg s0 (by linarith)
  have a2 : 0 ≤ (1 - s) * (c i 1 - c j 1) := mul_nonneg (by linarith) (by linarith)
  rcases h l h1 h2 with h | h | ⟨h, h' | h'⟩
  · nlinarith [sq_nonneg (c i 1 + s * (c j 1 - c i 1) - c l 1)]
  · nlinarith [sq_nonneg (c i 1 + s * (c j 1 - c i 1) - c l 1)]
  · have : 0 < c i 1 + s * (c j 1 - c i 1) - c l 1 := by nlinarith
    rw [h]; nlinarith [pow_pos this 2]
  · have : 0 < c l 1 - (c i 1 + s * (c j 1 - c i 1)) := by nlinarith
    rw [h]; nlinarith [pow_pos this 2]

/-- A lowest waiting robot `i` and a travelling robot `j` see each other. -/
theorem sees_travel {i j : Fin n} (hi : 4 ≤ c i 0) (hi1 : 0 < c i 1) (hj : c j 0 ≤ 2)
    (hj1 : 4 ≤ c j 0 + c j 1) (h : ∀ l, l ≠ i → l ≠ j → (c l 0 = 0 ∧ c l 1 = 0) ∨
      c i 0 < c l 0 ∨ (c l 0 = c i 0 ∧ c l 1 ≠ c i 1) ∨ c l 0 ≤ c j 0 - 2) :
    SeesFatBoundary c i j := by
  refine sees_of_path (pt2 (c i 0 - 1) (c i 1)) (pt2 (c j 0) (c j 1 - 1)) (by simp) (by simp)
    fun l h1 h2 s s0 s1 => ?_
  simp only [pt2_zero, pt2_one]
  have a1 : 0 ≤ (1 - s) * (c i 0 - 1 - c j 0) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ s * (c i 0 - 1 - c j 0) := mul_nonneg s0 (by linarith)
  set y := c i 0 - 1 + s * (c j 0 - (c i 0 - 1)) with hy
  set x := c i 1 + s * (c j 1 - 1 - c i 1) with hx
  have y1 : y ≤ c i 0 - 1 := by nlinarith
  have y2 : c j 0 ≤ y := by nlinarith
  rcases h l h1 h2 with ⟨e0, e1⟩ | h | ⟨h, hne⟩ | h
  · have : 3 ≤ y + x := by
      have b1 := mul_nonneg (sub_nonneg.2 s1) (show (0:ℝ) ≤ c i 0 - 1 + c i 1 - 3 by linarith)
      have b2 := mul_nonneg s0 (show (0:ℝ) ≤ c j 0 + (c j 1 - 1) - 3 by linarith)
      rw [hy, hx]; nlinarith
    rw [e0, e1]; nlinarith [sq_nonneg (y - x)]
  · nlinarith [sq_nonneg (x - c l 1)]
  · rcases s0.eq_or_lt with h0 | h0
    · have : x = c i 1 := by rw [hx, ← h0]; ring
      have hy' : y = c i 0 - 1 := by rw [hy, ← h0]; ring
      rw [this, hy', h]
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)
      nlinarith
    · have : y < c i 0 - 1 := by nlinarith [mul_pos h0 (show 0 < c i 0 - 1 - c j 0 by linarith)]
      nlinarith [sq_nonneg (x - c l 1)]
  · nlinarith [sq_nonneg (x - c l 1)]

/-- The lowest `off` robot sees the leader at the origin. -/
theorem lowest_sees_leader {i a : Fin n} (ha0 : c a 0 = 0) (ha1 : c a 1 = 0) (hi : 2 ≤ c i 0)
    (h : ∀ l, l ≠ i → l ≠ a → (4 ≤ c l 0 ∧ (c i 0 < c l 0 ∨ (c l 0 = c i 0 ∧ c l 1 ≠ c i 1))) ∨
      c l 0 ≤ -4) : SeesFatBoundary c i a := by
  refine sees_of_path (pt2 (c i 0 - 1) (c i 1)) (pt2 1 0) (by simp) (by simp [ha0, ha1])
    fun l h1 h2 s s0 s1 => ?_
  simp only [pt2_zero, pt2_one]
  have a1 : 0 ≤ (1 - s) * (c i 0 - 2) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ s * (c i 0 - 2) := mul_nonneg s0 (by linarith)
  set y := c i 0 - 1 + s * (1 - (c i 0 - 1)) with hy
  set x := c i 1 + s * (0 - c i 1) with hx
  have y1 : y ≤ c i 0 - 1 := by nlinarith
  have y2 : 1 ≤ y := by nlinarith
  rcases h l h1 h2 with ⟨h4, h | ⟨h, hne⟩⟩ | h
  · nlinarith [sq_nonneg (x - c l 1)]
  · rcases s0.eq_or_lt with h0 | h0
    · have : x = c i 1 := by rw [hx, ← h0]; ring
      have hy' : y = c i 0 - 1 := by rw [hy, ← h0]; ring
      rw [this, hy', h]
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)
      nlinarith
    · have : y < c i 0 - 1 := by nlinarith [mul_pos h0 (show 0 < c i 0 - 2 by linarith)]
      nlinarith [sq_nonneg (x - c l 1)]
  · nlinarith [sq_nonneg (x - c l 1)]

/-- A travelling robot sees the leader at the origin. -/
theorem travel_sees_leader {i a : Fin n} (ha0 : c a 0 = 0) (ha1 : c a 1 = 0) (hi : c i 0 ≤ 2)
    (h : ∀ l, l ≠ i → l ≠ a → 4 ≤ c l 0 ∨ (c l 0 ≤ -4 ∧ c l 0 ≤ c i 0 - 4)) :
    SeesFatBoundary c i a := by
  refine sees_of_path (pt2 (c i 0) (c i 1 - 1)) (pt2 0 1) (by simp) (by simp [ha0, ha1])
    fun l h1 h2 s s0 s1 => ?_
  simp only [pt2_zero, pt2_one]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (sq_nonneg _))
  have e : c i 0 + s * (0 - c i 0) = (1 - s) * c i 0 := by ring
  rw [e]
  have b := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 - s by linarith)
  rcases h l h1 h2 with h | ⟨h, h'⟩
  · nlinarith
  · have b' := mul_le_mul_of_nonneg_left (show c l 0 + 4 ≤ c i 0 by linarith)
      (show 0 ≤ 1 - s by linarith)
    have b'' := mul_nonneg s0 (show 0 ≤ -(c l 0 + 4) by linarith)
    nlinarith

/-- A robot on its way to the next target sees the highest `done` robot. -/
theorem travel_sees_done {i j : Fin n} (hi : c i 0 ≤ 2) (hi1 : 4 ≤ c i 0 + c i 1)
    (hj : 4 ≤ c j 0 + c j 1) (hij : c j 0 + 4 ≤ c i 0)
    (h : ∀ l, l ≠ i → l ≠ j → (c l 0 = 0 ∧ c l 1 = 0) ∨ 4 ≤ c l 0 ∨ c l 0 + 4 ≤ c j 0) :
    SeesFatBoundary c i j := by
  refine sees_of_path (pt2 (c i 0) (c i 1 - 1)) (pt2 (c j 0 + 1) (c j 1)) (by simp) (by simp)
    fun l h1 h2 s s0 s1 => ?_
  simp only [pt2_zero, pt2_one]
  have a1 : 0 ≤ (1 - s) * (c i 0 - (c j 0 + 1)) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ s * (c i 0 - (c j 0 + 1)) := mul_nonneg s0 (by linarith)
  set y := c i 0 + s * (c j 0 + 1 - c i 0) with hy
  set x := c i 1 - 1 + s * (c j 1 - (c i 1 - 1)) with hx
  have y1 : y ≤ c i 0 := by nlinarith
  have y2 : c j 0 + 1 ≤ y := by nlinarith
  rcases h l h1 h2 with ⟨e0, e1⟩ | h | h
  · have : 3 ≤ y + x := by
      have b1 := mul_nonneg (sub_nonneg.2 s1) (show (0:ℝ) ≤ c i 0 + (c i 1 - 1) - 3 by linarith)
      have b2 := mul_nonneg s0 (show (0:ℝ) ≤ c j 0 + 1 + c j 1 - 3 by linarith)
      rw [hy, hx]; nlinarith
    rw [e0, e1]; nlinarith [sq_nonneg (y - x)]
  · nlinarith [sq_nonneg (x - c l 1)]
  · nlinarith [sq_nonneg (x - c l 1)]

end Sight

/-! ## The run in coordinates relative to the leader -/

/-- What the view `v` of robot `i` contains, in the coordinates of the start of the leader: `L` is
the local image of the origin and `e` the local direction *up*. -/
structure Eye {n : ℕ} (C : Config n) (lt : Fin n → Fin 10) (i : Fin n) (v : FView 0) (L : P)
    (e : ℝ) : Prop where
  sg : e = 1 ∨ e = -1
  own : v.own = fromL L e (C i)
  col : light v = lt i
  mem : ∀ q, q ∈ lights v ↔ ∃ j, j ≠ i ∧ SeesFatBoundary C i j ∧ q = (fromL L e (C j), lt j)

/-- `z` is a possible stopping point of a non-rigid move (`δ = 1`) from `p` to `d`. -/
def Stops (p d z : P) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (s = 1 ∨ 1 ≤ s * dist p d) ∧ ∀ k, z k = p k + s * (d k - p k)

/-- A move to the own position stays there. -/
theorem Stops.self {p z : P} (h : Stops p p z) : z = p := by
  obtain ⟨s, -, -, -, h⟩ := h
  exact ext2 (by rw [h 0]; ring) (by rw [h 1]; ring)

/-- A state in relative coordinates: positions, lights, and the pending light and stopping point of
every robot that is not idle. -/
structure ASt (n : ℕ) where
  C : Config n
  lt : Fin n → Fin 10
  pend : Fin n → Option (Fin 10 × P)

/-- One event in relative coordinates: a *Look* fixes the light and stopping point; the other events
of a cycle move the robot towards that point under that light. -/
def AStep {n : ℕ} (p2 : PatternRule) (F : Multiset P) (A A' : ASt n) : Prop :=
  A' = A ∨ ∃ i,
    (A.pend i = none ∧ ∃ ℓ w, A' = ⟨A.C, A.lt, Function.update A.pend i (some (ℓ, w))⟩ ∧
      ∃ v L e, Eye A.C A.lt i v L e ∧ ∀ ℓ' d,
        dispatchTwo p2 stageTwoRule F v = (ℓ', fromL L e d) → ℓ = ℓ' ∧ Stops (A.C i) d w) ∨
    ∃ ℓ w q, A.pend i = some (ℓ, w) ∧ q ∈ segment ℝ (A.C i) w ∧
      A'.C = Function.update A.C i q ∧ A'.lt = Function.update A.lt i ℓ ∧
      (A'.pend = Function.update A.pend i (some (ℓ, w)) ∨
        (q = w ∧ A'.pend = Function.update A.pend i none))

/-- The part of `Targets` that the run uses. -/
structure Tg (n : ℕ) (T : ℕ → P) : Prop where
  top : T 0 0 = 0
  gap : ∀ i j, i < j → j < n → T j 0 + 4 ≤ T i 0
  right : ∀ j, j < n → 4 ≤ T j 0 + T j 1

/-- Every target but `0` is at least `4` below the leader. -/
theorem Tg.neg {n : ℕ} {T : ℕ → P} (h : Tg n T) {j : ℕ} (h1 : 1 ≤ j) (hj : j < n) :
    T j 0 ≤ -4 := by
  have := h.gap 0 j h1 hj; rw [h.top] at this; linarith

/-- Targets at one height are equal. -/
theorem Tg.inj {n : ℕ} {T : ℕ → P} (h : Tg n T) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : T i 0 = T j 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · have := h.gap i j h' hj; linarith
  · exact h'
  · have := h.gap j i h' hi; linarith

/-- **The configurations of Stage 2 with `k` targets still to fill** besides target `0`: `a` is the
leader at the origin, the targets above `k` hold the `done` robots, and `r` is the mover. -/
structure Base {n : ℕ} (T : ℕ → P) (k : ℕ) (a r : Fin n) (C : Config n) (lt : Fin n → Fin 10) :
    Prop where
  tg : Tg n T
  hk : 1 ≤ k
  fat : FatConfig C
  la : lt a = leader
  a0 : C a 0 = 0
  a1 : C a 1 = 0
  ra : r ≠ a
  dn : ∀ i, lt i = done → ∃ j, k < j ∧ j < n ∧ C i = T j
  full : ∀ j, k < j → j < n → ∃ i, lt i = done ∧ C i = T j
  rest : ∀ i, i ≠ a → i ≠ r → lt i = done ∨ (lt i = off ∧ 4 ≤ C i 0 ∧ 0 < C i 1)
  cnt : (Finset.univ.filter fun i => lt i = done).card + k + 1 = n
  mov : (lt r = off ∧ 0 < C r 1 ∧ 2 ≤ C r 0 ∧ ∀ i, i ≠ a → i ≠ r → lt i = off →
      C r 0 < C i 0 ∨ (C r 0 = C i 0 ∧ C r 1 < C i 1)) ∨
    (lt r = terminal ∧ T k 0 ≤ C r 0 ∧ C r 0 ≤ 2 ∧ 4 ≤ C r 0 + C r 1)

/-- The pending actions that the mover at `p` with light `l` may hold. -/
def Way (T : ℕ → P) (k : ℕ) (p : P) (l ℓ : Fin 10) (w : P) : Prop :=
  (l = off ∧ ℓ = off ∧ 2 ≤ w 0 ∧ w 0 ≤ p 0 ∧ p 1 ≤ w 1 ∧ (w 1 = p 1 ∨ p 0 = 2)) ∨
  (ℓ = terminal ∧ T k 0 ≤ w 0 ∧ w 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ w 0 < 2 ∧ 4 ≤ w 0 + w 1 ∧ 4 ≤ p 0 + p 1) ∨
  (ℓ = done ∧ l = terminal ∧ w = p ∧ p = T k)

/-- **The invariant of Stage 2** while an `off` or travelling robot exists. -/
structure Inv {n : ℕ} (T : ℕ → P) (k : ℕ) (a r : Fin n) (A : ASt n) : Prop where
  base : Base T k a r A.C A.lt
  still : ∀ i, i ≠ r → ∀ ℓ w, A.pend i = some (ℓ, w) → ℓ = A.lt i ∧ w = A.C i
  way : ∀ ℓ w, A.pend r = some (ℓ, w) → Way T k (A.C r) (A.lt r) ℓ w
  low : A.lt r = terminal → A.pend r = none → A.C r 0 < 2

/-- **The invariant of the last move**: every robot but the leader is `done` on its target. -/
structure Last {n : ℕ} (T : ℕ → P) (a : Fin n) (A : ASt n) : Prop where
  tg : Tg n T
  hn : 2 ≤ n
  la : A.lt a = leader
  a0 : A.C a 0 = 0
  dn : ∀ i, i ≠ a → A.lt i = done ∧ ∃ j, 1 ≤ j ∧ j < n ∧ A.C i = T j
  full : ∀ j, 1 ≤ j → j < n → ∃ i, i ≠ a ∧ A.C i = T j
  fat : FatConfig A.C
  still : ∀ i, i ≠ a → ∀ ℓ w, A.pend i = some (ℓ, w) → ℓ = A.lt i ∧ w = A.C i
  way : ∀ ℓ w, A.pend a = some (ℓ, w) → ℓ = leader ∧ w 0 = 0

private theorem fat_ne {n : ℕ} {C : Config n} (h : FatConfig C) {i j : Fin n} (hij : i ≠ j)
    (h0 : C i 0 = C j 0) : C i 1 ≠ C j 1 := fun h1 => by
  have := h i j hij; rw [ext2 h0 h1, dist_self] at this; norm_num at this

private theorem fat_inj {n : ℕ} {C : Config n} (h : FatConfig C) : Function.Injective C :=
  fun i j hij => by
    by_contra hne
    exact fat_ne h hne (by rw [hij]) (by rw [hij])

private theorem two_le_of_sq {x y : P} (h : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :
    2 ≤ dist x y := by
  have := sq_dist2 x y
  nlinarith [dist_nonneg (x := x) (y := y)]

section Looks

variable {n : ℕ} {T : ℕ → P} {k : ℕ} {a r : Fin n} {C : Config n} {lt : Fin n → Fin 10}

/-- There are at most `n - 1` targets left. -/
theorem Base.kn (B : Base T k a r C lt) : k < n := by have := B.cnt; omega

/-- Where a `done` robot stands. -/
theorem Base.doneAt (B : Base T k a r C lt) {i : Fin n} (h : lt i = done) :
    C i 0 + 4 ≤ T k 0 ∧ C i 0 ≤ -4 ∧ 4 ≤ C i 0 + C i 1 := by
  obtain ⟨j, h1, h2, h3⟩ := B.dn i h
  rw [h3]
  exact ⟨B.tg.gap k j h1 h2, B.tg.neg (by have := B.hk; omega) h2, B.tg.right j h2⟩

/-- The four lights of Stage 2. -/
theorem Base.lights (B : Base T k a r C lt) (i : Fin n) :
    lt i = off ∨ lt i = terminal ∨ lt i = leader ∨ lt i = done := by
  by_cases ha : i = a
  · rw [ha, B.la]; simp
  by_cases hr : i = r
  · rw [hr]; rcases B.mov with h | h <;> rw [h.1] <;> simp
  · rcases B.rest i ha hr with h | h
    · rw [h]; simp
    · rw [h.1]; simp

/-- Only `a` has light `leader`. -/
theorem Base.lead (B : Base T k a r C lt) {i : Fin n} (h : lt i = leader) : i = a := by
  by_contra ha
  by_cases hr : i = r
  · rw [hr] at h
    rcases B.mov with h' | h' <;> rw [h'.1] at h <;> exact absurd h (by decide)
  · rcases B.rest i ha hr with h' | h'
    · rw [h'] at h; exact absurd h (by decide)
    · rw [h'.1] at h; exact absurd h (by decide)

/-- An `off` robot other than the mover sees an `off` robot before it, or the travelling robot. -/
theorem Base.sees_before (B : Base T k a r C lt) {i : Fin n} (ha : i ≠ a) (hr : i ≠ r)
    (hi : lt i = off) : ∃ m, m ≠ i ∧ SeesFatBoundary C i m ∧ (lt m = terminal ∨ (lt m = off ∧
      (C m 0 < C i 0 ∨ (C m 0 = C i 0 ∧ C m 1 < C i 1)))) := by
  obtain ⟨-, hi0, hi1⟩ := (B.rest i ha hr).resolve_left (by rw [hi]; decide)
  have hneg : ∀ l, lt l = done → C l 0 ≤ -4 := fun l h => (B.doneAt h).2.1
  by_cases hA : ∃ j, 0 < C j 0 ∧ C j 0 < C i 0
  · obtain ⟨j, hj0, hj⟩ := hA
    obtain ⟨m, ⟨h1, h2⟩, hs⟩ := sees_lower B.fat (by linarith) hj0 hj
    refine ⟨m, fun e => by rw [e] at h2; exact lt_irrefl _ h2, hs, ?_⟩
    rcases B.lights m with h | h | h | h
    · exact Or.inr ⟨h, Or.inl h2⟩
    · exact Or.inl h
    · rw [B.lead h, B.a0] at h1; exact absurd h1 (lt_irrefl _)
    · linarith [hneg m h]
  push Not at hA
  by_cases hr0 : 0 < C r 0
  · -- the mover is level with `i`
    have h1 := hA r hr0
    rcases B.mov with ⟨hro, -, -, hlex⟩ | ⟨-, -, h, -⟩
    swap
    · linarith
    have h2 : C r 0 = C i 0 ∧ C r 1 < C i 1 := by
      rcases hlex i ha hr hi with h | h
      · linarith
      · exact h
    obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun m => lt m = off ∧ C m 0 = C i 0 ∧
      C m 1 < C i 1).exists_max_image (fun m => C m 1) ⟨r, by simp [hro, h2]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
    refine ⟨j, fun e => by rw [e] at hj; exact lt_irrefl _ hj.2.2, ?_, Or.inr ⟨hj.1, Or.inr hj.2⟩⟩
    refine sees_level hj.2.1 hj.2.2 fun l hli hlj => ?_
    rcases B.lights l with h | h | h | h
    · have hl0 : 0 < C l 0 := by
        by_cases hla : l = a
        · rw [hla, B.la] at h; exact absurd h (by decide)
        by_cases hlr : l = r
        · rw [hlr]; exact hr0
        · rcases B.rest l hla hlr with h' | h'
          · rw [h'] at h; exact absurd h (by decide)
          · linarith [h'.2.1]
      rcases (hA l hl0).lt_or_eq with h' | h'
      · exact Or.inr (Or.inl h')
      · refine Or.inr (Or.inr ⟨h'.symm, ?_⟩)
        rcases lt_or_gt_of_ne (fat_ne B.fat hli h'.symm) with h3 | h3
        · exact Or.inl (lt_of_le_of_ne (hmax l ⟨h, h'.symm, h3⟩)
            (fat_ne B.fat hlj (h'.symm.trans hj.2.1.symm)))
        · exact Or.inr h3
    · by_cases hla : l = a
      · rw [hla, B.la] at h; exact absurd h (by decide)
      by_cases hlr : l = r
      · rw [hlr, hro] at h; exact absurd h (by decide)
      · rcases B.rest l hla hlr with h' | h'
        · rw [h'] at h; exact absurd h (by decide)
        · rw [h'.1] at h; exact absurd h (by decide)
    · left; rw [B.lead h, B.a0]; linarith
    · left; linarith [hneg l h]
  · have hrt : lt r = terminal ∧ T k 0 ≤ C r 0 ∧ C r 0 ≤ 2 ∧ 4 ≤ C r 0 + C r 1 := by
      rcases B.mov with h | h
      · linarith [h.2.2.1]
      · exact h
    refine ⟨r, hr.symm, sees_travel hi0 hi1 hrt.2.2.1 hrt.2.2.2 fun l hli hlr => ?_, Or.inl hrt.1⟩
    by_cases hla : l = a
    · left; rw [hla]; exact ⟨B.a0, B.a1⟩
    rcases B.rest l hla hlr with h | h
    · right; right; right; linarith [(B.doneAt h).1, hrt.2.1]
    · rcases (hA l (by linarith [h.2.1])).lt_or_eq with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl ⟨h'.symm, fat_ne B.fat hli h'.symm⟩))

/-- The mover sees the leader. -/
theorem Base.sees_leader (B : Base T k a r C lt) : SeesFatBoundary C r a := by
  rcases B.mov with ⟨-, -, h2, hlex⟩ | ⟨-, h1, h2, -⟩
  · refine lowest_sees_leader B.a0 B.a1 h2 fun l hlr hla => ?_
    rcases B.rest l hla hlr with h | h
    · exact Or.inr (B.doneAt h).2.1
    · refine Or.inl ⟨h.2.1, ?_⟩
      rcases hlex l hla hlr h.1 with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1.symm, h'.2.ne'⟩
  · refine travel_sees_leader B.a0 B.a1 h2 fun l hlr hla => ?_
    rcases B.rest l hla hlr with h | h
    · exact Or.inr ⟨(B.doneAt h).2.1, by linarith [(B.doneAt h).1]⟩
    · exact Or.inl h.2.1

/-- The mover on its way sees the highest `done` robot. -/
theorem Base.sees_next (B : Base T k a r C lt) (h0 : T k 0 ≤ C r 0) (h1 : C r 0 ≤ 2)
    (h2 : 4 ≤ C r 0 + C r 1) (hk : k + 1 < n) :
    ∃ j, j ≠ r ∧ lt j = done ∧ C j = T (k + 1) ∧ SeesFatBoundary C r j := by
  obtain ⟨j, hj, hjT⟩ := B.full (k + 1) (by omega) hk
  have hg := B.tg.gap k (k + 1) (by omega) hk
  have hjr : j ≠ r := fun e => by
    rw [e] at hj; rcases B.mov with h | h <;> rw [h.1] at hj <;> exact absurd hj (by decide)
  refine ⟨j, hjr, hj, hjT, travel_sees_done h1 h2 (by rw [hjT]; exact B.tg.right _ hk)
    (by rw [hjT]; linarith) fun l hlr hlj => ?_⟩
  by_cases hla : l = a
  · left; rw [hla]; exact ⟨B.a0, B.a1⟩
  rcases B.rest l hla hlr with h | h
  · obtain ⟨m, hm1, hm2, hm3⟩ := B.dn l h
    have : m ≠ k + 1 := fun e => hlj (fat_inj B.fat (by rw [hm3, hjT, e]))
    right; right; rw [hm3, hjT]; exact B.tg.gap _ _ (by omega) hm2
  · exact Or.inr (Or.inl h.2.1)

/-- With no `done` robot, the travelling robot sees an `off` one. -/
theorem Base.sees_off (B : Base T k a r C lt) (hn : 3 ≤ n) (hk : k + 1 = n)
    (h1 : C r 0 ≤ 2) (h2 : 4 ≤ C r 0 + C r 1) :
    ∃ j, j ≠ r ∧ lt j = off ∧ 4 ≤ C j 0 ∧ SeesFatBoundary C r j := by
  have hrest : ∀ i, i ≠ a → i ≠ r → lt i = off ∧ 4 ≤ C i 0 ∧ 0 < C i 1 := fun i hia hir =>
    (B.rest i hia hir).resolve_left fun h => by
      obtain ⟨j, h1, h2, -⟩ := B.dn i h; omega
  have hex : ∃ i : Fin n, i ≠ a ∧ i ≠ r := by
    by_contra hno
    push Not at hno
    have : (Finset.univ : Finset (Fin n)) ⊆ {a, r} := fun i _ => by
      by_cases h : i = a
      · simp [h]
      · simp [hno i h]
    have h3 := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have := Finset.card_le_two (a := a) (b := r)
    omega
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i : Fin n => i ≠ a ∧ i ≠ r).exists_min_image
    (fun i => C i 0) (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  obtain ⟨g1, g2, g3⟩ := hrest i hi.1 hi.2
  refine ⟨i, hi.2, g1, g2, sees_comm (sees_travel g2 g3 h1 h2 fun l hli hlr => ?_)⟩
  by_cases hla : l = a
  · left; rw [hla]; exact ⟨B.a0, B.a1⟩
  rcases (hmin l ⟨hla, hlr⟩).lt_or_eq with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.symm, fat_ne B.fat hli h.symm⟩))

variable {i : Fin n} {v : FView 0} {L : P} {e : ℝ} {F : Multiset P} {p2 : PatternRule}

private theorem stay_eq (E : Eye C lt i v L e) : stay v = (lt i, fromL L e (C i)) := by
  unfold stay; rw [E.col, E.own]

private theorem disp_two (h : stageTwoRoute v) :
    dispatchTwo p2 stageTwoRule F v = stageRule (tgt F) F.card v := by
  unfold dispatchTwo; rw [ite_eq_left h]; rfl

private theorem col_ne : ¬ (done : Fin 10) = leader ∧ ¬ (done : Fin 10) = off ∧
    ¬ (done : Fin 10) = terminal ∧ ¬ (off : Fin 10) = leader ∧ ¬ (off : Fin 10) = terminal := by
  decide

/-- A `done` robot stays. -/
theorem done_look (E : Eye C lt i v L e) (h : lt i = done) :
    dispatchTwo p2 stageTwoRule F v = (lt i, fromL L e (C i)) := by
  have hl : light v = done := E.col.trans h
  rw [disp_two (Or.inr (Or.inl hl)), ← stay_eq E]
  simp only [stageRule, hl, col_ne, false_and, ite_false]

private theorem Eye.leadPos (E : Eye C lt i v L e) (B : Base T k a r C lt)
    (h : sees v leader) : leadPos v = L := by
  have h' : ∃ q ∈ BoseFat.lights v, q.2 = leader := h
  unfold Stage2.leadPos
  rw [dite_eq_left h']
  obtain ⟨h1, h2⟩ := h'.choose_spec
  obtain ⟨j, -, -, hj⟩ := (E.mem _).1 h1
  rw [hj] at h2
  rw [hj, B.lead h2]
  exact ext2 (by simp [B.a0]) (by simp [B.a1])

private theorem ruleSign (E : Eye C lt i v L e) (h : 0 < C i 0) :
    (if L 0 < v.own 0 then (1 : ℝ) else -1) = e := by
  rw [E.own]
  rcases E.sg with rfl | rfl
  · rw [ite_eq_left (by simp [h])]
  · rw [ite_eq_right (by simp [h.le])]

private theorem sg_mul (he : e = 1 ∨ e = -1) (x : ℝ) : e * (L 0 + e * x - L 0) = x := by
  rcases he with rfl | rfl <;> ring

private theorem sg_cancel (he : e = 1 ∨ e = -1) {x y : ℝ} (h : L 0 + e * x = L 0 + e * y) :
    x = y := by
  rcases he with rfl | rfl <;> linarith

/-- The condition of `offRule` for staying, in relative coordinates. -/
private theorem before_iff (E : Eye C lt i v L e) :
    (∃ q ∈ BoseFat.lights v, q.2 = terminal ∨ (q.2 = off ∧
      (e * (q.1 0 - L 0) < e * (v.own 0 - L 0) ∨ (q.1 0 = v.own 0 ∧ q.1 1 < v.own 1)))) ↔
    ∃ m, m ≠ i ∧ SeesFatBoundary C i m ∧ (lt m = terminal ∨ (lt m = off ∧
      (C m 0 < C i 0 ∨ (C m 0 = C i 0 ∧ C m 1 < C i 1)))) := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨j, h1, h2, rfl⟩ := (E.mem q).1 hq
    refine ⟨j, h1, h2, h.imp_right fun h => ⟨h.1, ?_⟩⟩
    have h := h.2
    simp only [E.own, fromL_zero, fromL_one, sg_mul E.sg] at h
    exact h.imp_right fun h => ⟨sg_cancel E.sg h.1, by linarith [h.2]⟩
  · rintro ⟨j, h1, h2, h⟩
    refine ⟨_, (E.mem _).2 ⟨j, h1, h2, rfl⟩, h.imp_right fun h => ⟨h.1, ?_⟩⟩
    simp only [E.own, fromL_zero, fromL_one, sg_mul E.sg]
    exact h.2.imp_right fun h => ⟨by rw [h.1], by linarith [h.2]⟩

/-- An `off` robot that is not the mover stays. -/
theorem Base.off_look (B : Base T k a r C lt) (E : Eye C lt i v L e) (ha : i ≠ a) (hr : i ≠ r)
    (hi : lt i = off) : dispatchTwo p2 stageTwoRule F v = (lt i, fromL L e (C i)) := by
  have hl : light v = off := E.col.trans hi
  obtain ⟨-, hi0, hi1⟩ := (B.rest i ha hr).resolve_left (by rw [hi]; decide)
  by_cases hst : stageTwoRoute v
  · rw [disp_two hst, ← stay_eq E]
    by_cases hs : sees v leader
    · have h1 : ∃ q ∈ BoseFat.lights v, q.2 = terminal ∨ (q.2 = off ∧
          (e * (q.1 0 - L 0) < e * (v.own 0 - L 0) ∨ (q.1 0 = v.own 0 ∧ q.1 1 < v.own 1))) :=
        (before_iff E).2 (B.sees_before ha hr hi)
      simp only [stageRule, hl, hs, E.leadPos B hs, offRule, ruleSign E (by linarith : 0 < C i 0),
        ite_eq_left h1, col_ne, and_self, ite_true, ite_false]
    · simp only [stageRule, hl, hs, col_ne, and_false, ite_false]
  · -- nothing of Stage 2 in sight: Phase 1 lets it stay
    rw [← stay_eq E]
    have hoff : ∀ q ∈ BoseFat.lights v, q.2 = off ∨ q.2 = terminal := fun q hq => by
      obtain ⟨j, -, -, rfl⟩ := (E.mem q).1 hq
      rcases B.lights j with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (Or.inr (Or.inr (Or.inl ⟨_, hq, h⟩))) hst
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨_, hq, h⟩))) hst
    have hc0 : ¬ phaseTwoColour off := by unfold phaseTwoColour; decide
    have hc1 : ¬ phaseTwoColour terminal := by unfold phaseTwoColour; decide
    have h2 : ¬ phaseTwoRouteTwo F v := by
      rintro (⟨h, -⟩ | h | ⟨q, hq, h⟩)
      · rw [hl] at h; exact absurd h (by decide)
      · rw [hl] at h; exact hc0 h
      · rcases hoff q hq with h' | h' <;> rw [h'] at h
        · exact hc0 h
        · exact hc1 h
    obtain ⟨j, hj, hsee⟩ := seesSomeLeft n C i B.fat ⟨a, by rw [B.a1]; exact hi1⟩
    have hfb : ¬ firstBatch v := fun hf => by
      have := hf _ ((E.mem _).2 ⟨j, fun h => by rw [h] at hj; exact lt_irrefl _ hj, hsee, rfl⟩)
      rw [E.own] at this
      simp only [fromL_one] at this
      linarith
    have hint : ¬ onLineWith v interior := by
      rintro ⟨q, hq, -, h⟩
      rcases hoff q hq with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
    have hter : ¬ (off : Fin 10) = terminal := by decide
    simp only [dispatchTwo, ite_eq_right hst, ite_eq_right h2, phaseOneTwo, phaseOne, hl, hfb, hint,
      hter, false_and, and_false, ite_false, ite_true]

/-- The leader stays while a target other than `0` is empty. -/
theorem Base.lead_look (B : Base T k a r C lt) (hT : T = tgt F)
    (E : Eye C lt a v L e) : dispatchTwo p2 stageTwoRule F v = (lt a, fromL L e (C a)) := by
  have hl : light v = leader := E.col.trans B.la
  have h1 : ¬ ∃ q ∈ BoseFat.lights v, q.2 = done ∧ |q.1 0 - v.own 0| = -(tgt F 1 0) := by
    rintro ⟨q, hq, hd, h⟩
    obtain ⟨j, -, -, rfl⟩ := (E.mem q).1 hq
    obtain ⟨m, hm1, hm2, hm3⟩ := B.dn j hd
    have g1 := B.tg.neg (j := m) (by omega) hm2
    have g2 := B.tg.gap 1 m (by have := B.hk; omega) hm2
    have : |L 0 + e * C j 0 - (L 0 + e * C a 0)| = -(T m 0) := by
      rw [B.a0, hm3, ← abs_of_neg (by linarith : T m 0 < 0)]
      rcases E.sg with rfl | rfl
      · congr 1; ring
      · rw [← abs_neg]; congr 1; ring
    simp only [E.own, fromL_zero] at h
    rw [this, ← hT] at h
    linarith
  rw [disp_two (Or.inl hl), ← stay_eq E]
  simp only [stageRule, hl, leadRule, dite_eq_right h1]
  simp

private theorem Base.route (B : Base T k a r C lt) (E : Eye C lt r v L e) : sees v leader :=
  ⟨_, (E.mem _).2 ⟨a, B.ra.symm, B.sees_leader, rfl⟩, B.la⟩

private theorem Base.next_eq (B : Base T k a r C lt) (E : Eye C lt r v L e)
    (h0 : T k 0 ≤ C r 0) (h1 : C r 0 ≤ 2) (h2 : 4 ≤ C r 0 + C r 1) :
    nextIdx T n L e v = k := by
  have hpl : ∀ m, m < n → (fromL L e (T m), done) ∈ BoseFat.lights v → k < m := fun m hm h => by
    obtain ⟨j, -, -, hj⟩ := (E.mem _).1 h
    obtain ⟨g1, g2⟩ := Prod.mk.inj hj
    obtain ⟨m', hm1, hm2, hm3⟩ := B.dn j g2.symm
    have := fromL_inj E.sg g1
    rw [hm3] at this
    rw [B.tg.inj hm hm2 (by rw [this])]; exact hm1
  have hkn := B.kn
  unfold nextIdx
  by_cases hk : k + 1 < n
  · obtain ⟨j, hjr, hjd, hjT, hs⟩ := B.sees_next h0 h1 h2 hk
    have hin : (fromL L e (T (k + 1)), done) ∈ BoseFat.lights v :=
      (E.mem _).2 ⟨j, hjr, hs, by rw [hjT, hjd]⟩
    have hex : ∃ j, 1 ≤ j ∧ j < n ∧ (fromL L e (T j), done) ∈ BoseFat.lights v :=
      ⟨k + 1, by omega, hk, hin⟩
    rw [dite_eq_left hex]
    have : Nat.find hex = k + 1 := by
      rw [Nat.find_eq_iff]
      exact ⟨⟨by omega, hk, hin⟩, fun m hm h => by have := hpl m h.2.1 h.2.2; omega⟩
    rw [this]; rfl
  · rw [dite_eq_right]
    · omega
    · rintro ⟨m, -, hm, h⟩
      have := hpl m hm h; omega

/-- What the `off` mover computes. -/
theorem Base.mover_look (B : Base T k a r C lt) (hT : T = tgt F) (hF : F.card = n)
    (E : Eye C lt r v L e) (hr : lt r = off) : dispatchTwo p2 stageTwoRule F v =
      if 2 < C r 0 then (off, fromL L e (pt2 2 (C r 1)))
      else if C r 1 < 2 then (off, fromL L e (pt2 (C r 0) 2))
      else (terminal, fromL L e (T k)) := by
  have hl : light v = off := E.col.trans hr
  have hs := B.route E
  obtain ⟨-, h1, h2, hlex⟩ := B.mov.resolve_right fun h => by
    rw [h.1] at hr; exact absurd hr (by decide)
  have hno : ¬ ∃ q ∈ BoseFat.lights v, q.2 = terminal ∨ (q.2 = off ∧
      (e * (q.1 0 - L 0) < e * (v.own 0 - L 0) ∨ (q.1 0 = v.own 0 ∧ q.1 1 < v.own 1))) := by
    rw [before_iff E]
    rintro ⟨m, hmr, -, h⟩
    by_cases hma : m = a
    · rw [hma, B.la] at h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact absurd h.1 (by decide)
    rcases B.rest m hma hmr with h' | ⟨h', -⟩ <;> rw [h'] at h
    · rcases h with h | h
      · exact absurd h (by decide)
      · exact absurd h.1 (by decide)
    · rcases h with h | ⟨-, h⟩
      · exact absurd h (by decide)
      · rcases hlex m hma hmr h' with g | ⟨g, g'⟩ <;> rcases h with h | ⟨h, h''⟩ <;>
          linarith
  have hro : ¬ (off : Fin 10) = leader := by decide
  have e1 : e * (v.own 0 - L 0) = C r 0 := by rw [E.own, fromL_zero, sg_mul E.sg]
  have e2 : v.own 1 - L 1 = C r 1 := by rw [E.own, fromL_one]; ring
  rw [disp_two (Or.inr (Or.inr (Or.inl hs)))]
  simp only [stageRule, hl, hs, E.leadPos B hs, offRule, ruleSign E (by linarith : 0 < C r 0),
    hro, ite_false, ite_true, and_self]
  rw [ite_eq_right hno, e1, e2]
  split_ifs with h3 h4
  · refine Prod.ext rfl (ext2 ?_ ?_)
    · simp; ring
    · simp [E.own]
  · refine Prod.ext rfl (ext2 ?_ ?_)
    · simp [E.own]
    · simp
  · have := B.tg.neg B.hk B.kn
    rw [← hT, hF, B.next_eq E (by linarith) (by linarith) (by linarith)]

/-- What the travelling mover computes. -/
theorem Base.travel_look (B : Base T k a r C lt) (hT : T = tgt F) (hF : F.card = n) (hn : 3 ≤ n)
    (E : Eye C lt r v L e) (hr : lt r = terminal) : dispatchTwo p2 stageTwoRule F v =
      if C r = T k then (done, fromL L e (C r)) else (terminal, fromL L e (T k)) := by
  have hl : light v = terminal := E.col.trans hr
  have hs := B.route E
  obtain ⟨-, h0, h1, h2⟩ := B.mov.resolve_left fun h => by
    rw [h.1] at hr; exact absurd hr (by decide)
  have hsg : upSign L v = e := by
    unfold upSign
    rcases E.sg with he | he
    · rw [ite_eq_left, he]
      by_cases hk : k + 1 < n
      · obtain ⟨j, hjr, hjd, hjT, hsj⟩ := B.sees_next h0 h1 h2 hk
        refine ⟨_, (E.mem _).2 ⟨j, hjr, hsj, rfl⟩, Or.inl ⟨hjd, ?_⟩⟩
        have := (B.doneAt hjd).2.1
        simp only [fromL_zero, he]; linarith
      · obtain ⟨j, hjr, hjd, hj4, hsj⟩ := B.sees_off hn (by have := B.kn; omega) h1 h2
        refine ⟨_, (E.mem _).2 ⟨j, hjr, hsj, rfl⟩, Or.inr ⟨hjd, ?_⟩⟩
        simp only [fromL_zero, he]; linarith
    · rw [ite_eq_right, he]
      rintro ⟨q, hq, h⟩
      obtain ⟨j, hjr, -, rfl⟩ := (E.mem q).1 hq
      simp only [fromL_zero, he] at h
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · linarith [(B.doneAt h).2.1]
      · by_cases hja : j = a
        · rw [hja, B.la] at h; exact absurd h (by decide)
        rcases B.rest j hja hjr with g | g
        · rw [g] at h; exact absurd h (by decide)
        · linarith [g.2.1]
  have hro : ¬ (terminal : Fin 10) = leader := by decide
  have hro' : ¬ (terminal : Fin 10) = off := by decide
  rw [disp_two (Or.inr (Or.inr (Or.inl hs)))]
  simp only [stageRule, hl, hs, E.leadPos B hs, travelRule, hsg, hro, hro', false_and, ite_false,
    ite_true, and_self]
  rw [← hT, hF, B.next_eq E h0 h1 h2, E.own]
  by_cases h : C r = T k
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (fromL_inj E.sg h')]

/-- In the last phase the leader goes to target `0`. -/
theorem Last.look {A : ASt n} (M : Last T a A) (hT : T = tgt F) (E : Eye A.C A.lt a v L e) :
    dispatchTwo p2 stageTwoRule F v = (leader, fromL L e (T 0)) := by
  have hl : light v = leader := E.col.trans M.la
  have h1n : 1 < n := M.hn
  have hab : ∀ j m, 1 ≤ m → m < n → A.C j = T m →
      |L 0 + e * A.C j 0 - (L 0 + e * A.C a 0)| = -(T m 0) := fun j m h1 h2 h3 => by
    have := M.tg.neg h1 h2
    rw [M.a0, h3, ← abs_of_neg (by linarith : T m 0 < 0)]
    rcases E.sg with rfl | rfl
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  have h1 : ∃ q ∈ BoseFat.lights v, q.2 = done ∧ |q.1 0 - v.own 0| = -(tgt F 1 0) := by
    obtain ⟨j, hj, hjT⟩ := M.full 1 le_rfl h1n
    have hsee : SeesFatBoundary A.C a j := by
      refine sees_extreme_height (d := 1) (fat_inj M.fat) (Or.inl rfl) ?_ fun l hl => ?_
      · rw [hjT, M.a0]; linarith [M.tg.neg le_rfl h1n]
      · obtain ⟨-, m, hm1, hm2, hm3⟩ := M.dn l hl
        rw [hjT, hm3]
        rcases hm1.lt_or_eq with h | h
        · linarith [M.tg.gap 1 m h hm2]
        · rw [← h]
    refine ⟨_, (E.mem _).2 ⟨j, hj, hsee, rfl⟩, (M.dn j hj).1, ?_⟩
    simp only [E.own, fromL_zero]
    rw [hab j 1 le_rfl h1n hjT, hT]
  rw [disp_two (Or.inl hl)]
  simp only [stageRule, hl, leadRule, dite_eq_left h1, ite_true]
  obtain ⟨g1, g2, g3⟩ := h1.choose_spec
  obtain ⟨j, hj, -, hq⟩ := (E.mem _).1 g1
  obtain ⟨-, m, hm1, hm2, hm3⟩ := M.dn j hj
  rw [hq] at g3
  simp only [E.own, fromL_zero] at g3
  rw [hab j m hm1 hm2 hm3, ← hT] at g3
  have hm : m = 1 := M.tg.inj hm2 h1n (by linarith)
  rw [hq]
  refine Prod.ext rfl (ext2 ?_ ?_)
  · simp [E.own, M.a0, M.tg.top]
  · simp only [pt2_one, fromL_one, hm3, hm, ← hT]; ring

end Looks

/-! ## One event keeps the invariant -/

section Step

variable {n : ℕ} {T : ℕ → P} {k : ℕ} {a r : Fin n} {F : Multiset P} {p2 : PatternRule}

/-- A mover at `q` in its region is apart from every other robot. -/
private theorem Base.apart {C : Config n} {lt : Fin n → Fin 10} (B : Base T k a r C lt) {q : P}
    (hq : (lt r = off ∧ 2 ≤ q 0 ∧ q 0 ≤ C r 0 ∧ C r 1 ≤ q 1 ∧ (q 1 = C r 1 ∨ C r 0 = 2)) ∨
      (T k 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 4 ≤ q 0 + q 1)) {j : Fin n} (hj : j ≠ r) : 2 ≤ dist q (C j) := by
  by_cases hja : j = a
  · refine two_le_of_sq ?_
    rw [hja, B.a0, B.a1]
    rcases hq with ⟨-, h, -⟩ | ⟨-, -, h⟩
    · nlinarith [sq_nonneg (q 1 - 0)]
    · nlinarith [sq_nonneg (q 0 - q 1)]
  rcases B.rest j hja hj with h | h
  · have h1 := B.doneAt h
    refine two_le_of_sq ?_
    have : 4 ≤ q 0 - C j 0 := by
      rcases hq with ⟨-, h, -⟩ | ⟨h, -⟩ <;> linarith [h1.1, h1.2.1]
    nlinarith [sq_nonneg (q 1 - C j 1)]
  · have key : q 0 ≤ 2 → 2 ≤ dist q (C j) := fun h2 => by
      refine two_le_of_sq ?_
      nlinarith [sq_nonneg (q 1 - C j 1), h.2.1]
    rcases hq with ⟨hr, h1, h2, h3, h4⟩ | ⟨-, h2, -⟩
    · rcases h4 with h4 | h4
      · refine two_le_of_sq ?_
        have h5 := B.fat r j hj.symm
        have h6 := sq_dist2 (C r) (C j)
        have h7 : C r 0 ≤ C j 0 := by
          obtain ⟨-, -, -, hlex⟩ := B.mov.resolve_right fun h' => by
            rw [h'.1] at hr; exact absurd hr (by decide)
          rcases hlex j hja hj h.1 with h' | h'
          · exact h'.le
          · exact h'.1.le
        rw [h4]; nlinarith
      · exact key (by linarith)
    · exact key h2

/-- Every point of the way of the mover is in its region. -/
private theorem Way.region {p w q : P} {l ℓ : Fin 10} (hW : Way T k p l ℓ w)
    (hT : T k 0 ≤ 2) (hTr : 4 ≤ T k 0 + T k 1) (hq : q ∈ segment ℝ p w) :
    (l = off ∧ 2 ≤ q 0 ∧ q 0 ≤ p 0 ∧ p 1 ≤ q 1 ∧ (q 1 = p 1 ∨ p 0 = 2)) ∨
      (T k 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 4 ≤ q 0 + q 1) := by
  obtain ⟨s, s0, s1, hx⟩ := mem_segment_coord hq
  rcases hW with ⟨h1, -, h2, h3, h4, h5⟩ | ⟨-, h1, h2, h3, -, h4, h5⟩ | ⟨-, -, h1, h2⟩
  · left
    refine ⟨h1, ?_, ?_, ?_, h5.imp_left fun h => by rw [hx 1, h]; ring⟩
    · rw [hx 0]; nlinarith
    · rw [hx 0]; nlinarith
    · rw [hx 1]; nlinarith
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [hx 0]; nlinarith
    · rw [hx 0]; nlinarith
    · rw [hx 0, hx 1]; nlinarith
  · right
    have : q = T k := ext2 (by rw [hx 0, h1, h2]; ring) (by rw [hx 1, h1, h2]; ring)
    rw [this]; exact ⟨le_rfl, hT, hTr⟩

private theorem seg_lo {m x y s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : m ≤ x) (hy : m ≤ y) :
    m ≤ x + s * (y - x) := by nlinarith

private theorem seg_hi {m x y s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : x ≤ m) (hy : y ≤ m) :
    x + s * (y - x) ≤ m := by nlinarith

private theorem seg_low {x y s : ℝ} (s1 : s ≤ 1) (h : y ≤ x) : y ≤ x + s * (y - x) := by
  nlinarith

private theorem seg_high {x y s : ℝ} (s1 : s ≤ 1) (h : x ≤ y) : x + s * (y - x) ≤ y := by
  nlinarith

/-- A partial move keeps the pending action admissible. -/
private theorem Way.next {p w q : P} {l ℓ : Fin 10} (hW : Way T k p l ℓ w)
    (hq : q ∈ segment ℝ p w) (hd : ℓ ≠ done) : Way T k q ℓ ℓ w := by
  obtain ⟨s, s0, s1, hx⟩ := mem_segment_coord hq
  rcases hW with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ | h
  · refine Or.inl ⟨h2, h2, h3, ?_, ?_, ?_⟩
    · rw [hx 0]; exact seg_low s1 h4
    · rw [hx 1]; exact seg_high s1 h5
    · rcases h6 with h6 | h6
      · left; rw [hx 1, h6]; ring
      · right; rw [hx 0]
        have : w 0 = 2 := by linarith
        rw [this, h6]; ring
  · refine Or.inr (Or.inl ⟨h1, h2, ?_, ?_, h5, h6, ?_⟩)
    · rw [hx 0]; exact seg_low s1 h3
    · rw [hx 0]; exact seg_hi s0 s1 h4 h5.le
    · have := seg_lo s0 s1 h7 h6
      rw [hx 0, hx 1]; linarith
  · exact absurd h.1 hd

/-- After a partial move the mover is still the mover. -/
private theorem Base.goes {C : Config n} {lt : Fin n → Fin 10} (B : Base T k a r C lt) {q w : P}
    {ℓ : Fin 10} (hW : Way T k (C r) (lt r) ℓ w) (hq : q ∈ segment ℝ (C r) w) (hd : ℓ ≠ done) :
    (ℓ = off ∧ 0 < q 1 ∧ 2 ≤ q 0 ∧ ∀ j, j ≠ a → j ≠ r → lt j = off →
      q 0 < C j 0 ∨ (q 0 = C j 0 ∧ q 1 < C j 1)) ∨
    (ℓ = terminal ∧ T k 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 4 ≤ q 0 + q 1) := by
  obtain ⟨s, s0, s1, hx⟩ := mem_segment_coord hq
  rcases hW with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩ | h
  · left
    obtain ⟨-, g1, g2, g3⟩ := B.mov.resolve_right fun h' => by
      rw [h'.1] at h1; exact absurd h1 (by decide)
    have b1 : 2 ≤ q 0 := by rw [hx 0]; exact seg_lo s0 s1 g2 h3
    have b2 : q 0 ≤ C r 0 := by rw [hx 0]; exact seg_hi s0 s1 le_rfl h4
    have b3 : C r 1 ≤ q 1 := by rw [hx 1]; exact seg_lo s0 s1 le_rfl h5
    have b4 : q 1 = C r 1 ∨ C r 0 = 2 := h6.imp_left fun h => by rw [hx 1, h]; ring
    refine ⟨h2, by linarith, b1, fun j hja hji hj => ?_⟩
    have c4 := ((B.rest j hja hji).resolve_left (by rw [hj]; decide)).2.1
    rcases b4 with b4 | b4
    · rcases g3 j hja hji hj with c | ⟨c, c'⟩
      · exact Or.inl (by linarith)
      · rcases b2.lt_or_eq with d | d
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (by linarith)
  · right
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [hx 0]; exact seg_lo s0 s1 (h2.trans h3) h2
    · rw [hx 0]; exact seg_hi s0 s1 h4 h5.le
    · have := seg_lo s0 s1 h7 h6
      rw [hx 0, hx 1]; linarith
  · exact absurd h.1 hd

/-- What a *Look* of the mover fixes is one of the pending actions of `Way`. -/
private theorem Base.look_way {C : Config n} {lt : Fin n → Fin 10} (B : Base T k a r C lt)
    (hT : T = tgt F) (hF : F.card = n) (hn : 3 ≤ n) {v : FView 0} {L : P} {e : ℝ}
    (E : Eye C lt r v L e) (hlow : lt r = terminal → C r 0 < 2) {ℓ : Fin 10} {w : P}
    (hout : ∀ ℓ' d, dispatchTwo p2 stageTwoRule F v = (ℓ', fromL L e d) →
      ℓ = ℓ' ∧ Stops (C r) d w) : Way T k (C r) (lt r) ℓ w := by
  have hTk := B.tg.neg B.hk B.kn
  have hTr := B.tg.right k B.kn
  rcases B.mov with ⟨hr, h1, h2, -⟩ | ⟨hr, h1, h2, h3⟩
  · have hl := B.mover_look (p2 := p2) hT hF E hr
    split_ifs at hl with c1 c2
    · obtain ⟨g1, s, s0, s1, -, hx⟩ := hout _ _ hl
      have hx0 := hx 0; have hx1 := hx 1
      simp only [pt2_zero, pt2_one] at hx0 hx1
      refine Or.inl ⟨hr, g1, ?_, ?_, ?_, Or.inl ?_⟩
      · rw [hx0]; nlinarith
      · rw [hx0]; nlinarith
      · rw [hx1]; linarith
      · rw [hx1]; ring
    · obtain ⟨g1, s, s0, s1, -, hx⟩ := hout _ _ hl
      have hx0 := hx 0; have hx1 := hx 1
      simp only [pt2_zero, pt2_one] at hx0 hx1
      refine Or.inl ⟨hr, g1, ?_, ?_, ?_, Or.inr (by linarith)⟩
      · rw [hx0]; linarith
      · rw [hx0]; linarith
      · rw [hx1]; nlinarith
    · obtain ⟨g1, s, s0, s1, hs, hx⟩ := hout _ _ hl
      have hs0 : 0 < s := by
        rcases hs with h | h
        · linarith
        · rcases s0.eq_or_lt with h' | h'
          · rw [← h'] at h; linarith
          · exact h'
      have hc : C r 0 = 2 := by linarith
      refine Or.inr (Or.inl ⟨g1, ?_, ?_, by linarith, ?_, ?_, by linarith⟩)
      · rw [hx 0]; nlinarith
      · rw [hx 0]; nlinarith
      · rw [hx 0, hc]; nlinarith
      · rw [hx 0, hx 1]; nlinarith
  · have hl := B.travel_look (p2 := p2) hT hF hn E hr
    have hlow := hlow hr
    split_ifs at hl with c1
    · obtain ⟨g1, g2⟩ := hout _ _ hl
      exact Or.inr (Or.inr ⟨g1, hr, g2.self, c1⟩)
    · obtain ⟨g1, s, s0, s1, hs, hx⟩ := hout _ _ hl
      refine Or.inr (Or.inl ⟨g1, ?_, ?_, h2, ?_, ?_, h3⟩)
      · rw [hx 0]; nlinarith
      · rw [hx 0]; nlinarith
      · rw [hx 0]; nlinarith
      · rw [hx 0, hx 1]; nlinarith

/-- A move of one robot whose way is apart from the others is swept collision free. -/
private theorem swept_update {C : Config n} (hC : FatConfig C) {i : Fin n} {w q : P}
    (hq : q ∈ segment ℝ (C i) w) (h : ∀ x ∈ segment ℝ (C i) w, ∀ j, j ≠ i → 2 ≤ dist x (C j)) :
    SweptFree .touchAllowed C (Function.update C i q) := by
  have hsub : segment ℝ (C i) q ⊆ segment ℝ (C i) w :=
    (convex_segment (C i) w).segment_subset (left_mem_segment ℝ _ _) hq
  intro b d hbd x hx y hy
  show 2 ≤ dist x y
  by_cases hb : b = i
  · subst hb
    rw [Function.update_self] at hx
    rw [Function.update_of_ne hbd.symm, segment_same] at hy
    rw [hy]; exact h x (hsub hx) d hbd.symm
  · rw [Function.update_of_ne hb, segment_same] at hx
    rw [hx]
    by_cases hd : d = i
    · subst hd
      rw [Function.update_self] at hy
      rw [dist_comm]; exact h y (hsub hy) b hb
    · rw [Function.update_of_ne hd, segment_same] at hy
      rw [hy]; exact hC b d hbd

/-- A robot other than the leader and not `done` exists while `k` is positive. -/
private theorem exists_left {lt : Fin n → Fin 10} (la : lt a = leader)
    (h : (Finset.univ.filter fun i => lt i = done).card + 1 < n) : ∃ i, i ≠ a ∧ lt i ≠ done := by
  by_contra hno
  push Not at hno
  have : (Finset.univ.filter fun i => lt i = done) = Finset.univ.erase a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h e => by rw [e, la] at h; exact absurd h (by decide), hno i⟩
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  omega

private theorem all_done {lt : Fin n → Fin 10} (la : lt a = leader)
    (h : (Finset.univ.filter fun i => lt i = done).card + 1 = n) : ∀ i, i ≠ a → lt i = done := by
  have hsub : (Finset.univ.filter fun i => lt i = done) ⊆ Finset.univ.erase a := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_erase.2 ⟨fun e => by rw [e, la] at hi; exact absurd hi (by decide),
      Finset.mem_univ _⟩
  have := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  intro i hi
  have h' : i ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  rw [← this] at h'
  exact (Finset.mem_filter.1 h').2

/-- The lowest, then leftmost, `off` robot is the mover of a configuration without travelling
robot. -/
private theorem exists_mover {C : Config n} {lt : Fin n → Fin 10} (tg : Tg n T) (hk : 1 ≤ k)
    (fat : FatConfig C) (la : lt a = leader) (a0 : C a 0 = 0) (a1 : C a 1 = 0)
    (dn : ∀ i, lt i = done → ∃ j, k < j ∧ j < n ∧ C i = T j)
    (full : ∀ j, k < j → j < n → ∃ i, lt i = done ∧ C i = T j)
    (rest : ∀ i, i ≠ a → lt i = done ∨ (lt i = off ∧ 4 ≤ C i 0 ∧ 0 < C i 1))
    (cnt : (Finset.univ.filter fun i => lt i = done).card + k + 1 = n) :
    ∃ r, lt r = off ∧ Base T k a r C lt := by
  obtain ⟨i, hia, hid⟩ := exists_left la (by omega)
  obtain ⟨r, hr, hmin⟩ := (Finset.univ.filter fun i => lt i = off).exists_min_image
    (fun i => toLex (C i 0, C i 1)) ⟨i, by simp [((rest i hia).resolve_left hid).1]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hmin
  have hra : r ≠ a := fun e => by rw [e, la] at hr; exact absurd hr (by decide)
  obtain ⟨-, h4, h0⟩ := (rest r hra).resolve_left (by rw [hr]; decide)
  refine ⟨r, hr, tg, hk, fat, la, a0, a1, hra, dn, full, fun i h _ => rest i h, cnt,
    Or.inl ⟨hr, h0, by linarith, fun i _ hir hi => ?_⟩⟩
  rcases Prod.Lex.le_iff.1 (hmin i hi) with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, lt_of_le_of_ne h' (fat_ne fat hir.symm h)⟩

/-- **One event of Stage 2**: it is swept collision free and keeps the invariant, fills the next
target, or starts the last move. -/
theorem Inv.step (hT : T = tgt F) (hF : F.card = n) (hn : 3 ≤ n) {A A' : ASt n}
    (I : Inv T k a r A) (hS : AStep p2 F A A') : SweptFree .touchAllowed A.C A'.C ∧
      (Inv T k a r A' ∨ (∃ k' r', k = k' + 1 ∧ Inv T k' a r' A') ∨ (k = 1 ∧ Last T a A')) := by
  have B := I.base
  have hTk := B.tg.neg B.hk B.kn
  have hTr := B.tg.right k B.kn
  have hrefl : SweptFree .touchAllowed A.C A.C := by
    have := swept_update B.fat (i := a) (left_mem_segment ℝ (A.C a) (A.C a)) fun x hx j hj => by
      rw [segment_same] at hx; rw [hx]; exact B.fat a j hj.symm
    rwa [Function.update_eq_self] at this
  rcases hS with rfl | ⟨i, ⟨hp, ℓ, w, rfl, v, L, e, E, hout⟩ | ⟨ℓ, w, q, hp, hq, hC, hlt, hpd⟩⟩
  · exact ⟨hrefl, Or.inl I⟩
  · -- a Look
    refine ⟨hrefl, Or.inl ⟨B, fun j hj ℓ' w' h => ?_, fun ℓ' w' h => ?_, fun h1 h2 => ?_⟩⟩
    · by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hst : dispatchTwo p2 stageTwoRule F v = (A.lt j, fromL L e (A.C j)) := by
          by_cases hja : j = a
          · subst hja; exact B.lead_look hT E
          · rcases B.rest j hja hj with h | h
            · exact done_look E h
            · exact B.off_look E hja hj h.1
        obtain ⟨h1, h2⟩ := hout _ _ hst
        exact ⟨h1, h2.self⟩
      · simp only [Function.update_of_ne hji] at h
        exact I.still j hj ℓ' w' h
    · by_cases hri : r = i
      · subst hri
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact B.look_way hT hF hn E (fun h => I.low h hp) hout
      · simp only [Function.update_of_ne hri] at h
        exact I.way ℓ' w' h
    · by_cases hri : r = i
      · subst hri; simp at h2
      · simp only [Function.update_of_ne hri] at h2
        exact I.low h1 h2
  · by_cases hir : i = r
    swap
    · -- a robot at rest
      obtain ⟨rfl, rfl⟩ := I.still i hir ℓ w hp
      rw [segment_same] at hq
      rw [hq, Function.update_eq_self] at hC
      rw [Function.update_eq_self] at hlt
      rw [hC]
      refine ⟨hrefl, Or.inl ⟨by rw [hC, hlt]; exact B, fun j hj ℓ' w' h => ?_, fun ℓ' w' h => ?_,
        fun h1 h2 => ?_⟩⟩
      · rw [hC, hlt]
        by_cases hji : j = i
        · subst hji
          rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd] at h <;>
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
        · refine I.still j hj ℓ' w' ?_
          rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_of_ne hji] at h <;> exact h
      · rw [hC, hlt]
        refine I.way ℓ' w' ?_
        rcases hpd with hpd | ⟨-, hpd⟩ <;>
          rw [hpd, Function.update_of_ne (Ne.symm hir)] at h <;> exact h
      · rw [hC]; rw [hlt] at h1
        refine I.low h1 ?_
        rcases hpd with hpd | ⟨-, hpd⟩ <;>
          rw [hpd, Function.update_of_ne (Ne.symm hir)] at h2 <;> exact h2
    subst hir
    have hW := I.way ℓ w hp
    have hreg : ∀ x ∈ segment ℝ (A.C i) w, _ := fun x hx => hW.region (by linarith) hTr hx
    have hsw := swept_update B.fat hq fun x hx j hj => B.apart (hreg x hx) hj
    rw [hC]
    refine ⟨hsw, ?_⟩
    have hfat := hsw.fatConfig_endpoints.2
    have hCi : A'.C i = q := by rw [hC, Function.update_self]
    have hCo : ∀ j, j ≠ i → A'.C j = A.C j := fun j hj => by rw [hC, Function.update_of_ne hj]
    have hLi : A'.lt i = ℓ := by rw [hlt, Function.update_self]
    have hLo : ∀ j, j ≠ i → A'.lt j = A.lt j := fun j hj => by rw [hlt, Function.update_of_ne hj]
    have hPo : ∀ j, j ≠ i → A'.pend j = A.pend j := fun j hj => by
      rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_of_ne hj]
    have hPi : ∀ ℓ' w', A'.pend i = some (ℓ', w') → ℓ' = ℓ ∧ w' = w := fun ℓ' w' h => by
      rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_self] at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
      · cases h
    have hPn : A'.pend i = none → q = w := fun h => by
      rcases hpd with hpd | ⟨h', -⟩
      · rw [hpd, Function.update_self] at h; cases h
      · exact h'
    have hstill : ∀ j, j ≠ i → ∀ ℓ' w', A'.pend j = some (ℓ', w') → ℓ' = A'.lt j ∧ w' = A'.C j :=
      fun j hj ℓ' w' h => by
        rw [hPo j hj] at h; rw [hLo j hj, hCo j hj]; exact I.still j hj ℓ' w' h
    rw [← hC] at hfat
    have hai := B.ra.symm
    by_cases hdone : ℓ = done
    · -- the next target is filled
      have hd : A.lt i = terminal ∧ w = A.C i ∧ A.C i = T k := by
        rcases hW with h | h | h
        · rw [h.2.1] at hdone; exact absurd hdone (by decide)
        · rw [h.1] at hdone; exact absurd hdone (by decide)
        · exact h.2
      have hqi : q = T k := by rw [hd.2.1, segment_same] at hq; rw [hq, hd.2.2]
      have hnd : A.lt i ≠ done := by rw [hd.1]; decide
      have hfil : (Finset.univ.filter fun j => A'.lt j = done) =
          insert i (Finset.univ.filter fun j => A.lt j = done) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hj : j = i
        · simp [hj, hLi, hdone]
        · simp [hj, hLo j hj]
      have hcard : (Finset.univ.filter fun j => A'.lt j = done).card =
          (Finset.univ.filter fun j => A.lt j = done).card + 1 := by
        rw [hfil, Finset.card_insert_of_notMem (by simp [hnd])]
      have hcnt := B.cnt
      have hk := B.hk
      have hdn : ∀ j, A'.lt j = done → ∃ m, k ≤ m ∧ m < n ∧ A'.C j = T m := fun j hj => by
        by_cases hji : j = i
        · exact ⟨k, le_rfl, B.kn, by rw [hji, hCi, hqi]⟩
        · rw [hLo j hji] at hj
          obtain ⟨m, h1, h2, h3⟩ := B.dn j hj
          exact ⟨m, h1.le, h2, by rw [hCo j hji, h3]⟩
      have hfull : ∀ m, k ≤ m → m < n → ∃ j, A'.lt j = done ∧ A'.C j = T m := fun m h1 h2 => by
        rcases h1.eq_or_lt with h | h
        · exact ⟨i, by rw [hLi, hdone], by rw [hCi, hqi, h]⟩
        · obtain ⟨j, g1, g2⟩ := B.full m h h2
          have hji : j ≠ i := fun e => hnd (e ▸ g1)
          exact ⟨j, by rw [hLo j hji, g1], by rw [hCo j hji, g2]⟩
      have hla : A'.lt a = leader := by rw [hLo a hai, B.la]
      right
      rcases Nat.lt_or_ge 1 k with h1k | h1k
      · left
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨r', hr', B'⟩ := exists_mover (k := k') (a := a) B.tg (by omega) hfat hla
          (by rw [hCo a hai, B.a0]) (by rw [hCo a hai, B.a1])
          (fun j hj => by obtain ⟨m, h1, h2⟩ := hdn j hj; exact ⟨m, by omega, h2⟩)
          (fun m h1 h2 => hfull m (by omega) h2)
          (fun j hj => by
            by_cases hji : j = i
            · left; rw [hji, hLi, hdone]
            · rw [hLo j hji, hCo j hji]; exact B.rest j hj hji) (by omega)
        have hri : r' ≠ i := fun e => by
          rw [e, hLi, hdone] at hr'; exact absurd hr' (by decide)
        refine ⟨k', r', rfl, B', fun j hj ℓ' w' h => ?_, fun ℓ' w' h => ?_, fun h => ?_⟩
        · by_cases hji : j = i
          · rw [hji] at h
            obtain ⟨h1, h2⟩ := hPi ℓ' w' h
            rw [hji, h1, h2, hLi, hCi, hqi, hd.2.1, hd.2.2]; exact ⟨rfl, rfl⟩
          · exact hstill j hji ℓ' w' h
        · obtain ⟨h1, h2⟩ := hstill r' hri ℓ' w' h
          have h3 : 2 ≤ A'.C r' 0 := by
            rcases B'.mov with g | g
            · exact g.2.2.1
            · rw [g.1] at hr'; exact absurd hr' (by decide)
          refine Or.inl ⟨hr', h1.trans hr', ?_⟩
          rw [h2]; exact ⟨h3, le_rfl, le_rfl, Or.inl rfl⟩
        · rw [h] at hr'; exact absurd hr' (by decide)
      · right
        have hk1 : k = 1 := by omega
        have hall := all_done hla (by omega)
        refine ⟨hk1, B.tg, by omega, hla, by rw [hCo a hai, B.a0], fun j hj => ⟨hall j hj, ?_⟩,
          fun m h1 h2 => ?_, hfat, fun j hj ℓ' w' h => ?_, fun ℓ' w' h => ?_⟩
        · obtain ⟨m, h1, h2⟩ := hdn j (hall j hj); exact ⟨m, by omega, h2⟩
        · obtain ⟨j, h3, h4⟩ := hfull m (by omega) h2
          exact ⟨j, fun e => by rw [e, hla] at h3; exact absurd h3 (by decide), h4⟩
        · by_cases hji : j = i
          · rw [hji] at h
            obtain ⟨h1, h2⟩ := hPi ℓ' w' h
            rw [hji, h1, h2, hLi, hCi, hqi, hd.2.1, hd.2.2]; exact ⟨rfl, rfl⟩
          · exact hstill j hji ℓ' w' h
        · obtain ⟨h1, h2⟩ := hstill a hai ℓ' w' h
          exact ⟨h1.trans hla, by rw [h2, hCo a hai, B.a0]⟩
    · -- the mover goes on
      left
      have hold : ∀ j, A'.lt j = done ↔ A.lt j = done := fun j => by
        by_cases hji : j = i
        · rw [hji, hLi]
          refine ⟨fun h => absurd h hdone, fun h => ?_⟩
          rcases B.mov with g | g <;> rw [g.1] at h <;> exact absurd h (by decide)
        · rw [hLo j hji]
      have hnei : ∀ j, A.lt j = done → j ≠ i := fun j h e => by
        rw [e] at h; rcases B.mov with g | g <;> rw [g.1] at h <;> exact absurd h (by decide)
      refine ⟨⟨B.tg, B.hk, hfat, by rw [hLo a hai, B.la], by rw [hCo a hai, B.a0],
        by rw [hCo a hai, B.a1], B.ra, fun j hj => ?_, fun m h1 h2 => ?_, fun j hja hji => ?_, ?_,
        ?_⟩, hstill, fun ℓ' w' h => ?_, fun h1 h2 => ?_⟩
      · have hj' := (hold j).1 hj
        rw [hCo j (hnei j hj')]; exact B.dn j hj'
      · obtain ⟨j, h3, h4⟩ := B.full m h1 h2
        exact ⟨j, (hold j).2 h3, by rw [hCo j (hnei j h3), h4]⟩
      · rw [hLo j hji, hCo j hji]; exact B.rest j hja hji
      · have : (Finset.univ.filter fun j => A'.lt j = done) =
            Finset.univ.filter fun j => A.lt j = done := by
          ext j; simp [hold j]
        rw [this]; exact B.cnt
      · rw [hLi, hCi]
        refine (B.goes hW hq hdone).imp_left fun h => ⟨h.1, h.2.1, h.2.2.1, fun j hja hji hj => ?_⟩
        rw [hLo j hji] at hj; rw [hCo j hji]
        exact h.2.2.2 j hja hji hj
      · obtain ⟨rfl, rfl⟩ := hPi ℓ' w' h
        rw [hLi, hCi]
        exact hW.next hq hdone
      · rw [hCi, hPn h2]
        rcases hW with h | h | h
        · rw [hLi, h.2.1] at h1; exact absurd h1 (by decide)
        · exact h.2.2.2.2.1
        · exact absurd h.1 hdone

/-- **One event of the last move.** -/
theorem Last.step (hT : T = tgt F) {A A' : ASt n} (M : Last T a A) (hS : AStep p2 F A A') :
    SweptFree .touchAllowed A.C A'.C ∧ Last T a A' ∧ (∀ i, i ≠ a → A'.C i = A.C i) := by
  have hap : ∀ x : P, x 0 = 0 → ∀ j, j ≠ a → 2 ≤ dist x (A.C j) := fun x hx j hj => by
    obtain ⟨-, m, h1, h2, h3⟩ := M.dn j hj
    refine two_le_of_sq ?_
    rw [hx, h3]; nlinarith [M.tg.neg h1 h2, sq_nonneg (x 1 - T m 1)]
  have hrefl : SweptFree .touchAllowed A.C A.C := by
    have := swept_update M.fat (i := a) (left_mem_segment ℝ (A.C a) (A.C a)) fun x hx j hj => by
      rw [segment_same] at hx; rw [hx]; exact M.fat a j hj.symm
    rwa [Function.update_eq_self] at this
  rcases hS with rfl | ⟨i, ⟨hp, ℓ, w, rfl, v, L, e, E, hout⟩ | ⟨ℓ, w, q, hp, hq, hC, hlt, hpd⟩⟩
  · exact ⟨hrefl, M, fun _ _ => rfl⟩
  · refine ⟨hrefl, ⟨M.tg, M.hn, M.la, M.a0, M.dn, M.full, M.fat, fun j hj ℓ' w' h => ?_,
      fun ℓ' w' h => ?_⟩, fun _ _ => rfl⟩
    · by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := hout _ _ (done_look E (M.dn j hj).1)
        exact ⟨h1, h2.self⟩
      · simp only [Function.update_of_ne hji] at h
        exact M.still j hj ℓ' w' h
    · by_cases hai : a = i
      · subst hai
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, s, -, -, -, hx⟩ := hout _ _ (M.look hT E)
        exact ⟨h1, by rw [hx 0, M.a0, M.tg.top]; ring⟩
      · simp only [Function.update_of_ne hai] at h
        exact M.way ℓ' w' h
  · by_cases hia : i = a
    · subst hia
      obtain ⟨rfl, hw⟩ := M.way ℓ w hp
      have hx0 : ∀ x ∈ segment ℝ (A.C i) w, x 0 = 0 := fun x hx => by
        obtain ⟨s, -, -, h⟩ := mem_segment_coord hx
        rw [h 0, M.a0, hw]; ring
      have hsw := swept_update M.fat hq fun x hx j hj => hap x (hx0 x hx) j hj
      have hCo : ∀ j, j ≠ i → A'.C j = A.C j := fun j hj => by rw [hC, Function.update_of_ne hj]
      have hlt' : A'.lt = A.lt := by rw [hlt, ← M.la, Function.update_eq_self]
      refine ⟨by rw [hC]; exact hsw, ⟨M.tg, M.hn, by rw [hlt', M.la],
        by rw [hC, Function.update_self]; exact hx0 q hq, fun j hj => ?_, fun m h1 h2 => ?_,
        by rw [hC]; exact hsw.fatConfig_endpoints.2, fun j hj ℓ' w' h => ?_,
        fun ℓ' w' h => ?_⟩, hCo⟩
      · rw [hlt', hCo j hj]; exact M.dn j hj
      · obtain ⟨j, hj, h3⟩ := M.full m h1 h2
        exact ⟨j, hj, by rw [hCo j hj, h3]⟩
      · rw [hlt', hCo j hj]
        refine M.still j hj ℓ' w' ?_
        rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_of_ne hj] at h <;> exact h
      · rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_self] at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, by rw [← h.2]; exact hw⟩
        · cases h
    · obtain ⟨rfl, rfl⟩ := M.still i hia ℓ w hp
      rw [segment_same] at hq
      rw [hq, Function.update_eq_self] at hC
      rw [Function.update_eq_self] at hlt
      refine ⟨by rw [hC]; exact hrefl, ⟨M.tg, M.hn, by rw [hlt, M.la], by rw [hC, M.a0],
        by rw [hC, hlt]; exact M.dn, by rw [hC]; exact M.full, by rw [hC]; exact M.fat,
        fun j hj ℓ' w' h => ?_, fun ℓ' w' h => ?_⟩, fun _ _ => by rw [hC]⟩
      · rw [hC, hlt]
        by_cases hji : j = i
        · subst hji
          rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd] at h <;>
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
        · refine M.still j hj ℓ' w' ?_
          rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_of_ne hji] at h <;> exact h
      · refine M.way ℓ' w' ?_
        rcases hpd with hpd | ⟨-, hpd⟩ <;>
          rw [hpd, Function.update_of_ne (Ne.symm hia)] at h <;> exact h

end Step

/-! ## Progress -/

section Progress

variable {n : ℕ} {F : Multiset P} {p2 : PatternRule}

/-- A fair run in relative coordinates. -/
structure ARun (p2 : PatternRule) (F : Multiset P) (A : ℕ → ASt n) : Prop where
  step : ∀ t, AStep p2 F (A t) (A (t + 1))
  fair : ∀ i t, ∃ s ≥ t, (A s).pend i ≠ none ∧ (A (s + 1)).pend i = none

variable {A : ℕ → ASt n}

/-- What a *Look* of robot `i` in the state `A` may fix. -/
def Fixes (p2 : PatternRule) (F : Multiset P) (A : ASt n) (i : Fin n) (ℓ : Fin 10) (w : P) : Prop :=
  ∃ v L e, Eye A.C A.lt i v L e ∧ ∀ ℓ' d,
    dispatchTwo p2 stageTwoRule F v = (ℓ', fromL L e d) → ℓ = ℓ' ∧ Stops (A.C i) d w

/-- One event seen from one robot. -/
private theorem one_step {A A' : ASt n} (h : AStep p2 F A A') (i : Fin n) :
    (A'.C i = A.C i ∧ A'.lt i = A.lt i ∧ A'.pend i = A.pend i) ∨
    (A.pend i = none ∧ ∃ ℓ w, A'.pend i = some (ℓ, w) ∧ Fixes p2 F A i ℓ w) ∨
    ∃ ℓ w, A.pend i = some (ℓ, w) ∧ (A'.pend i = some (ℓ, w) ∨
      (A'.pend i = none ∧ A'.C i = w ∧ A'.lt i = ℓ)) := by
  rcases h with rfl | ⟨j, ⟨hp, ℓ, w, rfl, h⟩ | ⟨ℓ, w, q, hp, hq, hC, hlt, hpd⟩⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · by_cases hij : i = j
    · subst hij; exact Or.inr (Or.inl ⟨hp, ℓ, w, by simp, h⟩)
    · exact Or.inl ⟨rfl, rfl, by simp [Function.update_of_ne hij]⟩
  · by_cases hij : i = j
    · subst hij
      right; right
      refine ⟨ℓ, w, hp, ?_⟩
      rcases hpd with hpd | ⟨rfl, hpd⟩
      · left; rw [hpd, Function.update_self]
      · right; rw [hpd, hC, hlt]; simp
    · left
      rw [hC, hlt]
      refine ⟨Function.update_of_ne hij _ _, Function.update_of_ne hij _ _, ?_⟩
      rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_of_ne hij]

/-- **One cycle**: an idle robot looks from where it is, and is idle again at the stopping point,
with the light, that this *Look* fixes. -/
private theorem ARun.cycle (R : ARun p2 F A) {i : Fin n} {t : ℕ} (h : (A t).pend i = none) :
    ∃ l ≥ t, ∃ ℓ w, (A l).C i = (A t).C i ∧ (A l).lt i = (A t).lt i ∧ Fixes p2 F (A l) i ℓ w ∧
      ∃ s ≥ t, (A s).pend i = none ∧ (A s).C i = w ∧ (A s).lt i = ℓ := by
  have pend_run : ∀ m s ℓ w, (A s).pend i = some (ℓ, w) → (A (s + m)).pend i = none →
      ∃ s' ≥ s, (A s').pend i = none ∧ (A s').C i = w ∧ (A s').lt i = ℓ := by
    intro m
    induction m with
    | zero => intro s ℓ w h1 h2; rw [Nat.add_zero, h1] at h2; cases h2
    | succ m ih =>
      intro s ℓ w h1 h2
      have h2' : (A (s + 1 + m)).pend i = none := by
        rwa [show s + 1 + m = s + (m + 1) by ring]
      rcases one_step (R.step s) i with ⟨-, -, h3⟩ | ⟨h3, -⟩ | ⟨ℓ', w', h3, h4⟩
      · obtain ⟨s', hs', h⟩ := ih (s + 1) ℓ w (h3.trans h1) h2'
        exact ⟨s', by omega, h⟩
      · rw [h1] at h3; cases h3
      · rw [h1] at h3; cases h3
        rcases h4 with h4 | h4
        · obtain ⟨s', hs', h⟩ := ih (s + 1) ℓ w h4 h2'
          exact ⟨s', by omega, h⟩
        · exact ⟨s + 1, by omega, h4⟩
  have idle_run : ∀ m s, (A s).pend i = none → (A (s + m)).pend i ≠ none →
      ∃ l ≥ s, (A l).C i = (A s).C i ∧ (A l).lt i = (A s).lt i ∧
        ∃ ℓ w, (A (l + 1)).pend i = some (ℓ, w) ∧ Fixes p2 F (A l) i ℓ w := by
    intro m
    induction m with
    | zero => intro s h1 h2; exact absurd h1 h2
    | succ m ih =>
      intro s h1 h2
      rcases one_step (R.step s) i with ⟨h3, h4, h5⟩ | ⟨-, ℓ, w, h3, h4⟩ | ⟨ℓ', w', h3, -⟩
      · obtain ⟨l, hl, g1, g2, g⟩ := ih (s + 1) (h5.trans h1)
          (by rwa [show s + 1 + m = s + (m + 1) by ring])
        exact ⟨l, by omega, g1.trans h3, g2.trans h4, g⟩
      · exact ⟨s, le_rfl, rfl, rfl, ℓ, w, h3, h4⟩
      · rw [h1] at h3; cases h3
  obtain ⟨u, hu, hu1, -⟩ := R.fair i t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨l, hl, g1, g2, ℓ, w, g3, g4⟩ := idle_run m t h hu1
  obtain ⟨u', hu', -, hu2⟩ := R.fair i (l + 1)
  obtain ⟨s, hs, g⟩ := pend_run (u' + 1 - (l + 1)) (l + 1) ℓ w g3
    (by rwa [show l + 1 + (u' + 1 - (l + 1)) = u' + 1 by omega])
  exact ⟨l, hl, ℓ, w, g1, g2, g4, s, by omega, g⟩

/-- Repeated moves towards a fixed point `d` reach it. -/
private theorem reaches {Q : P → Prop} {d : P} (h : ∀ p, Q p → p ≠ d → ∃ w, Q w ∧ Stops p d w)
    {p : P} (hp : Q p) : Q d := by
  have key : ∀ m : ℕ, ∀ p, Q p → dist p d ≤ m → Q d := by
    intro m
    induction m with
    | zero =>
      intro p hp hd
      have : p = d := dist_le_zero.1 (by simpa using hd)
      rwa [this] at hp
    | succ m ih =>
      intro p hp hd
      by_cases hpd : p = d
      · rwa [hpd] at hp
      obtain ⟨w, hw, s, s0, s1, hs, hx⟩ := h p hp hpd
      have hdw : dist w d = (1 - s) * dist p d := by
        refine (sq_eq_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).1 ?_
        rw [mul_pow, sq_dist2, sq_dist2, hx 0, hx 1]; ring
      refine ih w hw ?_
      push_cast at hd
      rcases hs with hs | hs
      · rw [hdw, hs]; simp
      · rw [hdw]; linarith
  exact key ⌈dist p d⌉₊ p hp (Nat.le_ceil _)

/-- While targets are left, the next one gets filled. -/
private theorem Inv.leaves (R : ARun p2 F A) (hF : F.card = n) (hn : 3 ≤ n) {k : ℕ} {a r : Fin n}
    {t : ℕ} (hI : ∀ s ≥ t, Inv (tgt F) k a r (A s)) : False := by
  -- the states in which the mover is idle
  let Id : Fin 10 → P → Prop := fun ℓ p =>
    ∃ s ≥ t, (A s).pend r = none ∧ (A s).C r = p ∧ (A s).lt r = ℓ
  have next : ∀ {ℓ p}, Id ℓ p → ∃ l ≥ t, (A l).C r = p ∧ (A l).lt r = ℓ ∧
      ∃ ℓ' w, Fixes p2 F (A l) r ℓ' w ∧ Id ℓ' w := by
    rintro ℓ p ⟨s, hs, h1, h2, h3⟩
    obtain ⟨l, hl, ℓ', w, g1, g2, g3, s', hs', g4, g5, g6⟩ := R.cycle h1
    exact ⟨l, by omega, g1.trans h2, g2.trans h3, ℓ', w, g3, s', by omega, g4, g5, g6⟩
  have nodone : ∀ p, ¬ Id done p := by
    rintro p ⟨s, hs, -, -, h⟩
    rcases (hI s hs).base.mov with g | g <;> rw [g.1] at h <;> exact absurd h (by decide)
  have hter : ∀ p, ¬ Id terminal p := fun p hp => by
    have h1 : Id terminal (tgt F k) := by
      refine reaches (Q := Id terminal) (fun p hp hne => ?_) hp
      obtain ⟨l, hl, g1, g2, ℓ', w, ⟨v, L, e, E, hout⟩, g3⟩ := next hp
      have := hout _ _ (((hI l hl).base.travel_look rfl hF hn E g2).trans
        (ite_eq_right (by rw [g1]; exact hne)))
      rw [this.1] at g3
      exact ⟨w, g3, g1 ▸ this.2⟩
    obtain ⟨l, hl, g1, g2, ℓ', w, ⟨v, L, e, E, hout⟩, g3⟩ := next h1
    have := hout _ _ (((hI l hl).base.travel_look rfl hF hn E g2).trans (ite_eq_left g1))
    rw [this.1] at g3
    exact nodone _ g3
  have hoff2 : ∀ x, 2 ≤ x → ¬ Id off (pt2 2 x) := fun x hx hp => by
    obtain ⟨l, hl, g1, g2, ℓ', w, ⟨v, L, e, E, hout⟩, g3⟩ := next hp
    have := hout _ _ (((hI l hl).base.mover_look rfl hF E g2).trans
      ((ite_eq_right (by rw [g1]; simp)).trans (ite_eq_right (by rw [g1]; simpa using hx))))
    rw [this.1] at g3
    exact hter _ g3
  have hoff1 : ∀ x, ¬ Id off (pt2 2 x) := fun x hp => by
    by_cases hx : 2 ≤ x
    · exact hoff2 x hx hp
    refine hoff2 2 le_rfl ((reaches (Q := fun p => Id off p ∧ p 0 = 2 ∧ p 1 ≤ 2) (d := pt2 2 2)
      (fun p hp hne => ?_) ⟨hp, rfl, (not_le.1 hx).le⟩).1)
    obtain ⟨hp, h0, h1⟩ := hp
    have h1' : p 1 < 2 := lt_of_le_of_ne h1 fun h => hne (ext2 h0 h)
    obtain ⟨l, hl, g1, g2, ℓ', w, ⟨v, L, e, E, hout⟩, g3⟩ := next hp
    have := hout _ _ (((hI l hl).base.mover_look rfl hF E g2).trans
      ((ite_eq_right (by rw [g1, h0]; simp)).trans (ite_eq_left (by rw [g1]; exact h1'))))
    rw [this.1] at g3
    rw [g1, h0] at this
    obtain ⟨-, hst⟩ := this
    refine ⟨w, ⟨g3, ?_⟩, hst⟩
    obtain ⟨s, s0, s1, -, hx⟩ := hst
    have x0 := hx 0; have x1 := hx 1
    simp only [pt2_zero, pt2_one] at x0 x1
    exact ⟨by rw [x0, h0]; ring, by rw [x1]; nlinarith⟩
  have hoff : ∀ p, ¬ Id off p := fun p hp => by
    have h2 : ∀ q, Id off q → 2 ≤ q 0 := by
      rintro q ⟨s, hs, -, h1, h2⟩
      rcases (hI s hs).base.mov with g | g
      · rw [← h1]; exact g.2.2.1
      · rw [g.1] at h2; exact absurd h2 (by decide)
    refine hoff1 (p 1) ((reaches (Q := fun q => Id off q ∧ q 1 = p 1) (d := pt2 2 (p 1))
      (fun q hq hne => ?_) ⟨hp, rfl⟩).1)
    obtain ⟨hq, h1⟩ := hq
    have h0 : 2 < q 0 := lt_of_le_of_ne (h2 q hq) fun h => hne (ext2 h.symm h1)
    obtain ⟨l, hl, g1, g2, ℓ', w, ⟨v, L, e, E, hout⟩, g3⟩ := next hq
    have := hout _ _ (((hI l hl).base.mover_look rfl hF E g2).trans
      (ite_eq_left (by rw [g1]; exact h0)))
    rw [this.1] at g3
    rw [g1, h1] at this
    refine ⟨w, ⟨g3, ?_⟩, this.2⟩
    obtain ⟨-, s, -, -, -, hx⟩ := this
    have x1 := hx 1
    simp only [pt2_one] at x1
    rw [x1, h1]; ring
  obtain ⟨s, hs, -, hidle⟩ := R.fair r t
  rcases (hI (s + 1) (by omega)).base.mov with g | g
  · exact hoff _ ⟨s + 1, by omega, hidle, rfl, g.1⟩
  · exact hter _ ⟨s + 1, by omega, hidle, rfl, g.1⟩

/-- **All targets but `0` get filled.** -/
private theorem Inv.reaches_last (R : ARun p2 F A) (hF : F.card = n) (hn : 3 ≤ n) {a : Fin n} :
    ∀ k r t, Inv (tgt F) k a r (A t) → ∃ s ≥ t, Last (tgt F) a (A s) := by
  intro k
  induction k with
  | zero => intro r t I; exact absurd I.base.hk (by omega)
  | succ k ih =>
    intro r t I
    by_contra hno
    refine Inv.leaves R hF hn (k := k + 1) (a := a) (r := r) (t := t) fun s hs => ?_
    induction s, hs using Nat.le_induction with
    | base => exact I
    | succ s hs J =>
      rcases (J.step rfl hF hn (R.step s)).2 with h | ⟨k', r', hk, h⟩ | ⟨-, h⟩
      · exact h
      · obtain rfl : k = k' := by omega
        obtain ⟨u, hu, h⟩ := ih r' (s + 1) h
        exact absurd ⟨u, by omega, h⟩ hno
      · exact absurd ⟨s + 1, by omega, h⟩ hno

/-- **Stage 2 in relative coordinates**: every event is swept collision free, and from some time on
the robots stand on the targets. -/
theorem stage_run (R : ARun p2 F A) (hF : F.card = n) (hn : 3 ≤ n) {a r : Fin n} {k : ℕ}
    (I : Inv (tgt F) k a r (A 0)) :
    (∀ t, SweptFree .touchAllowed (A t).C (A (t + 1)).C) ∧
      ∃ t, (∀ s ≥ t, (A s).C = (A t).C) ∧ Last (tgt F) a (A t) ∧ (A t).C a = tgt F 0 := by
  have hall : ∀ t, (∃ k r, Inv (tgt F) k a r (A t)) ∨ Last (tgt F) a (A t) := by
    intro t
    induction t with
    | zero => exact Or.inl ⟨k, r, I⟩
    | succ t ih =>
      rcases ih with ⟨k, r, h⟩ | h
      · rcases (h.step rfl hF hn (R.step t)).2 with h | ⟨k', r', -, h⟩ | ⟨-, h⟩
        · exact Or.inl ⟨k, r, h⟩
        · exact Or.inl ⟨k', r', h⟩
        · exact Or.inr h
      · exact Or.inr (h.step rfl (R.step t)).2.1
  refine ⟨fun t => ?_, ?_⟩
  · rcases hall t with ⟨k, r, h⟩ | h
    · exact (h.step rfl hF hn (R.step t)).1
    · exact (h.step rfl (R.step t)).1
  obtain ⟨t, -, hL⟩ := Inv.reaches_last R hF hn k r 0 I
  have hLs : ∀ s ≥ t, Last (tgt F) a (A s) := fun s hs => by
    induction s, hs using Nat.le_induction with
    | base => exact hL
    | succ s hs J => exact (J.step rfl (R.step s)).2.1
  let Id : P → Prop := fun p => ∃ s ≥ t, (A s).pend a = none ∧ (A s).C a = p
  obtain ⟨s0, hs0, -, hidle⟩ := R.fair a t
  have hId : Id (tgt F 0) := by
    refine reaches (Q := Id) (fun p hp _ => ?_) ⟨s0 + 1, by omega, hidle, rfl⟩
    obtain ⟨s, hs, h1, h2⟩ := hp
    obtain ⟨l, hl, ℓ', w, g1, -, ⟨v, L, e, E, hout⟩, s', hs', g4, g5, -⟩ := R.cycle h1
    have := hout _ _ ((hLs l (by omega)).look rfl E)
    exact ⟨w, ⟨s', by omega, g4, g5⟩, by rw [← h2, ← g1]; exact this.2⟩
  obtain ⟨u, hu, hu1, hu2⟩ := hId
  -- the leader stays at target `0`
  have hst : ∀ s ≥ u, (A s).C = (A u).C ∧ (A s).C a = tgt F 0 ∧
      ∀ ℓ w, (A s).pend a = some (ℓ, w) → w = tgt F 0 := fun s hs => by
    induction s, hs using Nat.le_induction with
    | base => exact ⟨rfl, hu2, fun ℓ w h => by rw [hu1] at h; cases h⟩
    | succ s hs J =>
      obtain ⟨J1, J2, J3⟩ := J
      have hM := hLs s (by omega)
      have hoth := (hM.step rfl (R.step s)).2.2
      have ha : (A (s + 1)).C a = tgt F 0 ∧
          ∀ ℓ w, (A (s + 1)).pend a = some (ℓ, w) → w = tgt F 0 := by
        rcases R.step s with h | ⟨i, ⟨hp, ℓ, w, h, v, L, e, E, hout⟩ |
          ⟨ℓ, w, q, hp, hq, hC, -, hpd⟩⟩
        · rw [h]; exact ⟨J2, J3⟩
        · rw [h]
          refine ⟨J2, fun ℓ' w' h' => ?_⟩
          by_cases hai : a = i
          · subst hai
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h'
            have := (hout _ _ (hM.look rfl E)).2
            rw [J2] at this
            rw [← h'.2]; exact this.self
          · simp only [Function.update_of_ne hai] at h'
            exact J3 ℓ' w' h'
        · by_cases hai : a = i
          · subst hai
            have hw := J3 ℓ w hp
            rw [J2, hw, segment_same] at hq
            refine ⟨by rw [hC, Function.update_self]; exact hq, fun ℓ' w' h' => ?_⟩
            rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_self] at h'
            · simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.2, hw]
            · cases h'
          · refine ⟨by rw [hC, Function.update_of_ne hai, J2], fun ℓ' w' h' => J3 ℓ' w' ?_⟩
            rcases hpd with hpd | ⟨-, hpd⟩ <;> rw [hpd, Function.update_of_ne hai] at h' <;>
              exact h'
      refine ⟨funext fun j => ?_, ha⟩
      by_cases hj : j = a
      · rw [hj, ha.1, hu2]
      · rw [hoth j hj, J1]
  exact ⟨u, fun s hs => (hst s hs).1, hLs u hu, hu2⟩

end Progress

/-! ## From the run of the program to relative coordinates -/

section Bridge

variable {n : ℕ} {F : Multiset P} {p2 : PatternRule} {O : P} {E : ℝ}

/-- The state of the program in coordinates relative to `O` with *up* `E`. -/
def absA (p2 : PatternRule) (F : Multiset P) (O : P) (E : ℝ) (g : GS n (Fin 10)) : ASt n where
  C := fun i => rel O E (g.pos i)
  lt := g.lt
  pend := fun i => match g.ph i with
    | .idle => none
    | .looked Fr τ cf =>
        let out := runRuleTwo p2 stageTwoRule F (oview .unlimited (fatSight n) Fr cf i)
        some (out.1, rel O E (stopPoint (cf i).1 (Fr.toGlobal out.2) τ 1))
    | .moving y => some (g.lt i, rel O E y)

/-- A one-axis frame of scale `1` in relative coordinates. -/
private theorem frame_rel (hE : E = 1 ∨ E = -1) {Fr : Frame}
    (h : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) :
    ∃ L e, (e = 1 ∨ e = -1) ∧ (∀ x, Fr.toLocal x = fromL L e (rel O E x)) ∧
      ∀ d, Fr.toGlobal (fromL L e d) = fromL O E d := by
  obtain ⟨h0, h1, hs⟩ := h
  have k := congrFun (congrFun Fr.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at k
  have k0 := congrFun (congrFun Fr.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, k] at k0
  have hR : Fr.R 0 0 = 1 ∨ Fr.R 0 0 = -1 := mul_self_eq_one_iff.1 k0
  have a0 : ∀ x : P, Fr.toLocal x 0 = Fr.R 0 0 * (x 0 - Fr.origin 0) := fun x => by
    simp [Frame.toLocal, h0, hs]
  have a1 := toLocal_axis h0 h1 hs
  have key : ∀ x, Fr.toLocal x = fromL (Fr.toLocal O) (Fr.R 0 0 * E) (rel O E x) := fun x => by
    refine ext2 ?_ ?_
    · rw [fromL_zero, rel_zero, a0, a0]
      rcases hE with rfl | rfl <;> ring
    · rw [fromL_one, rel_one, a1, a1]; ring
  refine ⟨Fr.toLocal O, Fr.R 0 0 * E, ?_, key, fun d => ?_⟩
  · rcases hR with h | h <;> rcases hE with rfl | rfl <;> simp [h]
  · have := key (fromL O E d)
    rw [rel_fromL hE] at this
    rw [← this, Frame.toGlobal_toLocal]

private theorem eye_of_view (hE : E = 1 ∨ E = -1) {Fr : Frame} {g : GS n (Fin 10)}
    (hinj : Function.Injective g.pos) {L : P} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hloc : ∀ x, Fr.toLocal x = fromL L e (rel O E x)) (i : Fin n) :
    Eye (fun j => rel O E (g.pos j)) g.lt i (reindexPlaneView (a := .both) (j := 0)
      (oview .unlimited (fatSight n) Fr (cur g) i)) L e := by
  refine ⟨he, hloc _, rfl, fun q => mem_lights.trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨j, h1, h2, rfl⟩, -⟩
    exact ⟨j, h1, (sees_rel hE).2 h2, by rw [hloc]; rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    refine ⟨⟨j, h1, (sees_rel hE).1 h2, by rw [hloc]; rfl⟩, fun h => h1 (hinj ?_)⟩
    have h3 : fromL L e (rel O E (g.pos j)) = fromL L e (rel O E (g.pos i)) :=
      h.trans (hloc _)
    rw [← fromL_rel hE (L := O) (g.pos j), fromL_inj he h3, fromL_rel hE]

private theorem stops_stopPoint (hE : E = 1 ∨ E = -1) (p d : P) (τ : ℝ) :
    Stops (rel O E p) d (rel O E (stopPoint p (fromL O E d) τ 1)) := by
  have key : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (s = 1 ∨ 1 ≤ s * dist p (fromL O E d)) ∧
      ∀ k, stopPoint p (fromL O E d) τ 1 k = p k + s * (fromL O E d k - p k) := by
    unfold stopPoint
    split_ifs with h1 h2 h3
    · exact ⟨1, zero_le_one, le_rfl, Or.inl rfl, fun k => by ring⟩
    · exact ⟨τ, h2.1, (not_le.1 h1).le, Or.inr h2.2, fun k => by simp⟩
    · have hd : 0 < dist p (fromL O E d) := one_pos.trans_le h3.2
      exact ⟨1 / dist p (fromL O E d), by positivity, (div_le_one hd).2 h3.2,
        Or.inr (by rw [div_mul_cancel₀ _ hd.ne']), fun k => by simp⟩
    · exact ⟨1, zero_le_one, le_rfl, Or.inl rfl, fun k => by ring⟩
  obtain ⟨s, s0, s1, hs, hx⟩ := key
  refine ⟨s, s0, s1, ?_, fun k => ?_⟩
  · rwa [← dist_rel hE (L := O), rel_fromL hE] at hs
  · fin_cases k
    · simp only [Fin.zero_eta, rel_zero, hx 0, fromL_zero]
      rcases hE with rfl | rfl <;> ring
    · simp only [Fin.mk_one, rel_one, hx 1, fromL_one]; ring

private theorem update_rel (f : Fin n → P) (i : Fin n) (q : P) :
    (fun j => rel O E (Function.update f i q j)) =
      Function.update (fun j => rel O E (f j)) i (rel O E q) := by
  funext j
  by_cases h : j = i
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- One event of the program is one event in relative coordinates. -/
private theorem abs_step (hE : E = 1 ∨ E = -1) {g : GS n (Fin 10)} (hinj : Function.Injective g.pos)
    {fr : Fin n → Frame} (hfr : ∀ i, (fr i).R 0 1 = 0 ∧ (fr i).R 1 1 = 1 ∧ (fr i).scale = 1)
    (tr : Fin n → ℝ) (ev : Ev n P) :
    AStep p2 F (absA p2 F O E g) (absA p2 F O E
      (gstep .unlimited (fatSight n) (.nonRigid 1) (runRuleTwo p2 stageTwoRule F) g fr tr ev)) := by
  have hsame : ∀ i (x : GPh n (Fin 10)), g.ph i = x → Function.update g.ph i x = g.ph :=
    fun i x h => by rw [← h, Function.update_eq_self]
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · cases hp : g.ph i with
    | idle =>
      obtain ⟨L, e, he, hloc, hglob⟩ := frame_rel (O := O) hE (hfr i)
      refine Or.inr ⟨i, Or.inl ⟨by simp [absA, hp],
        (runRuleTwo p2 stageTwoRule F (oview .unlimited (fatSight n) (fr i) (cur g) i)).1,
        rel O E (stopPoint (g.pos i) ((fr i).toGlobal
          (runRuleTwo p2 stageTwoRule F (oview .unlimited (fatSight n) (fr i) (cur g) i)).2)
          (tr i) 1), ?_, _, L, e, eye_of_view hE hinj he hloc i, fun ℓ' d h => ?_⟩⟩
      · simp only [gstep, hp, absA, ASt.mk.injEq, true_and]
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; rfl
        · simp only [Function.update_of_ne hj]
      · have h' : runRuleTwo p2 stageTwoRule F (oview .unlimited (fatSight n) (fr i) (cur g) i) =
            (ℓ', fromL L e d) := h
        rw [h']
        refine ⟨rfl, ?_⟩
        simp only [hglob]
        exact stops_stopPoint hE _ _ _
    | looked _ _ _ => left; simp only [gstep, hp]
    | moving _ => left; simp only [gstep, hp]
  · cases hp : g.ph i with
    | looked Fr τ cf =>
      refine Or.inr ⟨i, Or.inr ⟨_, _, rel O E (g.pos i), by simp only [absA, hp]; rfl,
        left_mem_segment ℝ _ _, ?_, ?_, Or.inl ?_⟩⟩
      · simp only [gstep, hp, absA, Function.update_eq_self]
      · simp only [gstep, hp, absA]
      · simp only [gstep, hp, absA]
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; rfl
        · simp only [Function.update_of_ne hj]
    | idle => left; simp only [gstep, hp]
    | moving _ => left; simp only [gstep, hp]
  · cases hp : g.ph i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · refine Or.inr ⟨i, Or.inr ⟨g.lt i, rel O E y, rel O E q, by simp only [absA, hp],
          rel_mem_segment hq, ?_, ?_, Or.inl ?_⟩⟩
        · simp only [gstep, hp, hq, ite_true, absA, update_rel]
        · simp only [gstep, hp, hq, ite_true, absA, Function.update_eq_self]
        · simp only [gstep, hp, hq, ite_true, absA]
          funext j
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self, hp]
          · simp only [Function.update_of_ne hj]
      · left; simp only [gstep, hp, hq, ite_false]
    | idle => left; simp only [gstep, hp]
    | looked _ _ _ => left; simp only [gstep, hp]
  · cases hp : g.ph i with
    | moving y =>
      refine Or.inr ⟨i, Or.inr ⟨g.lt i, rel O E y, rel O E y, by simp only [absA, hp],
        right_mem_segment ℝ _ _, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩⟩
      · simp only [gstep, hp, absA, update_rel]
      · simp only [gstep, hp, absA, Function.update_eq_self]
      · simp only [gstep, hp, absA]
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
        · simp only [Function.update_of_ne hj]
    | idle => left; simp only [gstep, hp]
    | looked _ _ _ => left; simp only [gstep, hp]

/-- The invariant holds at a leader boundary whose held *Looks* are fresh. -/
private theorem inv_start (hF : F.card = n) (hn : 3 ≤ n) (hnd : F.Nodup) {g : GS n (Fin 10)}
    (hB : LeaderBoundary (runRuleTwo p2 stageTwoRule F) g) (hf : Fresh g) :
    ∃ (a r : Fin n) (E : ℝ) (k : ℕ), (E = 1 ∨ E = -1) ∧
      Inv (tgt F) k a r (absA p2 F (g.pos a) E g) := by
  obtain ⟨⟨a, hla, hoth, hside⟩, hfat, hpn⟩ := hB
  obtain ⟨E, hE, hup⟩ : ∃ E : ℝ, (E = 1 ∨ E = -1) ∧
      ∀ i, i ≠ a → 4 ≤ E * (g.pos i 0 - g.pos a 0) := by
    rcases hside with h | h
    · exact ⟨1, Or.inl rfl, fun i hi => by linarith [h i hi]⟩
    · exact ⟨-1, Or.inr rfl, fun i hi => by linarith [h i hi]⟩
  have hT := tgt_spec hnd
  have tg : Tg n (tgt F) := ⟨hT.top, fun i j h1 h2 => hT.gap i j h1 (by omega),
    fun j h => hT.right j (by omega)⟩
  have hnodone : ∀ i, g.lt i ≠ done := fun i h => by
    by_cases hi : i = a
    · rw [hi, hla] at h; exact absurd h (by decide)
    · rw [(hoth i hi).1] at h; exact absurd h (by decide)
  have hstill : ∀ i ℓ w, (absA p2 F (g.pos a) E g).pend i = some (ℓ, w) →
      ℓ = g.lt i ∧ w = rel (g.pos a) E (g.pos i) := fun i ℓ w h => by
    have h1 := hpn i
    cases hp : g.ph i with
    | idle => simp [absA, hp] at h
    | moving y =>
      simp only [hp] at h1
      simp only [absA, hp, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, by rw [← h.2, h1]⟩
    | looked Fr τ cf =>
      simp only [hp] at h1
      simp only [absA, hp, Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨h.1.symm.trans h1.1, ?_⟩
      rw [← h.2, h1.2, hf i Fr τ cf hp]
      have := (stops_stopPoint (O := g.pos a) hE (g.pos i) (rel (g.pos a) E (g.pos i)) τ).self
      rwa [fromL_rel hE] at this
  obtain ⟨r, hr, B⟩ := exists_mover (T := tgt F) (k := n - 1) (a := a)
    (C := fun i => rel (g.pos a) E (g.pos i)) (lt := g.lt) tg (by omega)
    (fun i j hij => by rw [dist_rel hE]; exact hfat i j hij) hla (by simp) (by simp)
    (fun i h => absurd h (hnodone i)) (fun j h1 h2 => by omega)
    (fun i hi => Or.inr ⟨(hoth i hi).1, hup i hi, by simp [(hoth i hi).2]⟩)
    (by
      have : (Finset.univ.filter fun i => g.lt i = done) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ => hnodone i
      rw [this, Finset.card_empty]; omega)
  refine ⟨a, r, E, n - 1, hE, B, fun i _ ℓ w h => hstill i ℓ w h, fun ℓ w h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := hstill r ℓ w h
    refine Or.inl ⟨hr, h1.trans hr, ?_⟩
    rw [h2]
    refine ⟨?_, le_rfl, le_rfl, Or.inl rfl⟩
    rcases B.mov with g | g
    · exact g.2.2.1
    · rw [g.1] at hr; exact absurd hr (by decide)
  · have h' : g.lt r = terminal := h
    rw [hr] at h'; exact absurd h' (by decide)

private theorem swept_rel (hE : E = 1 ∨ E = -1) {c d : Config n}
    (h : SweptFree .touchAllowed (fun i => rel O E (c i)) fun i => rel O E (d i)) :
    SweptFree .touchAllowed c d := fun i j hij p hp q hq => by
  have h1 : 2 ≤ dist (rel O E p) (rel O E q) :=
    h i j hij _ (rel_mem_segment hp) _ (rel_mem_segment hq)
  rw [dist_rel hE] at h1; exact h1

/-- Robots on the targets form the pattern. -/
private theorem similar_of_targets (hE : E = 1 ∨ E = -1) (hF : F.card = n) (hnd : F.Nodup)
    {a : Fin n} {A : ASt n} (hL : Last (tgt F) a A) (ha : A.C a = tgt F 0) {c : Config n}
    (hc : A.C = fun i => rel O E (c i)) : Specs.SimilarTo c F := by
  obtain ⟨σ, ⟨ρ, hρ, hσ⟩, hmap⟩ := (tgt_spec hnd).sim
  have hinj := fat_inj hL.fat
  have hn := hL.hn
  have hset : Finset.univ.val.map A.C = (Multiset.range n).map (tgt F) := by
    refine (Multiset.Nodup.ext (Finset.univ.nodup.map hinj) ?_).2 fun x => ?_
    · refine Multiset.Nodup.map_on (fun i hi j hj h => ?_) (Multiset.nodup_range n)
      exact hL.tg.inj (Multiset.mem_range.1 hi) (Multiset.mem_range.1 hj) (by rw [h])
    · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i = a
        · exact ⟨0, by omega, by rw [hi, ha]⟩
        · obtain ⟨-, j, -, h2, h3⟩ := hL.dn i hi; exact ⟨j, h2, h3.symm⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.eq_zero_or_pos j with h | h
        · exact ⟨a, by rw [ha, h]⟩
        · obtain ⟨i, -, hi⟩ := hL.full j h hj; exact ⟨i, hi⟩
  refine ⟨fun x => fromL O E (σ x), ⟨ρ, hρ, fun x y => by rw [dist_fromL hE, hσ]⟩, ?_⟩
  have h1 : F.map (fun x => fromL O E (σ x)) = (F.map σ).map (fromL O E) := by
    rw [Multiset.map_map]; rfl
  rw [h1, hmap, hF, ← hset, Multiset.map_map, hc]
  refine Multiset.map_congr rfl fun i _ => ?_
  exact (fromL_rel hE _).symm

end Bridge

end Stage2

open Stage2 in
/-- **Stage 2 of our repaired program** ([Bose2020Fat] Thm 7, p. 18, for the program of
`ProtocolTwo`, not for the printed Algorithm 4): from every leader configuration whose pending
actions are no-ops and whose held *Looks* are fresh, every fair ASYNC run with non-rigid moves and
one-axis frames of scale `1` keeps the discs apart, forms the pattern and stops. -/
theorem stageTwoTwo : StageTwoTwo := by
  refine ⟨stageTwoRule, fun p2 F n hF hn hnd g fr tr ev hR hfr hB hf => ?_⟩
  obtain ⟨a, r, E, k, hE, I⟩ := inv_start (p2 := p2) hF hn hnd hB hf
  set O := (g 0).pos a
  -- positions stay distinct, so every event is one in relative coordinates
  have hfat : ∀ t, FatConfig (g t).pos → AStep p2 F (absA p2 F O E (g t))
      (absA p2 F O E (g (t + 1))) := fun t h => by
    rw [hR.step t]
    exact abs_step hE (fat_inj h) (hfr t) (tr t) (ev t)
  have hback : ∀ {t}, FatConfig (absA p2 F O E (g t)).C → FatConfig (g t).pos :=
    fun h i j hij => (h i j hij).trans_eq (dist_rel hE _ _)
  have hinv : ∀ t, (∃ k r, Inv (tgt F) k a r (absA p2 F O E (g t))) ∨
      Last (tgt F) a (absA p2 F O E (g t)) := fun t => by
    induction t with
    | zero => exact Or.inl ⟨k, r, I⟩
    | succ t ih =>
      rcases ih with ⟨k, r, h⟩ | h
      · rcases (h.step rfl hF hn (hfat t (hback h.base.fat))).2 with h | ⟨k', r', -, h⟩ | ⟨-, h⟩
        · exact Or.inl ⟨k, r, h⟩
        · exact Or.inl ⟨k', r', h⟩
        · exact Or.inr h
      · exact Or.inr (h.step rfl (hfat t (hback h.fat))).2.1
  have hF' : ∀ t, FatConfig (g t).pos := fun t => by
    rcases hinv t with ⟨k, r, h⟩ | h
    · exact hback h.base.fat
    · exact hback h.fat
  have R : ARun p2 F fun t => absA p2 F O E (g t) := by
    refine ⟨fun t => hfat t (hF' t), fun i t => ?_⟩
    obtain ⟨s, hs, he, y, hy⟩ := hR.fair i t
    refine ⟨s, hs, by simp [absA, hy], ?_⟩
    have : (g (s + 1)).ph i = .idle := by rw [hR.step, he]; exact gstep_arrive_idle hy
    simp [absA, this]
  obtain ⟨hsw, t, hstop, hL, ha⟩ := stage_run R hF hn I
  refine ⟨⟨hF', t, fun i t' ht' => ?_, similar_of_targets hE hF hnd hL ha rfl⟩,
    fun t => swept_rel hE (hsw t)⟩
  have h1 : rel O E ((g t').pos i) = rel O E ((g t).pos i) := congrFun (hstop t' ht') i
  show (g t').pos i = (g t).pos i
  rw [← fromL_rel hE (L := O) ((g t').pos i), h1, fromL_rel hE]

end
end MobilityMatters.Survey.PatternFormation.BoseFat.Two
