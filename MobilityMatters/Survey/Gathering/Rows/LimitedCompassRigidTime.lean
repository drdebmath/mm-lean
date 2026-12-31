module

public import MobilityMatters.Survey.Gathering.Rows.LimitedCompassRigid
public import MobilityMatters.Survey.Gathering.LimitedCompassRule
public import MobilityMatters.Assemble.Plane.InitialDiameter

@[expose] public section

/-!
# Gathering, variant `limited_compass_rigid`: the program of the row has no `O(Δ₀)` epoch bound

Hub task 7348.  The row `obligation_Poudel2021TimeOptimal_limited_compass_rigid_0` is proved for
finite time only, with the program `rigidAlgo`, the algorithm of [Flocchini2005Limited] §3
(pp. 154-156) at `V = 1`.  The survey records the time `O(Δ₀)` epochs of [Poudel2021TimeOptimal]
Theorem 3 (p. 21).  This file shows that `rigidAlgo` does not have that bound, nor any bound in `Δ₀`.

**The start** (`limitedCompassRigidTime_world m`): `m + 2` robots on a unit segment, robot `i` at
`(i / (m + 1), 0)`.  All see each other and `Δ₀ = 1`.  Only a robot with nobody to its left moves,
and it moves to the next `x`-coordinate.  In the synchronous schedule robot `i` stands at
`max i t / (m + 1)` after `t ≤ m + 1` rounds, and each round is an epoch.

| statement | Lean name | hypotheses | status |
|---|---|---|---|
| every uniform epoch bound of the program on this start is at least `m + 1` | `limitedCompassRigidTime_bound` | none | PROVED |
| the time of the model on this start is at least `m + 1` | `limitedCompassRigidTime_time` | the time is bounded on it (`timeBounded`; without it the model's `time` is the junk value `0`) | PROVED |
| `Δ₀ = 1` on this start | `limitedCompassRigidTime_delta0` | none | PROVED |
| the start is square-connected at `1 / √10`, the connectivity range of [Poudel2021TimeOptimal] p. 4 at viewing range 1 | `limitedCompassRigidTime_square` | `3 ≤ m` | PROVED |
| no function of `⌈Δ₀⌉` bounds the time of the program, even on square-connected starts only | `limitedCompassRigidTime_no_bound` | none | PROVED |
| the time of the program is not `O(⌈Δ₀⌉)` | `limitedCompassRigidTime_not_bigO` | none | PROVED |
| some other program has `O(Δ₀)` epochs at the row's model | - | - | OPEN, not stated |
| [Poudel2021TimeOptimal] Theorem 3 in its own setting (its program, square-connected starts) | - | - | NOT STATED here |

**What this does not say.**  It refutes the bound for one program, not the row.  In the model of the
row the viewing range equals the connectivity range of the starts; for that case the source itself
conjectures (p. 4) that no program has `O(D_E)` epochs in ASYNC, even with both axes agreed.  Its
Theorem 3 needs a viewing range larger than the connectivity range (Lemma 8, p. 21).
-/

namespace MobilityMatters.Survey.Gathering.RowsLimitedCompassRigidTime

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane (P Frame Config PlaneAdv visiblePositions visibleRobots
  mem_compassFrames_similarity)
open MobilityMatters.Survey.Gathering.LimitedCompassProgram
open MobilityMatters.Survey.Gathering.RowsLimitedCompassRigid

noncomputable section

/-! ## The rule on a horizontal line -/

/-- The point `(x, 0)`. -/
def limitedCompassRigidTime_pt (x : ℝ) : P := !₂[x, 0]

theorem limitedCompassRigidTime_dist (a b : ℝ) :
    dist (limitedCompassRigidTime_pt a) (limitedCompassRigidTime_pt b) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [limitedCompassRigidTime_pt, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- A robot that sees somebody to its left stays. -/
theorem limitedCompassRigidTime_stay {p q : P} {S : Finset P} (hq : q ∈ S) (hl : q 0 < p 0)
    (hd : dist q p ≤ 1) : flDest p S = p := by
  unfold flDest
  exact ite_eq_left (Or.inl ⟨q, by
    simp only [leftPts, nearPts, Finset.mem_filter]; exact ⟨⟨hq, hd⟩, hl⟩⟩)

/-- A leftmost robot of a horizontal line goes to the next `x`-coordinate. -/
theorem limitedCompassRigidTime_go {p r : P} {S : Finset P} (hy : ∀ q ∈ S, q 1 = p 1)
    (hx : ∀ q ∈ S, p 0 ≤ q 0) (hr : r ∈ S) (hpr : p 0 < r 0) (hd : dist r p ≤ 1)
    (hmin : ∀ q ∈ S, p 0 < q 0 → r 0 ≤ q 0) : flDest p S = !₂[r 0, p 1] := by
  have hne : ¬ ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty) := by
    rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · simp only [leftPts, nearPts, Finset.mem_filter] at hq
      exact absurd (hx q hq.1.1) (not_le.2 hq.2)
    · simp only [abovePts, nearPts, Finset.mem_filter] at hq
      exact absurd (hy q hq.1.1) (ne_of_gt hq.2.2)
  have hb : ¬ (belowPts p S).Nonempty := by
    rintro ⟨q, hq⟩
    simp only [belowPts, nearPts, Finset.mem_filter] at hq
    exact absurd (hy q hq.1.1) (ne_of_lt hq.2.2)
  have hmem : r ∈ rightPts p S := by
    simp only [rightPts, nearPts, Finset.mem_filter]; exact ⟨⟨hr, hd⟩, hpr⟩
  have hR : (rightPts p S).Nonempty := ⟨r, hmem⟩
  have hinf : (rightPts p S).inf' hR (fun x => x 0) = r 0 := by
    apply le_antisymm
    · exact Finset.inf'_le (fun x : P => x 0) hmem
    · apply Finset.le_inf'
      intro q hq
      simp only [rightPts, nearPts, Finset.mem_filter] at hq
      exact hmin q hq.1.1 hq.2
  unfold flDest
  rw [ite_eq_right hne, dite_eq_left hR, ite_eq_right hb, hinf]

/-- The positions after `t` rounds: robot `i` at `max i t / (m + 1)`. -/
def limitedCompassRigidTime_pos (m t : ℕ) (i : Fin (m + 2)) : P :=
  limitedCompassRigidTime_pt (((max i.val t : ℕ) : ℝ) / ((m : ℝ) + 1))

theorem limitedCompassRigidTime_close {m a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ m + 1) :
    dist (limitedCompassRigidTime_pt ((a : ℝ) / ((m : ℝ) + 1)))
      (limitedCompassRigidTime_pt ((b : ℝ) / ((m : ℝ) + 1))) ≤ 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ha' : (a : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [limitedCompassRigidTime_dist, ← sub_div, abs_div, abs_of_pos hm, div_le_one hm, abs_le]
  constructor <;> linarith

/-- One synchronous round of the rule: the leftmost group advances by one gap. -/
theorem limitedCompassRigidTime_rule {m t : ℕ} (ht : t ≤ m) (i : Fin (m + 2)) :
    flDest (limitedCompassRigidTime_pos m t i)
      (Finset.univ.image (limitedCompassRigidTime_pos m t)) =
      limitedCompassRigidTime_pos m (t + 1) i := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h0 : ∀ j : Fin (m + 2), (limitedCompassRigidTime_pos m t j) 0 =
      ((max j.val t : ℕ) : ℝ) / ((m : ℝ) + 1) := fun j => by
    simp [limitedCompassRigidTime_pos, limitedCompassRigidTime_pt]
  have h1 : ∀ j : Fin (m + 2), (limitedCompassRigidTime_pos m t j) 1 = 0 := fun j => by
    simp [limitedCompassRigidTime_pos, limitedCompassRigidTime_pt]
  have hmem : ∀ j, limitedCompassRigidTime_pos m t j ∈
      Finset.univ.image (limitedCompassRigidTime_pos m t) :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hlt : ∀ a b : ℕ, (a : ℝ) / ((m : ℝ) + 1) < (b : ℝ) / ((m : ℝ) + 1) ↔ a < b := fun a b => by
    rw [div_lt_div_iff_of_pos_right hm, Nat.cast_lt]
  have hle : ∀ a b : ℕ, (a : ℝ) / ((m : ℝ) + 1) ≤ (b : ℝ) / ((m : ℝ) + 1) ↔ a ≤ b := fun a b => by
    rw [div_le_div_iff_of_pos_right hm, Nat.cast_le]
  have hd : ∀ j l, dist (limitedCompassRigidTime_pos m t j)
      (limitedCompassRigidTime_pos m t l) ≤ 1 :=
    fun j l => limitedCompassRigidTime_close (by omega) (by omega)
  by_cases hi : i.val ≤ t
  · have hr0 := h0 ⟨t + 1, by omega⟩
    rw [limitedCompassRigidTime_go (r := limitedCompassRigidTime_pos m t ⟨t + 1, by omega⟩)
      ?_ ?_ (hmem _) ?_ (hd _ _) ?_]
    · rw [hr0, h1 i]
      have e : max (t + 1) t = max i.val (t + 1) := by omega
      simp only [limitedCompassRigidTime_pos, limitedCompassRigidTime_pt, e]
    · intro q hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [h1, h1]
    · intro q hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [h0, h0, hle]; omega
    · rw [h0, h0, hlt]; simp only; omega
    · intro q hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [h0, h0, h0, hlt, hle]; simp only; omega
  · rw [limitedCompassRigidTime_stay (hmem ⟨t, by omega⟩) ?_ (hd _ _)]
    · have e : max i.val t = max i.val (t + 1) := by omega
      simp only [limitedCompassRigidTime_pos, e]
    · rw [h0, h0, hlt]; simp only; omega

/-! ## One round of the rigid system -/

/-- The position part of a view is the image of the robots in range. Thin application of
`LimitedCompassRule.seen_positions`, the single proof of this fact. -/
theorem limitedCompassRigidTime_seen {k : ℕ} (frame : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions (.limited 1) frame c i) =
      (insert (c i) ((visibleRobots (.limited 1) c i).image c)).image frame.toLocal :=
  MobilityMatters.Survey.Gathering.LimitedCompassRule.seen_positions frame c i

/-- The destination in global coordinates. Thin application of
`LimitedCompassRule.global_destination`, the single proof of this fact. -/
theorem limitedCompassRigidTime_dest {k : ℕ} (frame : Frame) (c : Config k) (i : Fin k)
    (hR : frame.R = 1) (hs : frame.scale = 1) :
    frame.toGlobal (flDest (frame.toLocal (c i))
      (Common.Multiplicity.observe .none (visiblePositions (.limited 1) frame c i))) =
      flDest (c i) (Finset.univ.image c) :=
  MobilityMatters.Survey.Gathering.LimitedCompassRule.global_destination frame c i hR hs

/-- An active robot goes to the destination of the rule. -/
theorem limitedCompassRigidTime_step {k : ℕ} {F : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes_limited_compass_rigid ((rigidProg.run k).at F)).Adv)
    (c : Configuration (PlaneAlgo.system axes_limited_compass_rigid ((rigidProg.run k).at F))
      (planeState axes_limited_compass_rigid.memory)) (i : Fin k) (hi : i ∈ A)
    (hR : ((show PlaneAdv k from adv).frames i).R = 1)
    (hs : ((show PlaneAdv k from adv).frames i).scale = 1) :
    (step _ (PlaneAlgo.algorithm axes_limited_compass_rigid ((rigidProg.run k).at F))
      A adv c i).1.1 =
      flDest ((c i).1.1 : P) (Finset.univ.image fun j => ((c j).1.1 : P)) := by
  rw [step_active_position _ _ A adv c hi]
  exact limitedCompassRigidTime_dest ((show PlaneAdv k from adv).frames i)
    (fun j => ((c j).1.1 : P)) i hR hs

/-! ## The slow run -/

/-- The start: `m + 2` robots on a unit segment. -/
def limitedCompassRigidTime_start (m : ℕ) : PlaneInstance (m + 2) :=
  ⟨limitedCompassRigidTime_pos m 0, 0⟩

/-- The frame with the global coordinates. -/
def limitedCompassRigidTime_frame : Frame where
  origin := 0
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- The program run by `m + 2` robots. -/
abbrev limitedCompassRigidTime_alg (m : ℕ) : PlaneAlgo axes_limited_compass_rigid (m + 2) :=
  (rigidProg.run (m + 2)).at 0

/-- The initial configuration of the start. -/
abbrev limitedCompassRigidTime_conf (m : ℕ) :=
  PlaneInstance.initialConf axes_limited_compass_rigid (limitedCompassRigidTime_alg m)
    (rfl : m + 2 = m + 2) (limitedCompassRigidTime_start m)

/-- The adversary's constant choice. -/
def limitedCompassRigidTime_adv (m : ℕ) : PlaneAdv (m + 2) :=
  ⟨fun _ => limitedCompassRigidTime_frame, fun _ => 1⟩

/-- The synchronous execution from the start. -/
def limitedCompassRigidTime_exec (m : ℕ) :
    Execution (PlaneAlgo.system axes_limited_compass_rigid (limitedCompassRigidTime_alg m))
      (PlaneAlgo.algorithm axes_limited_compass_rigid (limitedCompassRigidTime_alg m)) where
  conf := fun t => Nat.rec (limitedCompassRigidTime_conf m) (fun _ c =>
    step (PlaneAlgo.system axes_limited_compass_rigid (limitedCompassRigidTime_alg m))
      (PlaneAlgo.algorithm axes_limited_compass_rigid (limitedCompassRigidTime_alg m)) Set.univ
      (limitedCompassRigidTime_adv m) c) t
  sched := fun _ => Set.univ
  adv := fun _ => limitedCompassRigidTime_adv m
  step_eq := fun _ => rfl

theorem limitedCompassRigidTime_exec_pos (m : ℕ) : ∀ t ≤ m + 1, ∀ i,
    (((limitedCompassRigidTime_exec m).conf t i).1.1 : P) = limitedCompassRigidTime_pos m t i := by
  intro t
  induction t with
  | zero => intro _ i; rfl
  | succ t ih =>
    intro ht i
    have hx : (fun j => (((limitedCompassRigidTime_exec m).conf t j).1.1 : P)) =
        limitedCompassRigidTime_pos m t := funext (ih (by omega))
    refine (limitedCompassRigidTime_step Set.univ (limitedCompassRigidTime_adv m)
      ((limitedCompassRigidTime_exec m).conf t) i trivial rfl rfl).trans ?_
    rw [hx, ih (by omega) i]
    exact limitedCompassRigidTime_rule (by omega) i

/-- The event run of the synchronous execution. -/
def limitedCompassRigidTime_run (m : ℕ) :
    PlaneEventRun axes_limited_compass_rigid (limitedCompassRigidTime_alg m) :=
  roundRun (limitedCompassRigidTime_exec m)
    (planePaths axes_limited_compass_rigid (limitedCompassRigidTime_alg m))

theorem limitedCompassRigidTime_plain (m : ℕ) :
    (planePaths axes_limited_compass_rigid (limitedCompassRigidTime_alg m)).Plain :=
  planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)

/-- Nobody crashes. -/
def limitedCompassRigidTime_crash (m : ℕ) : PlaneEventCrash (limitedCompassRigidTime_run m) :=
  ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩

/-- The slow run is an admitted run of the model. -/
theorem limitedCompassRigidTime_admitted (m : ℕ) :
    parts_limited_compass_rigid.eventAdmitted axes_limited_compass_rigid
      (limitedCompassRigidTime_conf m) (limitedCompassRigidTime_run m)
      (limitedCompassRigidTime_crash m) := by
  have hfair : (limitedCompassRigidTime_run m).Fair := roundRun_fair _
    (limitedCompassRigidTime_plain m) (by omega) (fun _ t => ⟨t, le_rfl, trivial⟩)
  refine (Compose.Parts.eventAdmitted_of_none _ rfl _ _ _ _).mpr ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact PlaneUnit.withUnit_intro (fun _ _ => mem_compassFrames_similarity.mpr rfl)
      (fun _ _ => rfl)
  · exact Common.AtMostFaulty.empty _
  · exact fun i _ _ T => hfair i T
  · exact fun i t ht =>
      absurd ⟨t, ht⟩ (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) _ i)

/-- `s` rounds contain `s` epochs. -/
theorem limitedCompassRigidTime_epochs (m : ℕ) (C : Set (Fin (m + 2))) : ∀ s a,
    (limitedCompassRigidTime_run m).EpochsOn C s (3 * (m + 2) * a) (3 * (m + 2) * (a + s)) := by
  intro s
  induction s with
  | zero => intro a; exact le_rfl
  | succ s ih =>
    intro a
    refine ⟨3 * (m + 2) * (a + 1), ⟨Nat.mul_le_mul_left _ (by omega), fun i _ => Or.inr
      ⟨3 * (m + 2) * a + i.val, 3 * (m + 2) * a + (2 * (m + 2) + i.val), by omega, by omega, ?_,
        roundRun_looks _ (limitedCompassRigidTime_plain m) (by omega) a i trivial,
        roundRun_completes _ (limitedCompassRigidTime_plain m) (by omega) a i trivial⟩⟩, ?_⟩
    · have := i.isLt
      have e : 3 * (m + 2) * (a + 1) = 3 * (m + 2) * a + 3 * (m + 2) := Nat.mul_succ _ _
      rw [e]; omega
    · have h := ih (a + 1)
      rwa [show a + 1 + s = a + (s + 1) by omega] at h

/-- **Every uniform epoch bound of the program on the start of `m + 2` robots is at least
`m + 1`.** -/
theorem limitedCompassRigidTime_bound (m B : ℕ)
    (hB : (parts_limited_compass_rigid.readings axes_limited_compass_rigid
      goal_limited_compass_rigid).ev.timeBound (m + 2) (rigidProg.run (m + 2))
        ⟨m + 2, limitedCompassRigidTime_start m⟩ B) : m + 1 ≤ B := by
  by_contra hlt
  have hE := limitedCompassRigidTime_epochs m (limitedCompassRigidTime_crash m).crashedᶜ B 0
  rw [Nat.mul_zero, Nat.zero_add] at hE
  obtain ⟨p, hp⟩ : ∃ p, ∀ t ≥ 3 * (m + 2) * B, ∀ i,
      (limitedCompassRigidTime_run m).posAt t i = p :=
    hB rfl (limitedCompassRigidTime_run m) (limitedCompassRigidTime_crash m)
      (limitedCompassRigidTime_admitted m) _ hE
  have hpos : ∀ i, (limitedCompassRigidTime_run m).posAt (3 * (m + 2) * B) i =
      limitedCompassRigidTime_pos m B i := by
    intro i
    refine Eq.trans ?_ (limitedCompassRigidTime_exec_pos m B (by omega) i)
    exact congrArg (fun s => ((s.conf i).1.1 : P))
      (roundRun_state (limitedCompassRigidTime_exec m) (limitedCompassRigidTime_plain m)
        (by omega) B)
  have h : limitedCompassRigidTime_pos m B 0 = limitedCompassRigidTime_pos m B (Fin.last (m + 1)) :=
    ((hpos _).symm.trans (hp _ le_rfl _)).trans ((hp _ le_rfl _).symm.trans (hpos _))
  have h0 := congrArg (fun q : P => q 0) h
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [limitedCompassRigidTime_pos, limitedCompassRigidTime_pt, PiLp.toLp_apply,
    Matrix.cons_val_zero, div_left_inj' hm, Nat.cast_inj, Fin.val_last, Fin.val_zero] at h0
  omega

/-! ## The instance -/

theorem limitedCompassRigidTime_connected {k : ℕ} (G : SimpleGraph (Fin k)) (hk : 0 < k)
    (hadj : ∀ l (hl : l + 1 < k), G.Adj ⟨l, by omega⟩ ⟨l + 1, hl⟩) : G.Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hreach : ∀ l (hl : l < k), G.Reachable ⟨0, hk⟩ ⟨l, hl⟩ := by
    intro l
    induction l with
    | zero => intro hl; rfl
    | succ l ih => intro hl; exact (ih (by omega)).trans (hadj l hl).reachable
  exact ⟨fun u v => (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩

theorem limitedCompassRigidTime_visible (m : ℕ) :
    (Survey.Scattering.visibilityGraph 1 (limitedCompassRigidTime_start m).start).Connected := by
  refine limitedCompassRigidTime_connected _ (by omega) fun l hl => ?_
  rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [Fin.ext_iff], Or.inl (limitedCompassRigidTime_close (by simp only; omega)
    (by simp only; omega))⟩

/-- The instance of the row's model: `m + 2` robots on a unit segment. -/
def limitedCompassRigidTime_world (m : ℕ) : model_limited_compass_rigid.World :=
  ⟨⟨m + 2, limitedCompassRigidTime_start m⟩, by change 2 ≤ m + 2; omega, trivial,
    limitedCompassRigidTime_visible m⟩

/-- `Δ₀ = 1` on the start. -/
theorem limitedCompassRigidTime_delta0 (m : ℕ) :
    worldDelta0 (limitedCompassRigidTime_world m).1 = 1 := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  apply le_antisymm
  · have : Nonempty (Fin (limitedCompassRigidTime_world m).1.1) := ⟨(0 : Fin (m + 2))⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hi : i.val < m + 2 := i.isLt
    have hj : j.val < m + 2 := j.isLt
    exact limitedCompassRigidTime_close (m := m) (a := max i.val 0) (b := max j.val 0)
      (by omega) (by omega)
  · refine le_trans (le_of_eq ?_) (dist_le_configDelta0
      (limitedCompassRigidTime_start m).start 0 (Fin.last (m + 1)))
    change _ = dist (limitedCompassRigidTime_pos m 0 0)
      (limitedCompassRigidTime_pos m 0 (Fin.last (m + 1)))
    simp only [limitedCompassRigidTime_pos, limitedCompassRigidTime_dist, Fin.val_last,
      Fin.val_zero, Nat.max_zero]
    push_cast
    rw [div_self hm]
    norm_num

/-- With at least five robots the start is connected at the square connectivity range `1 / √10`
of [Poudel2021TimeOptimal] p. 4, scaled to viewing range 1. -/
theorem limitedCompassRigidTime_square {m : ℕ} (hm : 3 ≤ m) :
    SquareConnectedStart (1 / Real.sqrt 10) (limitedCompassRigidTime_world m).1 := by
  refine limitedCompassRigidTime_connected (k := m + 2)
    (squareGraph (1 / Real.sqrt 10) (limitedCompassRigidTime_pos m 0)) (by omega) fun l hl => ?_
  have hs : Real.sqrt 10 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 1 / ((m : ℝ) + 1) ≤ 1 / Real.sqrt 10 :=
    one_div_le_one_div_of_le hs0 (by linarith)
  have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  refine ⟨by simp [Fin.ext_iff], ?_, ?_⟩
  · simp only [limitedCompassRigidTime_pos, limitedCompassRigidTime_pt, PiLp.toLp_apply,
      Matrix.cons_val_zero, Nat.max_zero]
    push_cast
    rw [← sub_div, show (l : ℝ) - (l + 1) = -1 by ring, neg_div, abs_neg, abs_of_pos hp]
    exact hq
  · simp only [limitedCompassRigidTime_pos, limitedCompassRigidTime_pt, PiLp.toLp_apply,
      Matrix.cons_val_one, sub_self, abs_zero]
    positivity

/-! ## The time of the model -/

/-- **On the start of `m + 2` robots, `Δ₀ = 1`, the time of the program is at least `m + 1`
epochs**, if it is bounded there at all. -/
theorem limitedCompassRigidTime_time (m : ℕ)
    (hb : model_limited_compass_rigid.timeBounded rigidAlgo (limitedCompassRigidTime_world m)) :
    m + 1 ≤ model_limited_compass_rigid.time rigidAlgo (limitedCompassRigidTime_world m) := by
  classical
  let Rd := parts_limited_compass_rigid.readings axes_limited_compass_rigid
    goal_limited_compass_rigid
  let M := Compose.modelOf axes_limited_compass_rigid goal_limited_compass_rigid Rd
  have hok : TeamOk goal_limited_compass_rigid.team (m + 2) := (limitedCompassRigidTime_world m).2.1
  have hrun : Compose.uniformRun axes_limited_compass_rigid goal_limited_compass_rigid Rd
      (parts_limited_compass_rigid.admitsIdle axes_limited_compass_rigid
        goal_limited_compass_rigid rfl) rigidAlgo () (m + 2) =
      ⟨m + 2, rigidProg.run (m + 2), rigidAlgo.2 (m + 2) hok⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hok
  have hev : Rd.events := ⟨rfl, rfl⟩
  change M.timeBounded (Compose.uniformRun _ _ Rd _ rigidAlgo () (m + 2))
    (limitedCompassRigidTime_world m) at hb
  change m + 1 ≤ M.time (Compose.uniformRun _ _ Rd _ rigidAlgo () (m + 2))
    (limitedCompassRigidTime_world m)
  rw [hrun] at hb ⊢
  change (if Rd.events then ∃ B, Rd.ev.timeBound (m + 2) (rigidProg.run (m + 2))
      ⟨m + 2, limitedCompassRigidTime_start m⟩ B else
    ∃ B, Compose.TimeBound Rd (rigidProg.run (m + 2))
      ⟨m + 2, limitedCompassRigidTime_start m⟩ B) at hb
  rw [ite_eq_left hev] at hb
  change m + 1 ≤ (if Rd.events then Compose.leastBound (Rd.ev.timeBound (m + 2)
      (rigidProg.run (m + 2)) ⟨m + 2, limitedCompassRigidTime_start m⟩) else
    Compose.leastBound (Compose.TimeBound Rd (rigidProg.run (m + 2))
      ⟨m + 2, limitedCompassRigidTime_start m⟩))
  rw [ite_eq_left hev]
  unfold Compose.leastBound
  rw [dite_eq_left hb]
  exact limitedCompassRigidTime_bound m _ (Nat.find_spec hb)

/-- **No function of `⌈Δ₀⌉` bounds the time of the program**, even on the starts that are
square-connected at the range `1 / √10` of [Poudel2021TimeOptimal]. -/
theorem limitedCompassRigidTime_no_bound (f : ℕ → ℕ) :
    ¬ ∀ w : model_limited_compass_rigid.World, SquareConnectedStart (1 / Real.sqrt 10) w.1 →
      model_limited_compass_rigid.timeBounded rigidAlgo w ∧
        model_limited_compass_rigid.time rigidAlgo w ≤ f ⌈worldDelta0 w.1⌉₊ := by
  intro h
  obtain ⟨hb, ht⟩ := h (limitedCompassRigidTime_world (f 1 + 3))
    (limitedCompassRigidTime_square (by omega))
  have := limitedCompassRigidTime_time _ hb
  rw [limitedCompassRigidTime_delta0, Nat.ceil_one] at ht
  omega

/-- **The program of the row does not have the time of the row**: the time slot
`Bound.bigO ⌈Δ₀⌉` fails for `rigidAlgo`. -/
theorem limitedCompassRigidTime_not_bigO :
    ¬ (Bound.holds (Bound.bigO fun w : model_limited_compass_rigid.World => ⌈worldDelta0 w.1⌉₊)
        (model_limited_compass_rigid.time rigidAlgo) ∧
      ∀ w, model_limited_compass_rigid.timeBounded rigidAlgo w) := by
  rintro ⟨⟨C, hC⟩, hb⟩
  exact limitedCompassRigidTime_no_bound (fun d => C * d + C) fun w _ => ⟨hb w, hC w⟩

end

end MobilityMatters.Survey.Gathering.RowsLimitedCompassRigidTime
