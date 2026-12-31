module

public import MobilityMatters.Survey.PatternSequences.DancingSequentialModel

@[expose] public section

/-!
# `pattern-sequences/dancing-sequential`: the generated row is false

Hub task #6863 (piece 4 of the contract on #6843).  The generated row
`obligation_Feletti2026Dancing_dancing_sequential_0` leaves out the survey's bound on the length of
the choreography.  Over `model_dancing_sequential` it says that one program, with one palette,
performs the choreographies of every length (`row_iff`).  This file proves its negation.

**The argument** is the one of [Feletti2026Dancing] Theorem 1 (pp. 8-9), for `n = 2`.  For a program
with `c` colours take the finite choreography point, pair, point, pair, ..., point with `2c² + 1`
points (`dance (2 * c ^ 2)`).  Under round robin, two of the times at which the points are formed have
the same colours and the same robot to move (`2c²` possibilities).  Each robot sees the plane from
its own position (`cenAdv`), so the rest of the run is the same after both times, up to a
translation (`rel_conf`).  Between the two times the robots were once not gathered; this recurs for
ever, and so does the gathered configuration, so the robots never come to rest.

**Differences from the source.**
* The source counts colour compositions, assumes w.l.o.g. that the same robots have the same colours,
  and changes the schedule after the second time.  Here the colours of each robot and the turn are
  counted, so the schedule stays round robin.
* The source gives Theorem 1 "even if robots have rigid movements and share a global coordinate
  system".  Here every robot reaches its destination in each move, but the frames are centred at the
  robots and are not global.  Only `n = 2` is treated.  So this file does not state Theorem 1.
* The generated row is refuted because the survey's bound is missing from it.  This says nothing
  against Theorem 2 (p. 16), whose class bounds the length (`DancingSequentialModel.Theorem2`).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| the negation of the row `obligation_Feletti2026Dancing_dancing_sequential_0` | `row_false` | PROVED |
| argument of Theorem 1, pp. 8-9, for `n = 2` and frames centred at the robots: every program fails on a choreography that depends only on its number of colours | `not_solves_dance` | PROVED |
| Theorem 1, p. 8, as printed (every `n`, global coordinate system) | none | NOT STATED |
| the round robin run with centred frames is admitted | `cenRun_admitted` | PROVED |
| such a run is the same after two configurations that differ by a translation | `rel_conf` | PROVED |
-/

namespace MobilityMatters.Survey.PatternSequences.Dancing.RowFalse

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Plane MobilityMatters.Specs
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.PatternSequences.DancingSequentialModel

noncomputable section

/-! ## The run: round robin, frames centred at the robots, full moves -/

/-- The global axes and unit, with the origin at `p`. -/
def cenFrame (p : P) : Frame := { compassFrame with origin := p }

/-- Local coordinates in the frame centred at `p`. -/
theorem cenFrame_toLocal (p x : P) : (cenFrame p).toLocal x = x - p := by
  simp [Frame.toLocal, cenFrame, compassFrame]

/-- Global coordinates from the frame centred at `p`. -/
theorem cenFrame_toGlobal (p x : P) : (cenFrame p).toGlobal x = p + x := by
  simp [Frame.toGlobal, cenFrame, compassFrame]

section run

variable {n : ℕ}

/-- The configurations of a program run by `n` robots. -/
abbrev Conf (alg : PlaneAlgo axes n) :=
  Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)

/-- The position of a robot. -/
def pos {alg : PlaneAlgo axes n} (c : Conf alg) (i : Fin n) : P := (c i).1.1

/-- The colour of a robot. -/
def col {alg : PlaneAlgo axes n} (c : Conf alg) (i : Fin n) : Fin alg.c := (c i).1.2

/-- The adversary's choice: every robot is the origin of its own frame, and moves are full. -/
def cenAdv {alg : PlaneAlgo axes n} (c : Conf alg) : PlaneAdv n :=
  ⟨fun i => cenFrame (pos c i), fun _ => 1⟩

/-- One round with centred frames. -/
def cenStep {alg : PlaneAlgo axes n} (A : Set (Fin n)) (c : Conf alg) : Conf alg :=
  step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) A (cenAdv c) c

/-- The configurations of the round robin run with centred frames. -/
def cenConf (hn : 0 < n) {alg : PlaneAlgo axes n} (c₀ : Conf alg) : ℕ → Conf alg
  | 0 => c₀
  | t + 1 => cenStep {⟨t % n, Nat.mod_lt _ hn⟩} (cenConf hn c₀ t)

/-- The round robin run with centred frames and full moves. -/
def cenRun (hn : 0 < n) (alg : PlaneAlgo axes n) (c₀ : Conf alg) : PlaneRun axes alg where
  conf := cenConf hn c₀
  sched t := {⟨t % n, Nat.mod_lt _ hn⟩}
  adv t := cenAdv (cenConf hn c₀ t)

/-- `c'` is `c` moved by the vector `v`, with the same colours. -/
def Rel {alg : PlaneAlgo axes n} (v : P) (c c' : Conf alg) : Prop :=
  ∀ j, pos c' j = pos c j + v ∧ col c' j = col c j

/-- With unlimited visibility the robots seen do not depend on the positions. -/
theorem visible_eq (a b : Config n) (i : Fin n) :
    visibleRobots .unlimited a i = visibleRobots .unlimited b i := by
  ext j
  simp [visibleRobots, Visibility.Sees, SeesUnlimited]

/-- What robot `i` sees in its centred frame. -/
def cenView {alg : PlaneAlgo axes n} (c : Conf alg) (i : Fin n) :
    LightView .strong (Fin alg.c) n where
  own := (cenFrame (pos c i)).toLocal (pos c i)
  seen := Multiplicity.observe .strong
    (visiblePositions .unlimited (cenFrame (pos c i)) (pos c) i)
  ownLight := some (col c i)
  othersLights := Multiplicity.observe .strong
    (((cenFrame (pos c i)).toLocal (pos c i), col c i) ::ₘ
      visibleColoredRobots .unlimited (cenFrame (pos c i)) (pos c) (col c) i)

/-- With centred frames a translation of the swarm does not change any view. -/
theorem view_eq {alg : PlaneAlgo axes n} {v : P} {c c' : Conf alg} (h : Rel v c c') (i : Fin n) :
    cenView c' i = cenView c i := by
  have hl : ∀ j, (cenFrame (pos c' i)).toLocal (pos c' j)
      = (cenFrame (pos c i)).toLocal (pos c j) := by
    intro j
    rw [cenFrame_toLocal, cenFrame_toLocal, (h i).1, (h j).1, add_sub_add_right_eq_sub]
  have hcol : col c' = col c := funext fun j => (h j).2
  have hs : visiblePositions .unlimited (cenFrame (pos c' i)) (pos c') i =
      visiblePositions .unlimited (cenFrame (pos c i)) (pos c) i := by
    unfold visiblePositions
    rw [visible_eq (pos c') (pos c) i]
    simp only [hl]
  have hc : visibleColoredRobots .unlimited (cenFrame (pos c' i)) (pos c') (col c') i =
      visibleColoredRobots .unlimited (cenFrame (pos c i)) (pos c) (col c) i := by
    unfold visibleColoredRobots
    rw [visible_eq (pos c') (pos c) i, hcol]
    simp only [hl]
  unfold cenView
  rw [hs, hc, hl i, hcol]

/-- An active robot moves by the computed vector. -/
theorem pos_active {alg : PlaneAlgo axes n} (c : Conf alg) {A : Set (Fin n)} {i : Fin n}
    (hi : i ∈ A) : pos (cenStep A c) i = pos c i + (alg.compute (cenView c i)).2.2 := by
  have h : pos (cenStep A c) i =
      stopPoint (pos c i) ((cenFrame (pos c i)).toGlobal (alg.compute (cenView c i)).2.2) 1 1 :=
    step_active_position (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) A
      (cenAdv c) c hi
  rw [h, cenFrame_toGlobal]
  simp [stopPoint]

/-- An active robot takes the computed colour. -/
theorem col_active {alg : PlaneAlgo axes n} (c : Conf alg) {A : Set (Fin n)} {i : Fin n}
    (hi : i ∈ A) : col (cenStep A c) i = (alg.compute (cenView c i)).2.1 :=
  step_active_light (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) A (cenAdv c) c hi

/-- A robot that is not active keeps its position and its colour. -/
theorem step_idle {alg : PlaneAlgo axes n} (c : Conf alg) {A : Set (Fin n)} {i : Fin n}
    (hi : i ∉ A) : cenStep A c i = c i :=
  step_inactive (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) A (cenAdv c) c hi

/-- A round commutes with translations. -/
theorem rel_step {alg : PlaneAlgo axes n} {v : P} {c c' : Conf alg} (h : Rel v c c')
    (A : Set (Fin n)) : Rel v (cenStep A c) (cenStep A c') := by
  intro i
  by_cases hi : i ∈ A
  · rw [pos_active c hi, pos_active c' hi, col_active c hi, col_active c' hi, view_eq h i,
      (h i).1]
    exact ⟨add_right_comm _ _ _, rfl⟩
  · have h1 : pos (cenStep A c) i = pos c i := congrArg (fun x => x.1.1) (step_idle c hi)
    have h2 : pos (cenStep A c') i = pos c' i := congrArg (fun x => x.1.1) (step_idle c' hi)
    have h3 : col (cenStep A c) i = col c i := congrArg (fun x => x.1.2) (step_idle c hi)
    have h4 : col (cenStep A c') i = col c' i := congrArg (fun x => x.1.2) (step_idle c' hi)
    rw [h1, h2, h3, h4]
    exact h i

/-- **The run repeats up to a translation**: if the configurations at `s` and `t` differ by a
translation and the same robot is next, the same holds `k` rounds later. -/
theorem rel_conf (hn : 0 < n) {alg : PlaneAlgo axes n} (c₀ : Conf alg) {v : P} {s t : ℕ}
    (hm : s % n = t % n) (h : Rel v (cenConf hn c₀ s) (cenConf hn c₀ t)) (k : ℕ) :
    Rel v (cenConf hn c₀ (s + k)) (cenConf hn c₀ (t + k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      have hk : (⟨(s + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨(t + k) % n, Nat.mod_lt _ hn⟩ :=
        Fin.ext (Nat.ModEq.add_right k hm)
      show Rel v (cenStep {⟨(s + k) % n, _⟩} _) (cenStep {⟨(t + k) % n, _⟩} _)
      rw [hk]
      exact rel_step ih _

/-- The run is admitted, for every program and every instance. -/
theorem cenRun_admitted (u : DanceProgram) (w : DanceWorld) :
    Adm u w (cenRun w.2.2.robots (u.at (data w) w.1)
      (PlaneInstance.initialConf axes (u.at (data w) w.1) rfl (planeInst w))) := by
  have hn := w.2.2.robots
  refine ⟨rfl, ⟨fun t => ⟨_, rfl⟩, fun a t => ⟨w.1 * t + a.1, ?_, ?_⟩⟩, ?_, fun _ _ => rfl⟩
  · nlinarith
  · show a ∈ ({⟨(w.1 * t + a.1) % w.1, _⟩} : Set (Fin w.1))
    rw [Set.mem_singleton_iff]
    ext
    simp [Nat.mod_eq_of_lt a.2]
  · refine Parts.frames_of_one parts ?_ (fun _ _ => rfl)
    intro t i
    exact Subgroup.mem_top _

/-- All robots are on one point. -/
def Gathered (c : Config n) : Prop := ∀ i j, c i = c j

/-- A translation keeps the swarm gathered, or not gathered. -/
theorem gathered_rel {alg : PlaneAlgo axes n} {v : P} {c c' : Conf alg} (h : Rel v c c') :
    Gathered (pos c') ↔ Gathered (pos c) := by
  simp only [Gathered, (h _).1, add_left_inj]

end run

/-! ## The choreography point, pair, point, pair, ..., point -/

/-- A point different from the origin. -/
def e₁ : P := EuclideanSpace.single 0 1

/-- `e₁` is not the origin. -/
theorem e₁_ne : e₁ ≠ 0 := by simp [e₁]

/-- A similarity maps different points to different points. -/
theorem similarity_ne {σ : P → P} (h : IsSimilarity σ) : σ 0 ≠ σ e₁ := by
  obtain ⟨r, hr, hσ⟩ := h
  intro he
  have h2 := hσ 0 e₁
  rw [he, dist_self] at h2
  exact e₁_ne (dist_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hr.ne')).symm

/-- The patterns: a point of multiplicity two at the even places, two points at the odd places. -/
def pat (i : ℕ) : Multiset P := if i % 2 = 0 then {0, 0} else {0, e₁}

/-- Consecutive patterns are not similar. -/
theorem pat_consecutive (i : ℕ) : ¬ SamePattern (pat i) (pat (i + 1)) := by
  rintro ⟨σ, hσ, h⟩
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have hi' : (i + 1) % 2 ≠ 0 := by omega
    rw [pat, pat, ite_eq_left hi, ite_eq_right hi'] at h
    have h0 : (0 : P) ∈ ({0, 0} : Multiset P).map σ := h ▸ by simp
    have h1 : e₁ ∈ ({0, 0} : Multiset P).map σ := h ▸ by simp
    simp at h0 h1
    exact e₁_ne (h1.trans h0.symm)
  · have hi' : (i + 1) % 2 = 0 := by omega
    have hi0 : i % 2 ≠ 0 := by omega
    rw [pat, pat, ite_eq_left hi', ite_eq_right hi0] at h
    have h0 : σ 0 ∈ ({0, 0} : Multiset P) := h ▸ Multiset.mem_map_of_mem _ (by simp)
    have h1 : σ e₁ ∈ ({0, 0} : Multiset P) := h ▸ Multiset.mem_map_of_mem _ (by simp)
    simp at h0 h1
    exact similarity_ne hσ (h0.trans h1.symm)

/-- The finite choreography with `N + 1` points and a pair between any two of them. -/
def dance (N : ℕ) : Choreography 2 (2 * N + 1) where
  pattern i := pat i.1
  periodic := false
  length := Nat.succ_pos _
  card i := by unfold pat; split <;> rfl
  consecutive i j h := by rw [h]; exact pat_consecutive i.1
  wrap h := by simp at h
  primitive h := by simp at h

/-- The instance: two robots, both at the origin, with the choreography `dance N`. -/
def danceWorld (N : ℕ) : DanceWorld := ⟨2, 2 * N + 1, Nat.two_pos, fun _ => 0, dance N⟩

/-- At an even place the robots are gathered. -/
theorem gathered_even {c : Config 2} {i : ℕ} (hi : i % 2 = 0) (h : SimilarTo c (pat i)) :
    Gathered c := by
  obtain ⟨σ, -, h⟩ := h
  rw [pat, ite_eq_left hi] at h
  have hz : ∀ j, c j = σ 0 := fun j => by
    have : c j ∈ ({0, 0} : Multiset P).map σ :=
      h ▸ Multiset.mem_map_of_mem c (Finset.mem_univ_val j)
    simpa using this
  exact fun a b => (hz a).trans (hz b).symm

/-- At an odd place they are not. -/
theorem not_gathered_odd {c : Config 2} {i : ℕ} (hi : i % 2 = 1) (h : SimilarTo c (pat i)) :
    ¬ Gathered c := by
  obtain ⟨σ, hσ, h⟩ := h
  have hi0 : i % 2 ≠ 0 := by omega
  rw [pat, ite_eq_right hi0] at h
  intro hg
  have hz : ∀ x ∈ ({0, e₁} : Multiset P), σ x = c 0 := fun x hx => by
    have : σ x ∈ strongSnapshot c := h ▸ Multiset.mem_map_of_mem σ hx
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact hj.symm.trans (hg j 0)
  exact similarity_ne hσ ((hz 0 (by simp)).trans (hz e₁ (by simp)).symm)

/-! ## The refutation -/

/-- **Every program fails**: with `c` colours, on the choreography with `2c² + 1` points.  This is
the argument of [Feletti2026Dancing] Theorem 1 (pp. 8-9) for two robots. -/
theorem not_solves_dance (u : DanceProgram) : ¬ Solves u (danceWorld (2 * u.c ^ 2)) := by
  intro hsol
  obtain ⟨τ, hτ, hform, hrest⟩ := hsol _ (cenRun_admitted u (danceWorld (2 * u.c ^ 2)))
  generalize PlaneInstance.initialConf axes (u.at (data (danceWorld (2 * u.c ^ 2))) _) rfl
    (planeInst (danceWorld (2 * u.c ^ 2))) = c₀ at hform hrest
  let C : ℕ → Conf (u.at (data (danceWorld (2 * u.c ^ 2))) 2) := cenConf Nat.two_pos c₀
  let G : ℕ → Prop := fun t => Gathered (pos (C t))
  let N := 2 * u.c ^ 2
  let ev : Fin (N + 1) → Fin (2 * N + 1) := fun j => ⟨2 * j.1, by omega⟩
  have hGe : ∀ j, G (τ (ev j)) := fun j =>
    gathered_even (i := 2 * j.1) (by omega) (hform (ev j))
  -- two gathered times with the same colours and the same turn
  let f : Fin (N + 1) → Fin 2 × (Fin 2 → Fin u.c) := fun j =>
    (⟨τ (ev j) % 2, Nat.mod_lt _ Nat.two_pos⟩, fun i => col (C (τ (ev j))) i)
  have hcard : Fintype.card (Fin 2 × (Fin 2 → Fin u.c)) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have hlt' : a.1 < b.1 := hlt
  have hmod : τ (ev a) % 2 = τ (ev b) % 2 := congrArg (fun x => x.1.1) hf
  have hrel : Rel (pos (C (τ (ev b))) 0 - pos (C (τ (ev a))) 0) (C (τ (ev a))) (C (τ (ev b))) := by
    intro j
    refine ⟨?_, (congrFun (congrArg Prod.snd hf) j).symm⟩
    have h1 : pos (C (τ (ev b))) j = pos (C (τ (ev b))) 0 := hGe b j 0
    have h2 : pos (C (τ (ev a))) j = pos (C (τ (ev a))) 0 := hGe a j 0
    rw [h1, h2]
    exact (add_sub_cancel _ _).symm
  -- the pair formed between them
  let o : Fin (2 * N + 1) := ⟨2 * a.1 + 1, by omega⟩
  have hao : τ (ev a) < τ o := hτ (show 2 * a.1 < 2 * a.1 + 1 by omega)
  have hob : τ o < τ (ev b) := hτ (show 2 * a.1 + 1 < 2 * b.1 by omega)
  have hGo : ¬ G (τ o) := not_gathered_odd (i := 2 * a.1 + 1) (by omega) (hform o)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hao.trans hob)
  have hper : ∀ k, G (τ (ev a) + k + (d + 1)) ↔ G (τ (ev a) + k) := fun k => by
    have := gathered_rel (rel_conf Nat.two_pos c₀ hmod hrel k)
    rwa [show τ (ev b) + k = τ (ev a) + k + (d + 1) by omega] at this
  have hrep : ∀ m k, G (τ (ev a) + k + m * (d + 1)) ↔ G (τ (ev a) + k) := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
        intro k
        have h1 := hper (k + m * (d + 1))
        rw [show τ (ev a) + (k + m * (d + 1)) + (d + 1) = τ (ev a) + k + (m + 1) * (d + 1) by ring,
          show τ (ev a) + (k + m * (d + 1)) = τ (ev a) + k + m * (d + 1) by ring] at h1
        exact h1.trans (ih k)
  -- after the last pattern the robots stay still, but both kinds of configuration recur
  let l : Fin (2 * N + 1) := ⟨2 * N, Nat.lt_succ_self _⟩
  let T := τ l
  have hstill : ∀ t, T ≤ t → (G t ↔ G T) := fun t ht => by
    have := hrest t ht
    exact iff_of_eq (congrArg Gathered this)
  have hbig : ∀ x, T ≤ x + T * (d + 1) := fun x => by nlinarith [Nat.zero_le (T * d)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hao
  have h1 := (hstill _ (hbig _)).1 ((hrep T 0).2 (hGe a))
  have h2 := (hrep T (k + 1)).1 ((hstill _ (hbig _)).2 h1)
  exact hGo (by rw [hk]; exact h2)

/-- **The generated row is false** at `model_dancing_sequential`: no program performs the
choreographies of every length with one palette. -/
theorem row_false :
    ¬ Claims.pattern_sequences.obligation_Feletti2026Dancing_dancing_sequential_0
      model_dancing_sequential model_dancing_sequential_assumptions := by
  rw [row_iff]
  rintro ⟨u, h⟩
  exact not_solves_dance u.1 (h _)

end

end MobilityMatters.Survey.PatternSequences.Dancing.RowFalse
