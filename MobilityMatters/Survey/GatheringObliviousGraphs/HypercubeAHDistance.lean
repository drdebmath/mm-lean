module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDests
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Sched2Ok

@[expose] public section

/-!
# Gathering on hypercubes under round robin: the distance lower bound (13 Nov 2026)

Row 21 of `gathering-oblivious-graphs` (`obligation_lb_Cicerone2025Gathering_hypercube_rr_1`,
`NeedsOmegaTimeT … (log₂ n) solvableStart_hypercube_rr`), after [Cicerone2025Gathering] Lemma 1:
two robots on antipodal nodes of `Q_d` are at distance `d = log₂ n`; one robot moves per round,
by at most one edge, so they meet no earlier than round `d`; with two robots in round robin an
epoch is two rounds, so the time is at least `⌊d/2⌋` epochs, `d ≤ 2 · time + 2`.

The argument holds for **every** rule, so the generated statement is proved as it stands, with
the instances of the class `solvableStart_hypercube_rr` (`d ≥ 3`, two robots, not in `U_H`).
Under the coordinator's rule the row counts as non-vacuous only once some rule solves the class
(row 19, algorithm `A_H`): this file does not supply that witness.

Imports: the variant's model and claims (through `Models/Assumptions/HypercubeRr.lean`) and the
lemma file `HypercubeAHDests.lean` (for `flip` and the frames); no other row's proof file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

variable {d : ℕ}

/-! ## One move changes the distance by at most one -/

/-- The Hamming distance of two words. -/
def hdist (x y : W d) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

/-- The Hamming distance `hdist` is symmetric: the coordinates on which `x` and `y` differ are the same coordinates on which `y` and `x` differ, so `hdist x y = hdist y x`. -/
theorem hdist_comm (x y : W d) : hdist x y = hdist y x := by
  unfold hdist; congr 1; ext i; simp [ne_comm]

/-- A word is at distance `0` from itself: no coordinate of `x` differs from the corresponding coordinate of `x`. -/
theorem hdist_self (x : W d) : hdist x x = 0 := by simp [hdist]

/-- If `hdist x y = 0`, then `x` and `y` agree on every coordinate, hence `x = y`. -/
theorem hdist_eq_zero {x y : W d} (h : hdist x y = 0) : x = y := by
  funext i
  by_contra hi
  have : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hi]
  rw [hdist, Finset.card_eq_zero] at h
  rw [h] at this; simp at this

/-- A flip changes the distance by at most one. -/
theorem hdist_flip_le (x y : W d) (j : Fin d) : hdist x y ≤ hdist (flip x j) y + 1 := by
  unfold hdist
  calc (Finset.univ.filter (fun i => x i ≠ y i)).card
      ≤ (insert j (Finset.univ.filter (fun i => flip x j i ≠ y i))).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_insert]
        by_cases hij : i = j
        · exact Or.inl hij
        · right
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rwa [flip_apply_ne x hij]
    _ ≤ _ := Finset.card_insert_le _ _

/-- Where a robot goes: it stays, or it crosses one coordinate. -/
theorem hdest_cases (p : W d) (π : Equiv.Perm (Fin d)) (a : Option (Fin d)) :
    hdest p π a = p ∨ ∃ j, hdest p π a = flip p j := by
  cases a with
  | none => exact Or.inl rfl
  | some j =>
    right
    refine ⟨π j, ?_⟩
    show hframe p π (unitW j) = _
    have hz : act (⟨π, p⟩ : Auto d) zeroW = p := act_frame_zero p π
    rw [hframe_eq_act, unitW_eq_flip, act_flip, hz]

/-- One move changes the distance to `y` by at most one: from position `p`, under frame permutation `π`, the destination `hdest p π a` is either `p` itself (when `a` is `none`) or `p` flipped in one coordinate, so `hdist p y ≤ hdist (hdest p π a) y + 1`. -/
theorem hdist_hdest_le (p y : W d) (π : Equiv.Perm (Fin d)) (a : Option (Fin d)) :
    hdist p y ≤ hdist (hdest p π a) y + 1 := by
  rcases hdest_cases p π a with h | ⟨j, h⟩
  · rw [h]; omega
  · rw [h]; exact hdist_flip_le p y j

/-! ## The instance: two robots on antipodal nodes -/

/-- The antipodal pair on `Q_d`, `d ≥ 3`. -/
def antipodal (d : ℕ) (hd : 3 ≤ d) : HInstance where
  d := d
  one_le_d := by omega
  k := 2
  one_le := by norm_num
  start := ![fun _ => false, fun _ => true]

/-- The constant `false` word and the constant `true` word differ in every one of the `d` coordinates, so their Hamming distance is `d`. -/
theorem hdist_antipodal (d : ℕ) :
    hdist (fun _ => false : W d) (fun _ => true) = d := by
  simp [hdist]

/-- If `x` and `y` differ in at least two coordinates (`2 ≤ hdist x y`), they are not adjacent in the cube: `Models.cubeAdj x y` would require exactly one differing coordinate. -/
theorem not_cubeAdj_of_hdist {x y : W d} (h : 2 ≤ hdist x y) : ¬ Models.cubeAdj x y := by
  unfold Models.cubeAdj; unfold hdist at h; omega

/-- For `d ≥ 3`, the antipodal instance `antipodal d hd`, with two robots on the constant `false` and constant `true` words, lies in `Models.solvableStart_hypercube_rr`: its dimension is `d ≥ 3` and its start is not unsolvable, since the two occupied words are at distance `d ≥ 3` (not adjacent, so neither a `P₂` nor a `P₃`) and not every node is occupied. -/
theorem antipodal_solvable (d : ℕ) (hd : 3 ≤ d) :
    Models.solvableStart_hypercube_rr (antipodal d hd) := by
  refine ⟨hd, ?_⟩
  set a : W d := fun _ => false
  set b : W d := fun _ => true
  have hab : hdist a b = d := hdist_antipodal d
  have hst : ∀ j : Fin 2, (antipodal d hd).start j = a ∨ (antipodal d hd).start j = b := by
    intro j; fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfar : ∀ x y : W d, (x = a ∨ x = b) → (y = a ∨ y = b) → x ≠ y → ¬ Models.cubeAdj x y := by
    intro x y hx hy hxy
    apply not_cubeAdj_of_hdist
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [hab]; omega
    · rw [hdist_comm, hab]; omega
    · exact absurd rfl hxy
  rintro (⟨x, y, hxy, -, ⟨j, hj⟩, ⟨j', hj'⟩⟩ | ⟨x, y, z, hxy, -, hxz, -, ⟨j, hj⟩, ⟨j', hj'⟩, -⟩ |
    hall)
  · -- `P₂`: the two occupied nodes are not adjacent
    have hne : x ≠ y := by
      rintro rfl; unfold Models.cubeAdj at hxy; simp at hxy
    exact hfar x y (hj ▸ hst j) (hj' ▸ hst j') hne hxy
  · -- `P₃`: needs an adjacent occupied pair
    have hne : x ≠ y := by
      rintro rfl; unfold Models.cubeAdj at hxy; simp at hxy
    exact hfar x y (hj ▸ hst j) (hj' ▸ hst j') hne hxy
  · -- not every node: the word `1 0 0 …` is not occupied
    obtain ⟨j, hj⟩ := hall (fun i => decide (i.val = 0))
    rcases hst j with h | h <;> rw [h] at hj
    · have := congrFun hj ⟨0, by omega⟩; simp [a] at this
    · have := congrFun hj ⟨1, by omega⟩; simp [b] at this

/-! ## An execution of any rule on the antipodal pair -/

/-- The robot active in round `t`. -/
def act2 (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The round-robin schedule `0, 1`. -/
def sched2 : RoundSchedule (Fin 2) := fun t => {act2 t}

/-- The two-robot round-robin schedule `sched2` (activating `act2 t` in round `t`) is allowed by the scheduler axis of `Models.axes_hypercube_rr` for that model’s round-robin order. -/
theorem sched2_ok : Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
    sched2 := by
  exact Shared.sched2_allowed act2 (fun _ => rfl)

/-- The positions of the run of `u` on the antipodal pair (frames: the identity). -/
def posA (u : HRule) (d : ℕ) (hd : 3 ≤ d) : ℕ → Fin 2 → W d
  | 0 => (antipodal d hd).start
  | t + 1 => Function.update (posA u d hd t) (act2 t)
      (hdest (posA u d hd t (act2 t)) 1
        (u.move d (hview .none (posA u d hd t) (posA u d hd t (act2 t)) 1)))

/-- **The execution of any rule** on the antipodal pair. -/
def execA (u : HRule) (d : ℕ) (hd : 3 ≤ d) :
    HExecution Models.axes_hypercube_rr (antipodal d hd) u where
  pos := posA u d hd
  active := sched2
  frame _ _ := 1
  start := rfl
  step_active t j hj := by
    have hj' : j = act2 t := hj
    subst hj'
    show Function.update _ _ _ (act2 t) = _
    rw [Function.update_self]; rfl
  step_idle t j hj := by
    have hj' : j ≠ act2 t := hj
    exact Function.update_of_ne hj' _ _
  sched := sched2_ok

/-- **The robots are at distance at least `d − t` after `t` rounds.** -/
theorem posA_dist (u : HRule) (d : ℕ) (hd : 3 ≤ d) (t : ℕ) :
    d ≤ hdist (posA u d hd t 0) (posA u d hd t 1) + t := by
  induction t with
  | zero =>
    show d ≤ hdist (fun _ => false : W d) (fun _ => true) + 0
    rw [hdist_antipodal]; omega
  | succ t ih =>
    have hstep : posA u d hd (t + 1) = Function.update (posA u d hd t) (act2 t)
      (hdest (posA u d hd t (act2 t)) 1
        (u.move d (hview .none (posA u d hd t) (posA u d hd t (act2 t)) 1))) := rfl
    rw [hstep]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have ha : act2 t = 0 := Fin.ext h
      rw [ha, Function.update_self, Function.update_of_ne (by decide)]
      have := hdist_hdest_le (posA u d hd t 0) (posA u d hd t 1) 1
        (u.move d (hview .none (posA u d hd t) (posA u d hd t 0) 1))
      omega
    · have ha : act2 t = 1 := Fin.ext h
      rw [ha, Function.update_self, Function.update_of_ne (by decide)]
      have := hdist_hdest_le (posA u d hd t 1) (posA u d hd t 0) 1
        (u.move d (hview .none (posA u d hd t) (posA u d hd t 1) 1))
      rw [hdist_comm (posA u d hd t 1), hdist_comm (hdest _ _ _)] at this
      omega

/-! ## Epochs of the two-robot round robin -/

/-- If `m` consecutive epochs of the schedule `σ` fit in the rounds `[0, T)` (`h : EpochsFit σ m T`), then `m ≤ T`: each epoch occupies at least one round, and the end of the `m`-th epoch is at most `T`. -/
theorem epochsFit_le {k : ℕ} {σ : RoundSchedule (Fin k)} {m T : ℕ} (h : EpochsFit σ m T) :
    m ≤ T := by
  obtain ⟨b, hb0, hb, hbm⟩ := h
  have : ∀ i ≤ m, i ≤ b i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := (hb i (by omega)).1
      have := ih (by omega)
      omega
  exact (this m le_rfl).trans hbm

/-- Under `sched2`, `T / 2` consecutive epochs fit in the rounds `[0, T)`: the `i`-th epoch starts at round `2 * i` and covers both robots `0` and `1`, one in each of its two rounds. -/
theorem sched2_epochsFit (T : ℕ) : EpochsFit sched2 (T / 2) T := by
  refine ⟨fun i => 2 * i, by simp, fun i _ => ⟨by simp only []; omega, fun a => ?_⟩,
    by simp only []; omega⟩
  refine ⟨2 * i + a.val, by simp only []; omega, by simp only []; have := a.isLt; omega, ?_⟩
  show a ∈ ({act2 (2 * i + a.val)} : Set (Fin 2))
  rw [Set.mem_singleton_iff]
  unfold act2; ext; simp; omega

/-- In the first `T` rounds of `sched2` there are at least `T / 2` complete epochs: `epochsWithin sched2 T`, the supremum of the numbers `m` with `EpochsFit sched2 m T`, is at least `T / 2` by `sched2_epochsFit`. -/
theorem sched2_epochsWithin (T : ℕ) : T / 2 ≤ epochsWithin sched2 T :=
  le_csSup ⟨T, fun _ hm => epochsFit_le hm⟩ (sched2_epochsFit T)

/-! ## The bound -/

/-- **Lemma 1 on the antipodal pair**: if every execution of `u` gathers within `time` epochs,
then `d ≤ 2 · time + 2`. -/
theorem antipodal_time (u : HRule) (d : ℕ) (hd : 3 ≤ d)
    (hb : hTimeBounded Models.axes_hypercube_rr u (antipodal d hd)) :
    d ≤ 2 * hTime Models.axes_hypercube_rr u (antipodal d hd) + 2 := by
  set e := execA u d hd
  have hmem : hTime Models.axes_hypercube_rr u (antipodal d hd) ∈
      {B | ∀ e : HExecution Models.axes_hypercube_rr (antipodal d hd) u,
        Gathers e.pos ∧ hEpochTime e ≤ B} := Nat.sInf_mem hb
  obtain ⟨hg, hle⟩ := hmem e
  -- the gathering round
  have hTm : hGatherRound e.pos ∈ {T | ∃ x, ∀ t, T ≤ t → ∀ j, e.pos t j = x} := by
    obtain ⟨T, x, hx⟩ := hg
    exact Nat.sInf_mem ⟨T, x, hx⟩
  obtain ⟨x, hx⟩ := hTm
  set T := hGatherRound e.pos
  have h0 := hx T le_rfl (0 : Fin 2)
  have h1 := hx T le_rfl (1 : Fin 2)
  have hdT := posA_dist u d hd T
  have heq : posA u d hd T 0 = posA u d hd T 1 := by
    show e.pos T (0 : Fin 2) = e.pos T (1 : Fin 2)
    rw [h0, h1]
  rw [heq, hdist_self] at hdT
  have hep : T / 2 ≤ hEpochTime e := sched2_epochsWithin T
  omega

/-- **Row 21, exactly as generated**: the time of every rule that solves the class is
`Ω(log n)` epochs on the class (two robots at antipodal nodes, `d = N + 3`). -/
theorem obligation_lb_Cicerone2025Gathering_hypercube_rr_1 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_1
      Models.model_hypercube_rr Models.model_hypercube_rr_assumptions
      Models.solvableStart_hypercube_rr := by
  intro u _
  refine ⟨2, by norm_num, fun N => ⟨antipodal (N + 3) (by omega), trivial,
    antipodal_solvable _ _, ?_, ?_⟩⟩
  · show N ≤ Nat.log2 (2 ^ (N + 3))
    rw [Nat.log2_two_pow]; omega
  · by_cases hb : hTimeBounded Models.axes_hypercube_rr u (antipodal (N + 3) (by omega))
    · right
      show Nat.log2 (2 ^ (N + 3)) ≤ 2 * hTime Models.axes_hypercube_rr u _ + 2
      rw [Nat.log2_two_pow]
      exact antipodal_time u (N + 3) (by omega) hb
    · exact Or.inl hb

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
