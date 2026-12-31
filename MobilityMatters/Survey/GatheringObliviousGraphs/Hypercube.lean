module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Complete
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Sched2Ok

@[expose] public section

/-!
# Gathering on hypercubes under round robin: the unsolvable starts (12 Nov 2026)

`obligation_lb_Cicerone2025Gathering_hypercube_rr_0` (`QuestionT`: no rule gathers every
admitted start on hypercubes under round robin, the robots not seeing multiplicities), after
[Cicerone2025Gathering] Lemma 2 and Theorem 1 (two adjacent occupied nodes), on `Q₃`.

The adversary's frames are **canonical**: a robot whose only other occupied node is adjacent,
across the coordinate `i`, sees the cube through `z ↦ p ⊕ π z` with `π = swap 0 i`, so the
other occupied node is the unit word `e₀` of its frame and its view is always the same,
`V₀ = [0 ↦ 1, e₀ ↦ 1, else 0]`.  So the rule's answer `a₀` there decides:

* `a₀ ≠ flip 0` (stay, or step to an empty neighbour): two single robots on adjacent nodes never
  meet — two robots on distinct nodes meet only when one steps onto the other, which needs them
  adjacent, and then the active robot does not step onto the other node (Lemma 2);
* `a₀ = flip 0` (step onto the other occupied node): robots `a, b` on `000`, `c` on `100`
  (a hidden tower), the round-robin order `a, c, b`: the run is periodic with period `6` and
  never gathered (Theorem 1).

The source states Lemma 2 for distance-reducing moves in general; only the adjacent case is
needed here, and no isomorphism argument is: the two cases are local and checked by `decide`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Hypercube

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The words of `Q₃`. -/
abbrev W := Fin 3 → Bool

/-- Adjacent words: they differ in exactly one coordinate. -/
def adj (p q : W) : Prop := (Finset.univ.filter (fun i => p i ≠ q i)).card = 1

instance (p q : W) : Decidable (adj p q) := by unfold adj; infer_instance

/-- The first coordinate where two words differ (`0` if none). -/
def diffIdx (p q : W) : Fin 3 := if p 0 ≠ q 0 then 0 else if p 1 ≠ q 1 then 1 else 2

/-- The canonical frame of a robot at `p` looking at `q`: `q` is `e₀` of the frame. -/
def canon (p q : W) : Equiv.Perm (Fin 3) := Equiv.swap 0 (diffIdx p q)

/-- The canonical view of two adjacent occupied nodes. -/
def V0 : W → ℕ := fun z => if z = (fun _ => false) ∨ z = unitW 0 then 1 else 0

/-- The frame of a robot at `p` whose other occupied node is `q`. -/
def frameOf (p q : W) : Equiv.Perm (Fin 3) := if adj p q then canon p q else 1

/-! ## 1. Two single robots, when the rule does not step onto the other node -/

/-- **Lemma 2, adjacent case**: in the canonical frame, an answer other than `flip 0` does not
land on the other node. -/
theorem dest_ne_adj : ∀ (p q : W) (a : Option (Fin 3)), adj p q → a ≠ some 0 →
    hdest p (canon p q) a ≠ q := by decide

/-- **One move does not land on a node that is not adjacent** (or is the robot's own). -/
theorem dest_ne_far : ∀ (p q : W) (π : Equiv.Perm (Fin 3)) (a : Option (Fin 3)), p ≠ q →
    ¬ adj p q → hdest p π a ≠ q := by decide

/-- **The canonical view**: with two robots on adjacent nodes, each sees `V₀`. -/
theorem view_two : ∀ p q : W, adj p q →
    hview .none ![p, q] p (canon p q) = V0 ∧ hview .none ![q, p] p (canon p q) = V0 := by
  decide

/-- The robot activated in round `t`, order `0, 1`. -/
def act2 (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The positions of the run of the rule `u` from `000, 100`. -/
def pos2 (u : HRule) : ℕ → Fin 2 → W
  | 0 => ![fun _ => false, unitW 0]
  | t + 1 => Function.update (pos2 u t) (act2 t)
      (hdest (pos2 u t (act2 t)) (frameOf (pos2 u t (act2 t)) (pos2 u t (1 - act2 t)))
        (u.move 3 (hview .none (pos2 u t) (pos2 u t (act2 t))
          (frameOf (pos2 u t (act2 t)) (pos2 u t (1 - act2 t))))))

/-- **The active robot does not land on the other one** (robot `0` active). -/
theorem key0 (u : HRule) (hu : u.move 3 V0 ≠ some 0) (p q : W) (hne : p ≠ q) :
    hdest p (frameOf p q) (u.move 3 (hview .none ![p, q] p (frameOf p q))) ≠ q := by
  by_cases ha : adj p q
  · have hf : frameOf p q = canon p q := by unfold frameOf; rw [ite_eq_left ha]
    rw [hf, (view_two _ _ ha).1]
    exact dest_ne_adj _ _ _ ha hu
  · exact dest_ne_far _ _ _ _ hne ha

/-- The same, robot `1` active. -/
theorem key1 (u : HRule) (hu : u.move 3 V0 ≠ some 0) (p q : W) (hne : p ≠ q) :
    hdest p (frameOf p q) (u.move 3 (hview .none ![q, p] p (frameOf p q))) ≠ q := by
  by_cases ha : adj p q
  · have hf : frameOf p q = canon p q := by unfold frameOf; rw [ite_eq_left ha]
    rw [hf, (view_two _ _ ha).2]
    exact dest_ne_adj _ _ _ ha hu
  · exact dest_ne_far _ _ _ _ hne ha

/-- **The two robots stay apart** when the rule does not step onto the other node. -/
theorem pos2_apart (u : HRule) (hu : u.move 3 V0 ≠ some 0) : ∀ t, pos2 u t 0 ≠ pos2 u t 1 := by
  intro t
  induction t with
  | zero => show (fun _ => false : W) ≠ unitW 0; decide
  | succ t ih =>
    have hstep : pos2 u (t + 1) = Function.update (pos2 u t) (act2 t)
      (hdest (pos2 u t (act2 t)) (frameOf (pos2 u t (act2 t)) (pos2 u t (1 - act2 t)))
        (u.move 3 (hview .none (pos2 u t) (pos2 u t (act2 t))
          (frameOf (pos2 u t (act2 t)) (pos2 u t (1 - act2 t)))))) := rfl
    rw [hstep]
    generalize pos2 u t = c at ih ⊢
    obtain ⟨p, q, rfl⟩ : ∃ p q : W, c = ![p, q] := ⟨c 0, c 1, by funext i; fin_cases i <;> rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ih
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have ha : act2 t = 0 := Fin.ext h
      rw [ha, Function.update_self, Function.update_of_ne (by decide)]
      have := key0 u hu p q ih
      simpa using this
    · have ha : act2 t = 1 := Fin.ext h
      rw [ha, Function.update_self, Function.update_of_ne (by decide)]
      have := key1 u hu q p (Ne.symm ih)
      simpa using fun h => this h.symm

/-! ## 2. The hidden tower, when the rule steps onto the other node -/

/-- The other occupied node seen from robot `j` (the node of the first robot elsewhere). -/
def other3 (c : Fin 3 → W) (j : Fin 3) : W :=
  if c 0 ≠ c j then c 0 else if c 1 ≠ c j then c 1 else c 2

/-- The six configurations of the period: `a, b` on `000` and `c` on `100`, and so on. -/
def orbit : Fin 6 → (Fin 3 → W) :=
  let o : W := fun _ => false
  let e : W := unitW 0
  ![![o, o, e], ![e, o, e], ![e, o, o], ![e, e, o], ![o, e, o], ![o, e, e]]

/-- The robot activated at the step `i` of the period (order `a, c, b`). -/
def actO (i : ℕ) : Fin 3 := Complete.π3 ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩

/-- **Every configuration of the period shows `V₀`** to its active robot, in the canonical
frame. -/
theorem orbit_view : ∀ i : Fin 6,
    hview .none (orbit i) (orbit i (actO i.val)) (frameOf (orbit i (actO i.val))
      (other3 (orbit i) (actO i.val))) = V0 := by decide

/-- **The period**: stepping onto the other occupied node goes round the six configurations. -/
theorem orbit_step : ∀ i : Fin 6,
    Function.update (orbit i) (actO i.val)
      (hdest (orbit i (actO i.val)) (frameOf (orbit i (actO i.val))
        (other3 (orbit i) (actO i.val))) (some 0)) =
      orbit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ := by decide

/-- **No configuration of the period is gathered**: each of the six `orbit i` has robots on both `000` and `100`.  Used by `pos3_orbit`-based `not_solves`. -/
theorem orbit_not_gathered : ∀ i : Fin 6, ¬ Gathered (orbit i) := by
  unfold Gathered; decide

/-- The positions of the run of the rule `u` on the tower start. -/
def pos3 (u : HRule) : ℕ → Fin 3 → W
  | 0 => orbit 0
  | t + 1 => Function.update (pos3 u t) (actO t)
      (hdest (pos3 u t (actO t)) (frameOf (pos3 u t (actO t)) (other3 (pos3 u t) (actO t)))
        (u.move 3 (hview .none (pos3 u t) (pos3 u t (actO t))
          (frameOf (pos3 u t (actO t)) (other3 (pos3 u t) (actO t))))))

/-- **The run on the tower start follows the period**: if the rule answers `flip 0` (`some 0`) at the canonical view `V0`, then `pos3 u t` is `orbit (t % 6)` for every `t`.  Uses `orbit_view` and `orbit_step`; consumed in `not_solves`. -/
theorem pos3_orbit (u : HRule) (hu : u.move 3 V0 = some 0) :
    ∀ t, pos3 u t = orbit ⟨t % 6, Nat.mod_lt _ (by norm_num)⟩ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hact : actO t = actO (t % 6) := by
      unfold actO; congr 2; omega
    show Function.update _ _ _ = _
    rw [ih, hact]
    have hv := orbit_view ⟨t % 6, Nat.mod_lt _ (by norm_num)⟩
    simp only at hv
    rw [hv, hu, orbit_step]
    congr 1
    exact Fin.ext (show (t % 6 + 1) % 6 = (t + 1) % 6 by omega)

/-! ## 3. The executions and the row -/

/-- The instance of two single robots on `000` and `100`. -/
def w2 : HInstance where
  d := 3
  one_le_d := by norm_num
  k := 2
  one_le := by norm_num
  start := ![fun _ => false, unitW 0]

/-- The instance of the hidden tower: `a, b` on `000`, `c` on `100`. -/
def w3 : HInstance where
  d := 3
  one_le_d := by norm_num
  k := 3
  one_le := by norm_num
  start := orbit 0

/-- The round-robin schedule `0, 1`. -/
def sched2 : RoundSchedule (Fin 2) := fun t => {act2 t}

/-- **`sched2` is an allowed schedule of `axes_hypercube_rr`**: sequential (one robot per round, each robot activated infinitely often) and round robin with order the identity.  Used in `exec2`. -/
theorem sched2_ok : Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
    sched2 := by
  exact Shared.sched2_allowed act2 (fun _ => rfl)

/-- The round-robin schedule `a, c, b`. -/
def sched3 : RoundSchedule (Fin 3) := fun t => {actO t}

/-- **`sched3` is an allowed schedule of `axes_hypercube_rr`**, from `Complete.sched3_ok` (same order `a, c, b`).  Used in `exec3`. -/
theorem sched3_ok : Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
    sched3 :=
  Complete.sched3_ok

/-- **The execution of a rule on `w2`.** -/
def exec2 (u : HRule) : HExecution Models.axes_hypercube_rr w2 u where
  pos := pos2 u
  active := sched2
  frame t j := frameOf (pos2 u t j) (pos2 u t (1 - (show Fin 2 from j)))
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

/-- **The execution of a rule on `w3`.** -/
def exec3 (u : HRule) : HExecution Models.axes_hypercube_rr w3 u where
  pos := pos3 u
  active := sched3
  frame t j := frameOf (pos3 u t j) (other3 (pos3 u t) j)
  start := rfl
  step_active t j hj := by
    have hj' : j = actO t := hj
    subst hj'
    show Function.update _ _ _ (actO t) = _
    rw [Function.update_self]; rfl
  step_idle t j hj := by
    have hj' : j ≠ actO t := hj
    exact Function.update_of_ne hj' _ _
  sched := sched3_ok

/-- **No rule gathers both `w2` and `w3`.** -/
theorem not_solves (u : HRule) :
    ¬ (hSolves Models.axes_hypercube_rr u w2 ∧ hSolves Models.axes_hypercube_rr u w3) := by
  rintro ⟨h2, h3⟩
  by_cases hu : u.move 3 V0 = some 0
  · refine not_gathers_of_forall (fun t => ?_) (h3.2 (exec3 u))
    show ¬ Gathered (pos3 u t)
    rw [pos3_orbit u hu t]; exact orbit_not_gathered _
  · refine not_gathers_of_forall (fun t hg => pos2_apart u hu t (hg 0 1)) (h2.2 (exec2 u))

/-- The occupancy `{000, 100}` of `Q₃`: an index of `Models.occClass_hypercube_rr` (hub task 267). -/
def occ3 : Σ d : ℕ, Finset (Fin d → Bool) := ⟨3, {fun _ => false, unitW 0}⟩

/-- **`w2` lies in the class of the occupancy `occ3`**: its start is a `P₂` (two adjacent words `000`, `100`), and its occupied words are exactly `{000, 100}`.  Used in `obligation_lb_Cicerone2025Gathering_hypercube_rr_0_occ3`. -/
theorem w2_occ3 : Models.occClass_hypercube_rr occ3 w2 := by
  refine ⟨Or.inl ⟨fun _ => false, unitW (0 : Fin 3), by unfold Models.cubeAdj; decide, fun j => ?_, ⟨(0 : Fin 2), rfl⟩,
    ⟨(1 : Fin 2), rfl⟩⟩, rfl, by decide⟩
  fin_cases j <;> simp [w2]

/-- **`w3` lies in the class of the occupancy `occ3`**: the tower start is a `P₂` on `000`, `100` with the same occupied words.  Used in `obligation_lb_Cicerone2025Gathering_hypercube_rr_0_occ3`. -/
theorem w3_occ3 : Models.occClass_hypercube_rr occ3 w3 := by
  refine ⟨Or.inl ⟨fun _ => false, unitW (0 : Fin 3), by unfold Models.cubeAdj; decide, fun j => ?_, ⟨(0 : Fin 3), rfl⟩,
    ⟨(2 : Fin 3), rfl⟩⟩, rfl, by decide⟩
  fin_cases j <;> simp [w3, orbit]

/-- **[Cicerone2025Gathering] Theorem 1, `hypercube-rr`, on the occupancy `{000, 100}` of `Q₃`**:
no rule gathers every admitted placement of it (`w2`, two robots, and `w3`, a tower of two and a
single robot).  This is the index `occ3` of the row `obligation_lb_Cicerone2025Gathering_hypercube_rr_0`
as restated in hub task 267 (one class per unsolvable occupancy); the row over every index is
STATED ONLY. -/
theorem obligation_lb_Cicerone2025Gathering_hypercube_rr_0_occ3 :
    QuestionOnT Models.model_hypercube_rr (Models.occClass_hypercube_rr occ3)
      Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact not_solves u ⟨hall w2 ⟨⟨trivial, trivial⟩, w2_occ3⟩, hall w3 ⟨⟨trivial, trivial⟩, w3_occ3⟩⟩

/-- The rule that never moves. -/
def stayRule : HRule := ⟨fun _ _ => none⟩

/-- **Non-vacuity of the impossibility**: a rule meets the goal on an admitted instance (one
robot). -/
theorem hypercube_rr_met :
    ∃ u w, Models.model_hypercube_rr.admits u w ∧ Models.model_hypercube_rr.Solves u w := by
  refine ⟨stayRule, ⟨3, by norm_num, 1, le_rfl, fun _ _ => false⟩, trivial, trivial, fun e => ?_⟩
  refine ⟨0, fun _ => false, fun t _ j => ?_⟩
  have : ∀ t, e.pos t = fun _ _ => false := by
    intro t
    induction t with
    | zero => exact e.start
    | succ t ih =>
      funext j
      by_cases hj : j ∈ e.active t
      · rw [e.step_active t j hj, ih]; rfl
      · rw [e.step_idle t j hj, ih]
  rw [this t]

end MobilityMatters.Survey.GatheringObliviousGraphs.Hypercube
