module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRR
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRrDistinct
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRrDistinct
public import MobilityMatters.Formalization.Bound.GatheringObliviousGraphs.RingRrDistinct

@[expose] public section

/-!
# Gathering on rings under round robin from dispersed starts: three robots on three consecutive
nodes (12 Nov 2026)

`questionOnT_ring_rr_distinct` (`QuestionOnT … (Bound.exact 3)`): [Navarra2025Oblivious]
Theorem III.2 ii), three robots on three consecutive nodes, on the 3-ring.  This was the generated
row `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` until the audit of hub task 269
(ruling of 23 Nov 2026) restated that row per start on `Models.unsolvableStart_ring_rr_distinct`
(STATED ONLY); the team-three form proved here is its 3-ring instance, and
`unsolvableStart_ring_rr_distinct_inhabited` is the witness that the new class is inhabited.

| source | Lean | status |
|---|---|---|
| Thm III.2 ii), the 3-ring, team of three | `questionOnT_ring_rr_distinct` | PROVED |
| the class of the row is inhabited | `unsolvableStart_ring_rr_distinct_inhabited` | PROVED |
| the class has an instance some rule admits (the row's `_at_model_inhabited`) | `lb_ring_rr_distinct_0_class_admitted` | PROVED |
| Thm III.2 ii) every `n`, Lemmas III.2, III.3 (per start) | row `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` | STATED ONLY |

The instance: the ring of `3` nodes, robot `j` on node `j` (three consecutive nodes, and every
node), round robin in the order `0, 1, 2`.  On `3` nodes a robot of a configuration that is not
gathered sees one of three views (`view_cases`): `F = [1,1,1]` (every node occupied), `A₁ = [1,1,0]`
and `A₂ = [1,0,1]` (two occupied nodes, the other one at `+1`, resp. `−1`, in its frame).  So the
rule is three answers `f, x, y`.  The adversary (`ori`) orients the robots:

* `f = stay`: nobody ever moves;
* the rule, at a configuration with two occupied nodes, has a frame whose answer is *not* "to the
  other occupied node" (`x ≠ fwd` or `y ≠ bwd`): the adversary always takes that frame.  A move
  that gathers three robots on two nodes is the lone robot stepping onto the other node, so no
  move ever gathers;
* both frames answer "to the other occupied node": the first robot steps onto the node of the
  next one, and from then on the robot activated in round `t` stands with the robot of round
  `t + 2` while the robot of round `t + 1` stands alone (`Inv`); the activated robot joins the
  lone one, and the invariant holds again.

The one-step statement is decided over the `27` answers, the `27` configurations and the `3`
rounds modulo `3` (`inv_step`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRDistinct

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRR (act rr_ok)

/-! ## 1. The three views -/

/-- A configuration of three robots on the ring of three nodes. -/
abbrev C3 := Fin 3 → ZMod 3

instance (c : C3) : Decidable (Gathered c) := by unfold Gathered; infer_instance

/-- The view `F = [1,1,1]` on the ring of three nodes: every node is occupied by exactly one robot. -/
def F3 : ZMod 3 → ℕ := ![1, 1, 1]
/-- The view `A₁ = [1,1,0]`: two nodes are occupied, the node of the viewing robot and the node at `+1`; the node at `−1` is empty. -/
def A1 : ZMod 3 → ℕ := ![1, 1, 0]
/-- The view `A₂ = [1,0,1]`: two nodes are occupied, the node of the viewing robot and the node at `−1`; the node at `+1` is empty. -/
def A2 : ZMod 3 → ℕ := ![1, 0, 1]

/-- **The views of a configuration that is not gathered.** -/
theorem view_cases : ∀ (c : C3) (j : Fin 3) (o : Bool), ¬ Gathered c →
    view .none c (c j) o = F3 ∨ view .none c (c j) o = A1 ∨ view .none c (c j) o = A2 := by
  unfold Gathered; decide

/-- The rule read as three answers. -/
def ans (f x y : Move) (v : ZMod 3 → ℕ) : Move :=
  if v = F3 then f else if v = A1 then x else if v = A2 then y else .stay

/-- For any rule `mv`, any configuration `c` that is not gathered (`hc`), any robot `j` and any orientation `o`, the move of `mv` at `3` nodes on the view `view .none c (c j) o` equals `ans (mv 3 F3) (mv 3 A1) (mv 3 A2)` on that view: the rule is read through its three answers on `F3`, `A1`, `A2`, by `view_cases`. -/
theorem ans_view (mv : (n : ℕ) → (ZMod n → ℕ) → Move) (c : C3) (j : Fin 3) (o : Bool)
    (hc : ¬ Gathered c) :
    mv 3 (view .none c (c j) o) = ans (mv 3 F3) (mv 3 A1) (mv 3 A2) (view .none c (c j) o) := by
  rcases view_cases c j o hc with h | h | h <;> rw [h] <;> unfold ans
  · simp
  · simp [show A1 ≠ F3 by decide]
  · simp [show A2 ≠ F3 by decide, show A2 ≠ A1 by decide]

/-! ## 2. The adversary and the invariant -/

/-- **The adversary's orientation.**  At the full view: the orientation that sends the robot
onto the node `+1`.  At two occupied nodes: the frame whose answer is not "to the other occupied
node", if there is one. -/
def ori (f x y : Move) (c : C3) (j : Fin 3) : Bool :=
  if view .none c (c j) true = F3 then decide (f = .fwd)
  else
    let o₁ := decide (view .none c (c j) true = A1)
    if x ≠ .fwd then o₁ else if y ≠ .bwd then !o₁ else o₁

/-- One round: robot `i` moves, with the adversary's orientation. -/
def stepc (f x y : Move) (c : C3) (i : Fin 3) : C3 :=
  Function.update c i (c i + sign (ori f x y c i) *
    (ans f x y (view .none c (c i) (ori f x y c i))).delta)

/-- The start: robot `j` on node `j`. -/
def s3 : C3 := fun j => (j.val : ZMod 3)

/-- **The invariant**, at the configuration `c` of a round whose activated robot is `i`. -/
def Inv (f x y : Move) (c : C3) (i : Fin 3) : Prop :=
  if f = .stay then c = s3
  else if x ≠ .fwd ∨ y ≠ .bwd then ¬ Gathered c
  else (c = s3 ∧ i = 0) ∨ (c i = c (i + 2) ∧ c (i + 1) ≠ c i)

instance (f x y : Move) (c : C3) (i : Fin 3) : Decidable (Inv f x y c i) := by
  unfold Inv Gathered; infer_instance

/-- The invariant `Inv f x y` holds at the start `s3` with robot `0` activated, for all three answers `f`, `x`, `y`. -/
theorem inv_start (f x y : Move) : Inv f x y s3 0 := by
  cases f <;> cases x <;> cases y <;> decide

/-- **The one-step statement**, decided. -/
theorem inv_step : ∀ (f x y : Move) (c : C3) (i : Fin 3), Inv f x y c i →
    Inv f x y (stepc f x y c i) (i + 1) ∧ ¬ Gathered c := by
  intro f x y
  cases f <;> cases x <;> cases y <;> decide

/-! ## 3. The execution -/

section run

variable (mv : (n : ℕ) → (ZMod n → ℕ) → Move)

/-- The program of three robots. -/
def a3 : RingProgram := ⟨3, mv⟩

/-- The ring of three nodes, robot `j` on node `j`. -/
def ring3 : RingInstance := ⟨3, le_rfl, fun _ j => (j.val : ZMod 3)⟩

/-- The answer of the rule `mv` at `3` nodes on the full view `F3`: `mv 3 F3`. -/
def fa : Move := mv 3 F3
/-- The answer of the rule `mv` at `3` nodes on the view `A1`: `mv 3 A1`. -/
def xa : Move := mv 3 A1
/-- The answer of the rule `mv` at `3` nodes on the view `A2`: `mv 3 A2`. -/
def ya : Move := mv 3 A2

/-- The robot of round `t`. -/
def act3 (t : ℕ) : Fin 3 := act (a3 mv) le_rfl t

/-- The robot of round `t + 1` is the robot of round `t` plus one in `Fin 3`: round robin runs in the order of the indices. -/
theorem act3_succ (t : ℕ) : act3 mv (t + 1) = act3 mv t + 1 := by
  apply Fin.ext
  show (t + 1) % 3 = ((⟨t % 3, _⟩ : Fin 3) + 1 : Fin 3).val
  rw [Fin.val_add]; simp only [Fin.val_one]; omega

/-- The positions of the run. -/
def pos3 : ℕ → C3
  | 0 => s3
  | t + 1 => stepc (fa mv) (xa mv) (ya mv) (pos3 t) (act3 mv t)

/-- At every round `t` the invariant `Inv (fa mv) (xa mv) (ya mv)` holds at the configuration `pos3 mv t` with the activated robot `act3 mv t`; by induction from `inv_start`, using `act3_succ` and the first part of `inv_step`. -/
theorem pos3_inv : ∀ t, Inv (fa mv) (xa mv) (ya mv) (pos3 mv t) (act3 mv t)
  | 0 => inv_start _ _ _
  | t + 1 => by
    rw [act3_succ]
    exact (inv_step _ _ _ _ _ (pos3_inv t)).1

/-- The configuration `pos3 mv t` is not gathered at any round `t`; this is the second part of `inv_step` applied to `pos3_inv`. -/
theorem pos3_never (t : ℕ) : ¬ Gathered (pos3 mv t) :=
  (inv_step _ _ _ _ _ (pos3_inv mv t)).2

/-- For a configuration `c` that is not gathered (`hc`), the destination `dest (n := 3) .none (a3 mv) c o j` of robot `j` with orientation `o` is `c j + sign o * (ans (fa mv) (xa mv) (ya mv) (view .none c (c j) o)).delta`: the program `a3 mv` acts through its three answers, by `ans_view`. -/
theorem dest_eq (c : C3) (hc : ¬ Gathered c) (o : Bool) (j : Fin 3) :
    dest (n := 3) .none (a3 mv) c o j =
      c j + sign o * (ans (fa mv) (xa mv) (ya mv) (view .none c (c j) o)).delta := by
  unfold dest
  exact congrArg (fun m : Move => c j + sign o * m.delta) (ans_view mv c j o hc)

/-- **The execution** of the rule on `ring3`, round robin in the order of the indices. -/
def exec3 : Execution Models.axes_ring_rr_distinct ring3 (a3 mv) where
  pos := pos3 mv
  active t := {act3 mv t}
  orient t j := ori (fa mv) (xa mv) (ya mv) (pos3 mv t) j
  start := rfl
  step_active t j hj := by
    have hj' : j = act3 mv t := hj
    subst hj'
    show Function.update _ _ _ (act3 mv t) = _
    rw [Function.update_self]
    exact (dest_eq mv _ (pos3_never mv t) _ _).symm
  step_idle t j hj := by
    have hj' : j ≠ act3 mv t := hj
    exact Function.update_of_ne hj' _ _
  sched := rr_ok (a3 mv) le_rfl

theorem not_solves3 : ¬ ringSolves Models.axes_ring_rr_distinct (a3 mv) ring3 := fun h =>
  not_gathers_of_forall (pos3_never mv) (h.2 (exec3 mv))

end run

/-! ## 4. The row -/

theorem s3_inj : Function.Injective s3 := by decide

theorem s3_not_gathered : ¬ Gathered s3 := by unfold Gathered; decide

/-- **[Navarra2025Oblivious] Theorem III.2 ii), `ring-rr-distinct`, the team of three**: no rule
run by three robots gathers every admitted dispersed start under round robin (the row
`obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` as generated before hub task 269). -/
theorem questionOnT_ring_rr_distinct :
    QuestionOnT Models.model_ring_rr_distinct (fun _ => True) (Bound.exact 3) Bound.finite
      Bound.finite Bound.finite := by
  refine QuestionOnT.of_forall fun u C _ =>
    ⟨⟨ring3, 3, by omega⟩, ⟨⟨⟨rfl, s3_inj⟩, s3_not_gathered⟩, rfl⟩, trivial, fun h => ?_⟩
  exact not_solves3 u.move h.1.2

#print axioms questionOnT_ring_rr_distinct

/-- **The class of the row `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` is inhabited**
(hub task 269): the 3-ring with robot `j` on node `j` is admitted for every rule and its start is
three robots on three consecutive nodes. -/
theorem unsolvableStart_ring_rr_distinct_inhabited :
    ∃ w : Models.model_ring_rr_distinct.World,
      (∀ u, Models.model_ring_rr_distinct.admits u w) ∧ Models.unsolvableStart_ring_rr_distinct w :=
  ⟨⟨ring3, 3, by omega⟩, fun _ => ⟨⟨rfl, s3_inj⟩, s3_not_gathered⟩,
    Or.inl ⟨1, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩⟩

#print axioms unsolvableStart_ring_rr_distinct_inhabited

/-! ## 5. Non-vacuity: three robots on a dispersed start, gathered under every round-robin order

On the ring of six nodes, robots on `0, 2, 4`, the rule `near` (stay between two occupied
neighbours; else step toward an occupied neighbour, else toward an occupied node at distance
two, else three) gathers within six rounds, under each of the six round-robin orders and
whatever the orientations: the configurations reachable in `t` rounds are listed
(`reach6`, both orientations at every activation) and the ones of round `6` are gathered
(`reach6_gathered`, decided); a gathered configuration stays (`stay6`). -/

/-- The witness rule. -/
def near : UniformRingProgram where
  move _ v :=
    if 1 ≤ v 1 ∧ 1 ≤ v (-1) then .stay
    else if 1 ≤ v 1 then .fwd
    else if 1 ≤ v (-1) then .bwd
    else if 1 ≤ v 2 then .fwd
    else if 1 ≤ v (-2) then .bwd
    else if 1 ≤ v 3 then .fwd
    else .stay

/-- A configuration of three robots on the ring of six nodes. -/
abbrev C6 := Fin 3 → ZMod 6

instance (c : C6) : Decidable (Gathered c) := by unfold Gathered; infer_instance

/-- The start: robot `j` on node `2 j`. -/
def s6 : C6 := fun j => 2 * (j.val : ZMod 6)

/-- The ring of six nodes, robot `j` on node `2 j`. -/
def ring6 : RingInstance := ⟨6, by norm_num, fun _ j => 2 * (j.val : ZMod 6)⟩

/-- One round: robot `j` moves with the orientation `o`. -/
def step6 (c : C6) (j : Fin 3) (o : Bool) : C6 :=
  Function.update c j (c j + sign o * (near.move 6 (view .none c (c j) o)).delta)

/-- The robot of round `t` under the order `p`. -/
def rob (p : Fin 3 → Fin 3) (t : ℕ) : Fin 3 := p ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The configurations reachable in `t` rounds under the order `p`. -/
def reach6 (p : Fin 3 → Fin 3) : ℕ → List C6
  | 0 => [s6]
  | t + 1 => (reach6 p t).flatMap fun c => [step6 c (rob p t) true, step6 c (rob p t) false]

theorem reach6_gathered : ∀ p : Fin 3 → Fin 3, Function.Injective p →
    ∀ c ∈ reach6 p 6, Gathered c := by
  decide +kernel

theorem stay6 : ∀ c : C6, Gathered c → ∀ (j : Fin 3) (o : Bool), step6 c j o = c := by
  decide +kernel

theorem s6_inj : Function.Injective s6 := by decide

theorem s6_not_gathered : ¬ Gathered s6 := by decide

/-- **Every execution of the rule `near` by three robots from `ring6` gathers.** -/
theorem near_gathers (e : Execution Models.axes_ring_rr_distinct ring6 (near.run 3)) :
    Gathers e.pos := by
  obtain ⟨-, π, hπ⟩ := e.sched
  let P : ℕ → C6 := fun t => e.pos t
  have hst : ∀ t, P (t + 1) = step6 (P t) (rob π t) (e.orient t (rob π t)) := by
    intro t
    have hA : e.active t = {rob π t} := hπ t ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩ rfl
    funext j
    by_cases hj : j = rob π t
    · subst hj
      have h1 := e.step_active t (rob π t) (by rw [hA]; rfl)
      unfold step6; rw [Function.update_self]; exact h1
    · have h1 := e.step_idle t j (by rw [hA]; exact hj)
      unfold step6; rw [Function.update_of_ne hj]; exact h1
  have hreach : ∀ t, P t ∈ reach6 π t := by
    intro t
    induction t with
    | zero => show e.pos 0 ∈ [s6]; rw [e.start]; exact List.mem_singleton_self _
    | succ t ih =>
      rw [hst t]
      simp only [reach6, List.mem_flatMap]
      refine ⟨P t, ih, ?_⟩
      cases e.orient t (rob π t) <;> simp
  have hg6 : Gathered (P 6) := reach6_gathered π π.injective _ (hreach 6)
  have hstable : ∀ t, 6 ≤ t → P t = P 6 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [hst t, ih, stay6 _ hg6]
  exact ⟨6, P 6 0, fun t ht j => by
    show P t j = P 6 0
    rw [hstable t ht]; exact hg6 j 0⟩

/-- **Non-vacuity of `questionOnT_ring_rr_distinct`**: a rule run by three robots
gathers an admitted dispersed start under every round-robin order. -/
theorem ring_rr_distinct_met :
    QuestionOnT.Met Models.model_ring_rr_distinct (fun _ => True) (Bound.exact 3) :=
  ⟨near, 0, ⟨ring6, 3, by omega⟩, ⟨⟨⟨rfl, s6_inj⟩, s6_not_gathered⟩, rfl⟩, trivial,
    ⟨⟨rfl, s6_inj, fun e => near_gathers e⟩, s6_not_gathered⟩⟩

#print axioms ring_rr_distinct_met

/-- **The non-vacuity obligation of the row `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0`**
(hub task 269; the statement of `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited`
of `Formalization/Bound`): the class `Models.unsolvableStart_ring_rr_distinct` has an instance that
the model admits for some rule (the 3-ring with robot `j` on node `j`, for the rule `near`). -/
theorem lb_ring_rr_distinct_0_class_admitted :
    Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited := by
  unfold Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited
  obtain ⟨w, hw, hu⟩ := unsolvableStart_ring_rr_distinct_inhabited
  exact ⟨near, w, hw near, hu⟩

#print axioms lb_ring_rr_distinct_0_class_admitted

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRDistinct
