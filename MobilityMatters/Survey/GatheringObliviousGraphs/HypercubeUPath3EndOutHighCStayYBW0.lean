module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays, the centre moves onto the other endpoint, then the robots of the distance-3 pair stay

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1495
(`path3_bad_endOut_high_cStay_yOnto`, `HypercubeUPath3EndOutHighCStayYB.lean`), split by the
answer `W` of the rule at a node of the pair at distance 3: robot at `flipR y b`, frame `1`,
occupied `flipR (flipR y a) e`, `flipR y b`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, centre stays, centre moves onto the other endpoint, then the robots of the distance-3 pair stay | `path3_bad_endOut_high_cStay_yOnto_wStay` | PROVED (CONDITIONAL: this rule case) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYBW0

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- Positivity of the capped view at frame 1: hview .none c p 1 v is positive exactly when some robot of the configuration c stands at the framed node hframe p 1 v. The cap 1 only distinguishes presence from absence. -/
private theorem w0_viewPositive {d k : ℕ} (c : Fin k → Fin d → Bool)
    (p v : Fin d → Bool) :
    0 < hview .none c p 1 v ↔ ∃ j, c j = hframe p 1 v := by
  change 0 < min (hcount c (hframe p 1 v)) 1 ↔ _
  rw [lt_min_iff, hcount, Finset.card_pos]
  change ((∃ j, j ∈ Finset.univ.filter (fun j => c j = hframe p 1 v)) ∧
    0 < (1 : ℕ)) ↔ _
  simp

/-- Two capped views with frame 1 are equal when, for every v, a robot of c stands at hframe p 1 v exactly when a robot of c' stands at hframe q 1 v. The hypothesis h is that agreement for all v; the conclusion identifies the views of the two configurations from positions p and q. -/
private theorem w0_viewAgreement {d k l : ℕ}
    (c : Fin k → Fin d → Bool) (c' : Fin l → Fin d → Bool) (p q : Fin d → Bool)
    (h : ∀ v, (∃ j, c j = hframe p 1 v) ↔ (∃ j, c' j = hframe q 1 v)) :
    hview .none c p 1 = hview .none c' q 1 := by
  funext v
  have hp : hview .none c p 1 v ≤ 1 := min_le_right _ _
  have hq : hview .none c' q 1 v ≤ 1 := min_le_right _ _
  have hpos := (w0_viewPositive c p v).trans ((h v).trans (w0_viewPositive c' q v).symm)
  by_cases hv : 0 < hview .none c p 1 v
  · have hv' := hpos.mp hv
    omega
  · have hv' : ¬ 0 < hview .none c' q 1 v := fun hv' => hv (hpos.mpr hv')
    omega

/-- The frame 1 sends v from p to q exactly when v is the pointwise exclusive-or of p and q. -/
private theorem w0_frameHit {d : ℕ} (p q v : Fin d → Bool) :
    hframe p 1 v = q ↔ v = (fun i => xor (p i) (q i)) := by
  have h (i : Fin d) : xor (p i) (v i) = q i ↔ v i = xor (p i) (q i) := by
    cases p i <;> cases q i <;> cases v i <;> decide
  constructor
  · intro he
    funext i
    exact (h i).mp (congrFun he i)
  · intro he
    funext i
    exact (h i).mpr (congrFun he i)

/-- Exclusive-or on Bool is commutative. -/
private theorem w0_xorComm (p q : Bool) : xor p q = xor q p := by
  cases p <;> cases q <;> decide

/-- Exclusive-or of a Bool with itself is false. -/
private theorem w0_xorSelf (p : Bool) : xor p p = false := by
  cases p <;> decide

/-- Occupancy of the three-robot list ![r, s, s]: some entry equals v exactly when v = r or v = s (the second robot s is repeated). -/
private theorem w0_towerOccupancy {V : Type*} (r s v : V) :
    (∃ j : Fin 3, (![r, s, s] : Fin 3 → V) j = v) ↔ v = r ∨ v = s := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
    · exact Or.inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Occupancy of the two-robot list ![r, s]: some entry equals v exactly when v = r or v = s. -/
private theorem w0_pairOccupancy {V : Type*} (r s v : V) :
    (∃ j : Fin 2, (![r, s] : Fin 2 → V) j = v) ↔ v = r ∨ v = s := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The capped view with frame 1 of the tower ![r, s, s], taken from the entry at index j, equals the capped view of the pair ![r, s] taken from s. This holds for every j : Fin 3, whether the entry is r or s. -/
private theorem w0_towerView {d : ℕ} (r s : Fin d → Bool) (j : Fin 3) :
    hview .none ![r, s, s] ((![r, s, s] : Fin 3 → Fin d → Bool) j) 1 =
      hview .none ![r, s] s 1 := by
  have hj : (![r, s, s] : Fin 3 → Fin d → Bool) j = r ∨
      (![r, s, s] : Fin 3 → Fin d → Bool) j = s := by
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
  apply w0_viewAgreement
  intro v
  rw [w0_towerOccupancy, w0_pairOccupancy]
  rcases hj with hj | hj
  · have hxor : (fun i => xor (r i) (s i)) = (fun i => xor (s i) (r i)) :=
      funext (fun i => w0_xorComm (r i) (s i))
    simp only [hj, w0_frameHit, w0_xorSelf, hxor, or_comm]
  · rw [hj]

/-- The robot activated at time t in the three-robot round-robin cycle: t % 3, as a Fin 3. -/
def w0_robot (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt t (by decide)⟩

/-- The active set at time t is the singleton containing the robot w0_robot t. -/
def w0_active (t : ℕ) : Set (Fin 3) := {w0_robot t}

/-- w0_active is allowed by the round-robin scheduler and order of Models.axes_hypercube_rr: each robot is activated once in every three-step cycle, and the active set at each time is a singleton. -/
private theorem w0_schedule :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order w0_active := by
  show MobilityMatters.Schedule.IsSequential w0_active ∧ RoundRobin w0_active
  refine ⟨⟨fun t => ⟨w0_robot t, rfl⟩, fun j T => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨3 * T + j.val, by omega, ?_⟩
    rw [w0_active, Set.mem_singleton_iff]
    apply Fin.ext
    have hj := j.isLt
    change j.val = (3 * T + j.val) % 3
    omega
  · show ({w0_robot t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    exact congrArg (fun i : Fin 3 => ({i} : Set (Fin 3))) (Fin.ext hj)

/-- The position trace over times for three robots: at time 0 the positions are ![x, y, z]; at time 1 they are ![x', y, z]; from time 2 onward they are ![x', z, z]. The values are arbitrary, in any type V. -/
def w0_trace {V : Type*} (x y z x' : V) : ℕ → Fin 3 → V
  | 0 => ![x, y, z]
  | 1 => ![x', y, z]
  | Nat.succ (Nat.succ _) => ![x', z, z]

private theorem w0_separated {V : Type*} (c : Fin 3 → V) (h : c 0 ≠ c 2) :
    ¬ Gathered c := by
  exact fun hg => h (hg 0 2)

/-- After the endpoint leaves along `e` and the centre moves onto `flipR y b`, then the robots of the distance-3 pair stay. -/
theorem path3_bad_endOut_high_cStay_yOnto_wStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some b)
    (hW : u.move d (hview .none ![flipR (flipR y a) e, flipR y b] (flipR y b) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let x := flipR y a
  let z := flipR y b
  let x' := flipR x e
  let c : Fin 3 → Fin d → Bool := ![x, y, z]
  have hxz : x ≠ z := by
    intro h
    have heq := congrFun h a
    change flipR y a a = flipR y b a at heq
    cases hy : y a <;> simp [flipR, hab, hy] at heq
  have hx'z : x' ≠ z := by
    intro h
    have heq := congrFun h a
    change flipR (flipR y a) e a = flipR y b a at heq
    have hae : a ≠ e := Ne.symm hea
    cases hy : y a <;> simp [flipR, hab, hae, hy] at heq
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := w0_trace x y z x'
      active := w0_active
      frame := fun _ _ => 1
      start := rfl
      step_active := by
        intro t j hj
        cases t with
        | zero =>
          have hj' : j = (0 : Fin 3) := hj
          subst j
          change x' = hdest x 1 (u.move d (hview .none c x 1))
          rw [show u.move d (hview .none c x 1) = some e from hE]
          rfl
        | succ t =>
          cases t with
          | zero =>
            have hj' : j = (1 : Fin 3) := hj
            subst j
            change z = hdest y 1 (u.move d (hview .none ![x', y, z] y 1))
            rw [show u.move d (hview .none ![x', y, z] y 1) = some b from hY]
            rfl
          | succ t =>
            let q : Fin 3 → Fin d → Bool := ![x', z, z]
            change q j = hdest (q j) 1 (u.move d (hview .none q (q j) 1))
            rw [show hview .none q (q j) 1 = hview .none ![x', z] z 1 from
              w0_towerView x' z j,
              show u.move d (hview .none ![x', z] z 1) = none from hW]
            rfl
      step_idle := by
        intro t j hj
        cases t with
        | zero =>
          have hj' : j ≠ (0 : Fin 3) := hj
          change (![x', y, z] : Fin 3 → Fin d → Bool) j = c j
          fin_cases j <;> first | rfl | exact (hj' rfl).elim
        | succ t =>
          cases t with
          | zero =>
            have hj' : j ≠ (1 : Fin 3) := hj
            change (![x', z, z] : Fin 3 → Fin d → Bool) j =
              (![x', y, z] : Fin 3 → Fin d → Bool) j
            fin_cases j <;> first | rfl | exact (hj' rfl).elim
          | succ t => rfl
      sched := w0_schedule }
  refine ⟨3, by decide, c, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hsolves
    have hnever : ∀ t, ¬ Gathered (run.pos t) := by
      intro t
      apply w0_separated
      cases t with
      | zero => exact hxz
      | succ t =>
        cases t with
        | zero => exact hx'z
        | succ t => exact hx'z
    exact not_gathers_of_forall hnever (hsolves.2 run)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYBW0
