module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfActSucc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSched

@[expose] public section

/-!
# The invariant argument for three round-robin robots on a hypercube

Shared helper of the five `HypercubeUPath3EndOutHighCOutTFQStayROutZ*` files (task #4902): if a set
`good` of three-robot configurations contains the start, always has a frame choice that keeps it,
and never gathers, then no rule `u` solves `axes_hypercube_rr` from the start.  Each file
specialises `invariant` to its local `zfNext` (definitionally equal to `next` here).

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `invariant` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A node of the `d`-dimensional hypercube, as a coordinate vector of bits indexed by `Fin d`. -/
abbrev Word (d : ℕ) := Fin d → Bool

/-- The positions of three robots in dimension `d`: a function assigning each robot, indexed by `Fin 3`, a `Word d`. Robot `0` is the one that moves in `next`. -/
abbrev Conf (d : ℕ) := Fin 3 → Word d

/-- The word a robot at `c 0` moves to in frame `π` (cube view, no multiplicity). -/
def dest {d : ℕ} (u : HRule) (c : Conf d) (π : Equiv.Perm (Fin d)) : Word d :=
  hdest (c 0) π (u.move d (hview .none c (c 0) π))

/-- The configuration after the robot at `c 0` moves; the robots rotate. -/
def next {d : ℕ} (u : HRule) (c : Conf d) (π : Equiv.Perm (Fin d)) : Conf d :=
  ![c 1, c 2, dest u c π]

/-- The activation index of round `t`. -/
def act (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

/-- The robot activated in round `t + 1` is the successor in `Fin 3` of the robot activated in round `t`: `act` cycles through the three robots as `t` increases. This follows from `(act t).val = t % 3`. -/
theorem act_succ (t : ℕ) : act (t + 1) = act t + 1 :=
  Shared.ZfActSucc.act_succ_of_val act (fun _ => rfl) t

/-- The singleton schedule activating exactly `act t` in round `t` is allowed by the scheduler of `Models.axes_hypercube_rr`, for its order. Each round activates one robot, in the cyclic order given by `act`. -/
theorem sched :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => {act t}) :=
  Shared.ZfSched.sched_of_val act (fun _ => rfl)

/-- With multiplicity `.none`, the view of a robot at `p` through the frame `π` reads `1` at a frame word `z` exactly when some robot `r` of the configuration `c` occupies the node `hframe p π z` that `z` denotes in that frame, and `0` otherwise. Multiplicities are not reported: an occupied node reads `1` however many robots are there. The configuration `c` may have any number `k` of robots. -/
theorem view_none {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : (Fin d → Bool))
    (π : Equiv.Perm (Fin d)) (z : (Fin d → Bool)) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have he : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [he]

/-- With multiplicity `.none`, the view from `p` through the frame `π` depends on a configuration only through its set of occupied nodes. If `c` and `s` occupy the same nodes, as stated by `ho`, their `.none` views coincide, whatever their numbers `k` and `l` of robots. -/
theorem view_occ {d k l : ℕ} (c : Fin k → (Fin d → Bool)) (s : Fin l → (Fin d → Bool))
    (p : (Fin d → Bool)) (π : Equiv.Perm (Fin d))
    (ho : ∀ x, (∃ i, c i = x) ↔ ∃ i, s i = x) :
    hview .none c p π = hview .none s p π := by
  funext z
  rw [view_none, view_none]
  exact if_congr (ho _) rfl rfl

/-- A set of configurations that contains the start, can always be kept by a frame choice, and
never gathers, defeats every rule. -/
theorem invariant {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : Conf d)
    (good : Conf d → Prop) (hc : good c)
    (step : ∀ s, good s → ∃ π, good (next u s π))
    (sep : ∀ s, good s → ∃ i j, s i ≠ s j) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  let frame (s : {s // good s}) := Classical.choose (step s.val s.property)
  have hf (s : {s // good s}) : good (next u s.val (frame s)) :=
    Classical.choose_spec (step s.val s.property)
  let state : ℕ → {s // good s} :=
    Nat.rec ⟨c, hc⟩ (fun _ s => ⟨next u s.val (frame s), hf s⟩)
  let pos (t : ℕ) (j : Fin 3) := (state t).val (j - act t)
  have hsurj : ∀ i a : Fin 3, ∃ j : Fin 3, j - a = i := by decide
  have hself : ∀ a : Fin 3, a - a = 0 := by decide
  have hzero : ∀ j : Fin 3, j - 0 = j := by decide
  have hpos (t : ℕ) : pos t (act t) = (state t).val 0 := by
    change (state t).val (act t - act t) = _
    rw [hself]
  have hocc (t : ℕ) (x : Word d) :
      (∃ j, pos t j = x) ↔ ∃ i, (state t).val i = x := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j - act t, hj⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hsurj i (act t)
      exact ⟨j, (congrArg (state t).val hj).trans hi⟩
  have hstep (t : ℕ) (j : Fin 3) :
      pos (t + 1) j =
        if j = act t then dest u (state t).val (frame (state t)) else pos t j := by
    change (![ (state t).val 1, (state t).val 2, dest u (state t).val (frame (state t))] :
      Fin 3 → Word d) (j - act (t + 1)) = _
    rw [act_succ]
    exact vecCons_rotate_apply _ _ _ _
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := fun t => {act t}
      frame := fun t _ => frame (state t)
      start := by
        funext j
        change c (j - 0) = c j
        rw [hzero]
      step_active := by
        intro t j hj
        have hj' : j = act t := hj
        subst j
        change pos (t + 1) (act t) = hdest (pos t (act t)) (frame (state t))
          (u.move d (hview .none (pos t) (pos t (act t)) (frame (state t))))
        rw [hstep, ite_eq_left rfl, hpos, view_occ _ _ _ _ (hocc t)]
        rfl
      step_idle := by
        intro t j hj
        have hn : j ≠ act t := fun he => hj he
        rw [hstep, ite_eq_right hn]
      sched := sched }
  intro hs
  refine not_gathers_of_forall (pos := pos) (fun t hg => ?_) (hs.2 run)
  obtain ⟨i, j, hij⟩ := sep (state t).val (state t).property
  obtain ⟨i', hi'⟩ := hsurj i (act t)
  obtain ⟨j', hj'⟩ := hsurj j (act t)
  have he : (state t).val (i' - act t) = (state t).val (j' - act t) := hg i' j'
  rw [hi', hj'] at he
  exact hij he

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant
