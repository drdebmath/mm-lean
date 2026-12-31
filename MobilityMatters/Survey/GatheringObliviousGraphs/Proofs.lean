module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingSequential
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingSsyncBlind
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingSequential
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingSsyncBlind
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Gathering by oblivious robots on rings: proofs over the generated models

The obligations of `Claims.gathering_oblivious_graphs` proved here are stated over the
**generated** models of `Survey/GatheringObliviousGraphs/Models.lean` (assembler
`Assemble/ObliviousGraphGathering.lean`).

**6 Nov 2026 (lane L5).**  The models are now `Assemble.ObliviousGraphGatheringTeam.assembleT`:
the instance carries the team (`TeamRingInstance`), an algorithm is one rule
(`UniformRingProgram`) run by the team of the instance, and the per-instance rows read the team
of the instance (`3 ≤ M.teamAt alg w`).  The engine's adversaries below are generic in the
program and the ring instance, so the proofs apply them to `u.run w.k` and `w.ring`.  The
non-vacuity witnesses are rules of the same model (`ring_sequential_goal_met`: the team of
two, `ring_ssync_blind_goal_met`: the team of one), and the classes of the rows are inhabited
(`ring_sequential_class_inhabited`, `ring_ssync_blind_class_inhabited`).

## SSYNC without multiplicity detection: no team of two or more robots gathers

`obligation_optimal_time_ring_ssync_blind` (the survey's "impossible, for every `k ≥ 2`",
[Klasing2008Ring] Proposition 2.1, stated for ASYNC; the survey notes the adversary is
semi-synchronous) is proved **per instance**, as generated: from **every** start with one
robot per node, every program of `k ≥ 2` robots has a fair SSYNC execution that is never
gathered.  This is stronger than Proposition 2.1, which gives *some* start.

The adversary (`ssyncConf`):

* robots on the node of robot `0` get the orientation `+1`, the others `-1`
  (`orientRule`), so robots on one node always move together, and when exactly two nodes
  are occupied the two groups see the **same** view (`view_none_mirror`: without
  multiplicity detection the configuration is symmetric under the reflection that swaps the
  two nodes);
* in round `t` it activates every robot, unless that would gather them; then it activates
  only the robots on the node of robot `t mod k` (`ssyncAct`).

Robot `t mod k` is active in round `t`, so the schedule is fair (`ssync_fair`).  If the
full activation would gather all robots on a node `g` and the partial one would too, then
every robot outside the activated group already stands on `g` and does not move; by the
mirror lemma the activated group computes the same move, so it does not move either, and
it is not on `g` -- a contradiction (`ssync_next_not_gathered`).

**Non-vacuity**: the smaller team exists and meets the goal -- the one-robot idle program
solves every admitted instance (`Assemble.ObliviousGraphGathering.idle_one_solves`), a
**degenerate** solver (one robot is always gathered); no non-degenerate solver exists in
this variant, which is the content of the row.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC (count_eq_zero_iff cap_none_eq)

/-! ## Views without multiplicity detection -/

/-- **The mirror lemma**: if exactly the nodes `x` and `y` are occupied, a robot on `x` with
orientation `o` and a robot on `y` with the opposite orientation see the same view, when the
robots have no multiplicity detection. -/
theorem view_none_mirror {n k : ℕ} (c : Fin k → ZMod n) (x y : ZMod n)
    (hocc : ∀ l, c l = x ∨ c l = y) (hx : ∃ l, c l = x) (hy : ∃ l, c l = y) (o : Bool) :
    view .none c x o = view .none c y (!o) := by
  funext z
  simp only [view, sign_not, cap_none_eq, count_eq_zero_iff]
  have occ : ∀ p : ZMod n, (∃ l, c l = p) ↔ (p = x ∨ p = y) := by
    intro p
    constructor
    · rintro ⟨l, hl⟩
      rcases hocc l with h | h
      · left; rw [← hl, h]
      · right; rw [← hl, h]
    · rintro (h | h)
      · obtain ⟨l, hl⟩ := hx; exact ⟨l, hl.trans h.symm⟩
      · obtain ⟨l, hl⟩ := hy; exact ⟨l, hl.trans h.symm⟩
  have key : (x + sign o * z = x ∨ x + sign o * z = y) ↔
      (y + -sign o * z = x ∨ y + -sign o * z = y) := by
    constructor
    · rintro (h | h)
      · right; linear_combination (-1 : ZMod n) * h
      · left; linear_combination (-1 : ZMod n) * h
    · rintro (h | h)
      · right; linear_combination (-1 : ZMod n) * h
      · left; linear_combination (-1 : ZMod n) * h
  have e1 : (∀ j, c j ≠ x + sign o * z) ↔ (∀ j, c j ≠ y + -sign o * z) := by
    have h1 := occ (x + sign o * z)
    have h2 := occ (y + -sign o * z)
    constructor
    · intro h j hj
      exact (fun ⟨l, hl⟩ => h l hl) (h1.mpr (key.mpr (h2.mp ⟨j, hj⟩)))
    · intro h j hj
      exact (fun ⟨l, hl⟩ => h l hl) (h2.mpr (key.mp (h1.mp ⟨j, hj⟩)))
  by_cases ha : ∀ j, c j ≠ x + sign o * z
  · rw [if_pos ha, if_pos (e1.mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha (e1.mpr hb))]

/-- A move that leaves the robot where it is has displacement `0`. -/
theorem delta_eq_zero_of_dest {n : ℕ} (p : ZMod n) (o : Bool) (d : ZMod n)
    (h : p + sign o * d = p) : d = 0 := by
  have h1 : sign o * d = 0 := by linear_combination h
  have h2 : sign o * (sign o * d) = 0 := by rw [h1, mul_zero]
  rw [← mul_assoc, sign_mul_self, one_mul] at h2
  exact h2

/-! ## The SSYNC adversary -/

section SSync

variable {n : ℕ} (alg : RingProgram) (hk : 0 < alg.robots)

/-- Robot `0`. -/
def r0 : Fin alg.robots := ⟨0, hk⟩

/-- Robot `t mod k`. -/
def ptr (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt _ hk⟩

/-- The adversary's orientations: `+1` on the node of robot `0`, `-1` elsewhere. -/
def orientRule (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) : Bool :=
  decide (c j = c (r0 alg hk))

/-- Where each robot goes if it is activated, without multiplicity detection. -/
def destAll (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) : ZMod n :=
  dest .none alg c (orientRule alg hk c j) j

/-- The adversary's activated set in round `t`: everybody, unless that gathers the robots;
then the robots on the node of robot `t mod k`. -/
noncomputable def ssyncAct (c : Fin alg.robots → ZMod n) (t : ℕ) : Set (Fin alg.robots) :=
  haveI := Classical.propDecidable (Gathered (destAll alg hk c))
  if Gathered (destAll alg hk c) then {j | c j = c (ptr alg hk t)} else Set.univ

/-- The next configuration. -/
noncomputable def ssyncNext (c : Fin alg.robots → ZMod n) (t : ℕ) : Fin alg.robots → ZMod n :=
  fun j =>
    haveI := Classical.propDecidable (j ∈ ssyncAct alg hk c t)
    if j ∈ ssyncAct alg hk c t then destAll alg hk c j else c j

/-- The configurations of the adversary's execution. -/
noncomputable def ssyncConf (s : Fin alg.robots → ZMod n) : ℕ → Fin alg.robots → ZMod n
  | 0 => s
  | t + 1 => ssyncNext alg hk (ssyncConf s t) t

theorem ptr_mem_ssyncAct (c : Fin alg.robots → ZMod n) (t : ℕ) :
    ptr alg hk t ∈ ssyncAct alg hk c t := by
  unfold ssyncAct
  split_ifs
  · exact rfl
  · trivial

/-- **One round of the adversary keeps the robots apart.** -/
theorem ssync_next_not_gathered (c : Fin alg.robots → ZMod n) (t : ℕ) (hc : ¬ Gathered c) :
    ¬ Gathered (ssyncNext alg hk c t) := by
  classical
  by_cases hg : Gathered (destAll alg hk c)
  · intro hng
    set r := ptr alg hk t with hr
    set g := destAll alg hk c r with hgdef
    have hall : ∀ j, destAll alg hk c j = g := fun j => hg j r
    have hact : ∀ j, j ∈ ssyncAct alg hk c t ↔ c j = c r := by
      intro j; unfold ssyncAct; rw [if_pos hg]; rfl
    have hnext_r : ssyncNext alg hk c t r = g := by
      unfold ssyncNext; rw [if_pos ((hact r).mpr rfl)]
    have hout : ∀ j, c j ≠ c r → c j = g := by
      intro j hj
      have h1 := hng j r
      unfold ssyncNext at h1
      rw [if_neg (fun h => hj ((hact j).mp h))] at h1
      exact h1.trans hnext_r
    by_cases hcr : c r = g
    · apply hc
      have hallg : ∀ l, c l = g := fun l => by
        by_cases h : c l = c r
        · rw [h, hcr]
        · exact hout l h
      intro i j; rw [hallg i, hallg j]
    · obtain ⟨j, hj⟩ : ∃ j, c j ≠ c r := by
        by_contra h
        push_neg at h
        exact hc (fun i i' => (h i).trans (h i').symm)
      have hjg := hout j hj
      have hocc : ∀ l, c l = c r ∨ c l = c j := fun l => by
        by_cases h : c l = c r
        · exact Or.inl h
        · exact Or.inr ((hout l h).trans hjg.symm)
      have horient : orientRule alg hk c j = !orientRule alg hk c r := by
        unfold orientRule
        rcases hocc (r0 alg hk) with h | h
        · rw [h]; simp [hj]
        · rw [h]; simp [Ne.symm hj]
      have hview : view .none c (c j) (orientRule alg hk c j) =
          view .none c (c r) (orientRule alg hk c r) := by
        rw [horient]
        exact (view_none_mirror c (c r) (c j) hocc ⟨r, rfl⟩ ⟨j, rfl⟩ _).symm
      have hjstay : destAll alg hk c j = c j := by rw [hall j, hjg]
      unfold destAll dest at hjstay
      have hd := delta_eq_zero_of_dest _ _ _ hjstay
      rw [hview] at hd
      have hrstay : destAll alg hk c r = c r := by
        unfold destAll dest; rw [hd, mul_zero, add_zero]
      exact hcr (hrstay.symm.trans hgdef.symm)
  · have hact : ∀ j, j ∈ ssyncAct alg hk c t := by
      intro j; unfold ssyncAct; rw [if_neg hg]; trivial
    have : ssyncNext alg hk c t = destAll alg hk c := by
      funext j; unfold ssyncNext; rw [if_pos (hact j)]
    rw [this]; exact hg

theorem ssyncConf_not_gathered (s : Fin alg.robots → ZMod n) (hs : ¬ Gathered s) :
    ∀ t, ¬ Gathered (ssyncConf alg hk s t) := by
  intro t
  induction t with
  | zero => exact hs
  | succ t ih => exact ssync_next_not_gathered alg hk _ t ih

theorem ssync_isSSync (s : Fin alg.robots → ZMod n) :
    IsSSync (fun t => ssyncAct alg hk (ssyncConf alg hk s t) t) := by
  refine ⟨fun t => ⟨_, ptr_mem_ssyncAct alg hk _ t⟩, fun a t => ?_⟩
  refine ⟨alg.robots * t + a.val, ?_, ?_⟩
  · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk
    omega
  · have hp : ptr alg hk (alg.robots * t + a.val) = a := by
      ext; simp [ptr, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
    have := ptr_mem_ssyncAct alg hk (ssyncConf alg hk s (alg.robots * t + a.val))
      (alg.robots * t + a.val)
    rw [hp] at this
    exact this

/-- **The adversary's execution**, under every SSYNC variant without multiplicity
detection. -/
noncomputable def ssyncExecution (axes : GatherAxes) (hμ : axes.multiplicity = .none)
    (hs : axes.scheduler = .ssync) (w : RingInstance) (alg : RingProgram)
    (hk : 0 < alg.robots) : Execution axes w alg where
  pos := ssyncConf alg hk (w.start alg.robots)
  active t := ssyncAct alg hk (ssyncConf alg hk (w.start alg.robots) t) t
  orient t j := orientRule alg hk (ssyncConf alg hk (w.start alg.robots) t) j
  start := rfl
  step_active t j hj := by
    show ssyncNext alg hk _ t j = _
    unfold ssyncNext
    rw [if_pos hj, hμ]
    rfl
  step_idle t j hj := by
    show ssyncNext alg hk _ t j = _
    unfold ssyncNext
    rw [if_neg hj]
  sched := by
    rw [hs]
    exact ssync_isSSync alg hk _

end SSync

/-- **SSYNC, no multiplicity detection**: from every start that is not gathered, every
program has an admitted execution that never gathers. -/
theorem ssync_none_not_gathers (axes : GatherAxes) (hμ : axes.multiplicity = .none)
    (hs : axes.scheduler = .ssync) (w : RingInstance) (alg : RingProgram)
    (hk : 0 < alg.robots) (hstart : ¬ Gathered (w.start alg.robots)) :
    ¬ Gathers (ssyncExecution axes hμ hs w alg hk).pos :=
  not_gathers_of_forall (ssyncConf_not_gathered alg hk _ hstart)

/-- A dispersed start of two or more robots is not gathered. -/
theorem not_gathered_of_injective {n k : ℕ} (s : Fin k → ZMod n) (hs : Function.Injective s)
    (hk : 2 ≤ k) : ¬ Gathered s := by
  intro h
  have := hs (h ⟨0, by omega⟩ ⟨1, by omega⟩)
  simp [Fin.ext_iff] at this

open Models in
/-- **Row `obligation_optimal_time_ring_ssync_blind`, PROVED over the generated model**:
under SSYNC without multiplicity detection, no rule run by a team of `k ≥ 2` robots gathers
from any start with one robot per node (the team is the instance's, 6 Nov 2026). -/
theorem obligation_optimal_time_ring_ssync_blind_proved :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_ring_ssync_blind
      model_ring_ssync_blind model_ring_ssync_blind_assumptions := by
  intro u w hk hsol
  obtain ⟨-, hadm, hall⟩ := hsol
  have hk2 : 2 ≤ (u.run w.k).robots := hk
  have hk0 : 0 < (u.run w.k).robots := by omega
  have hinj : Function.Injective (w.ring.start (u.run w.k).robots) := hadm
  exact ssync_none_not_gathers axes_ring_ssync_blind rfl rfl w.ring (u.run w.k) hk0
    (not_gathered_of_injective _ hinj hk2) (hall _)

/-- The rule that never moves. -/
def idleRule : UniformRingProgram := ⟨fun _ _ => .stay⟩

/-- An instance of one robot on the ring of three nodes. -/
def oneInst : TeamRingInstance := ⟨⟨3, le_rfl, fun _ _ => 0⟩, 1, le_rfl⟩

open Models in
/-- **Non-vacuity of row 12, in the same model**: the smaller team exists and meets the goal
-- the rule that never moves, run by the team of one robot, solves an admitted instance of
that team (the one-robot team is the only team that gathers in this variant, which is the
content of the row). -/
theorem ring_ssync_blind_goal_met :
    ∃ u : model_ring_ssync_blind.Algo, ∃ w : model_ring_ssync_blind.World,
      model_ring_ssync_blind.teamAt u w = 1 ∧ model_ring_ssync_blind.admits u w ∧
      model_ring_ssync_blind.Solves u w := by
  have hadm : ringAdmits axes_ring_ssync_blind (idleRule.run 1) oneInst.ring :=
    fun a b _ => Subsingleton.elim (α := Fin 1) a b
  exact ⟨idleRule, oneInst, rfl, ⟨rfl, hadm⟩, rfl, idle_one_solves _ _ hadm⟩

/-! ## The sequential scheduler without multiplicity detection

[Navarra2025Oblivious] Theorem III.1: under a fair sequential scheduler, `k ≥ 3` robots
without multiplicity detection never gather on a ring.  The generated rows
`obligation_lb_Navarra2025Oblivious_ring_sequential_0` and
`obligation_optimal_time_ring_sequential` state it **per instance** but dropped the condition that
the start is **not already gathered**; since 5 Nov 2026 the generator excludes gathered starts
from the model of the variant (`Models.startNotGathered`), so the rows are proved as generated
(`obligation_lb_Navarra2025Oblivious_ring_sequential_0_proved`), with a two-robot solver as
the witness of non-vacuity (`ring_sequential_goal_met`).

The adversary activates, in each round, the robot its pointer names (robot `p mod k`), unless
that alone would gather the robots; then it activates a robot on the other node instead and
keeps the pointer.  That case arises only when the pointed robot `q` is alone next to the
node of all the others; by the mirror lemma a robot `j` on the other node computes the same
move and goes onto `q`'s node, so two nodes stay occupied (a third robot stays behind, as
`k ≥ 3`), and in the next round `q` can be activated safely (`seq_unsafe`). -/

section Sequential

variable {n : ℕ} (alg : RingProgram) (hk : 0 < alg.robots)

/-- Activating robot `j` alone does not gather the robots. -/
def seqSafe (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) : Prop :=
  ¬ Gathered (Function.update c j (destAll alg hk c j))

/-- A robot on another node than `q`, if there is one. -/
noncomputable def seqAlt (c : Fin alg.robots → ZMod n) (q : Fin alg.robots) : Fin alg.robots :=
  haveI := Classical.propDecidable (∃ j, c j ≠ c q)
  if h : ∃ j, c j ≠ c q then Classical.choose h else q

/-- The robot the adversary activates, with pointer `p`. -/
noncomputable def seqChoice (c : Fin alg.robots → ZMod n) (p : ℕ) : Fin alg.robots :=
  haveI := Classical.propDecidable (seqSafe alg hk c (ptr alg hk p))
  if seqSafe alg hk c (ptr alg hk p) then ptr alg hk p else seqAlt alg c (ptr alg hk p)

/-- One round of the adversary: the configuration and the pointer. -/
noncomputable def seqStep (st : (Fin alg.robots → ZMod n) × ℕ) :
    (Fin alg.robots → ZMod n) × ℕ :=
  haveI := Classical.propDecidable (seqSafe alg hk st.1 (ptr alg hk st.2))
  (Function.update st.1 (seqChoice alg hk st.1 st.2)
      (destAll alg hk st.1 (seqChoice alg hk st.1 st.2)),
   if seqSafe alg hk st.1 (ptr alg hk st.2) then st.2 + 1 else st.2)

/-- The states of the adversary's execution. -/
noncomputable def seqState (s : Fin alg.robots → ZMod n) : ℕ → (Fin alg.robots → ZMod n) × ℕ
  | 0 => (s, 0)
  | t + 1 => seqStep alg hk (seqState s t)

theorem exists_third {k : ℕ} (hk3 : 3 ≤ k) (q j : Fin k) : ∃ l : Fin k, l ≠ q ∧ l ≠ j := by
  by_contra h
  push_neg at h
  have H : ∀ l : Fin k, l.val = q.val ∨ l.val = j.val := fun l => by
    by_cases h' : l = q
    · left; rw [h']
    · right; rw [h l h']
  have h0 := H ⟨0, by omega⟩
  have h1 := H ⟨1, by omega⟩
  have h2 := H ⟨2, by omega⟩
  simp only at h0 h1 h2
  omega

/-- **The unsafe case.**  If activating `q` alone would gather the robots, the robot
`seqAlt c q` stands elsewhere, goes onto `q`'s node, and a third robot stands elsewhere. -/
theorem seq_unsafe (hk3 : 3 ≤ alg.robots) (c : Fin alg.robots → ZMod n) (hc : ¬ Gathered c)
    (q : Fin alg.robots) (hq : ¬ seqSafe alg hk c q) :
    c (seqAlt alg c q) ≠ c q ∧ destAll alg hk c (seqAlt alg c q) = c q ∧
      ∃ l, l ≠ q ∧ l ≠ seqAlt alg c q ∧ c l ≠ c q := by
  classical
  have hg : Gathered (Function.update c q (destAll alg hk c q)) := not_not.mp hq
  set g := destAll alg hk c q with hgdef
  have hother : ∀ j, j ≠ q → c j = g := by
    intro j hj
    have := hg j q
    rwa [Function.update_of_ne hj, Function.update_self] at this
  have hcq : c q ≠ g := by
    intro h
    apply hc
    have hall : ∀ l, c l = g := fun l => by
      by_cases hl : l = q
      · rw [hl, h]
      · exact hother l hl
    intro i j; rw [hall i, hall j]
  have hex : ∃ j, c j ≠ c q := by
    obtain ⟨l, hl, -⟩ := exists_third hk3 q q
    exact ⟨l, by rw [hother l hl]; exact Ne.symm hcq⟩
  have hjdef : seqAlt alg c q = Classical.choose hex := by
    unfold seqAlt; rw [dif_pos hex]
  set j := seqAlt alg c q with hjset
  have hj : c j ≠ c q := by rw [hjdef]; exact Classical.choose_spec hex
  have hjq : j ≠ q := fun h => hj (by rw [h])
  have hjg : c j = g := hother j hjq
  have hocc : ∀ l, c l = c q ∨ c l = c j := fun l => by
    by_cases hl : l = q
    · exact Or.inl (by rw [hl])
    · exact Or.inr ((hother l hl).trans hjg.symm)
  have horient : orientRule alg hk c j = !orientRule alg hk c q := by
    unfold orientRule
    rcases hocc (r0 alg hk) with h | h
    · rw [h]; simp [hj]
    · rw [h]; simp [Ne.symm hj]
  have hview : view .none c (c j) (orientRule alg hk c j) =
      view .none c (c q) (orientRule alg hk c q) := by
    rw [horient]
    exact (view_none_mirror c (c q) (c j) hocc ⟨q, rfl⟩ ⟨j, rfl⟩ _).symm
  refine ⟨hj, ?_, ?_⟩
  · have hqd : c q + sign (orientRule alg hk c q) *
        (alg.move n (view .none c (c q) (orientRule alg hk c q))).delta = c j := by
      rw [hjg]; rfl
    show c j + sign (orientRule alg hk c j) *
        (alg.move n (view .none c (c j) (orientRule alg hk c j))).delta = c q
    rw [hview, horient, sign_not]
    linear_combination (-1 : ZMod n) * hqd
  · obtain ⟨l, hlq, hlj⟩ := exists_third hk3 q j
    exact ⟨l, hlq, hlj, by rw [hother l hlq]; exact Ne.symm hcq⟩

/-- One round of the adversary keeps the robots apart. -/
theorem seq_step_not_gathered (hk3 : 3 ≤ alg.robots) (c : Fin alg.robots → ZMod n) (p : ℕ)
    (hc : ¬ Gathered c) : ¬ Gathered (seqStep alg hk (c, p)).1 := by
  classical
  by_cases hs : seqSafe alg hk c (ptr alg hk p)
  · have : seqChoice alg hk c p = ptr alg hk p := by unfold seqChoice; rw [if_pos hs]
    show ¬ Gathered (Function.update c (seqChoice alg hk c p) _)
    rw [this]; exact hs
  · have hch : seqChoice alg hk c p = seqAlt alg c (ptr alg hk p) := by
      unfold seqChoice; rw [if_neg hs]
    obtain ⟨hj, hd, l, hlq, hlj, hl⟩ := seq_unsafe alg hk hk3 c hc _ hs
    show ¬ Gathered (Function.update c (seqChoice alg hk c p) _)
    rw [hch]
    intro hg
    have := hg l (ptr alg hk p)
    have hne : ptr alg hk p ≠ seqAlt alg c (ptr alg hk p) := fun h => hj (congrArg c h).symm
    rw [Function.update_of_ne hlj, Function.update_of_ne hne] at this
    exact hl this

/-- After an unsafe round, the pointed robot is safe. -/
theorem seq_safe_after_unsafe (hk3 : 3 ≤ alg.robots) (c : Fin alg.robots → ZMod n) (p : ℕ)
    (hc : ¬ Gathered c) (hs : ¬ seqSafe alg hk c (ptr alg hk p)) :
    seqSafe alg hk (seqStep alg hk (c, p)).1 (ptr alg hk (seqStep alg hk (c, p)).2) := by
  classical
  have hp : (seqStep alg hk (c, p)).2 = p := by
    show (if seqSafe alg hk c (ptr alg hk p) then p + 1 else p) = p
    rw [if_neg hs]
  rw [hp]
  have hch : seqChoice alg hk c p = seqAlt alg c (ptr alg hk p) := by
    unfold seqChoice; rw [if_neg hs]
  obtain ⟨hj, hd, l, hlq, hlj, hl⟩ := seq_unsafe alg hk hk3 c hc _ hs
  set q := ptr alg hk p
  set j := seqAlt alg c q
  have hc' : (seqStep alg hk (c, p)).1 = Function.update c j (c q) := by
    show Function.update c (seqChoice alg hk c p) _ = _
    rw [hch, hd]
  rw [hc']
  intro hg
  have hjq : j ≠ q := fun h => hj (by rw [h])
  have := hg l j
  rw [Function.update_of_ne hlq, Function.update_of_ne hlj, Function.update_of_ne hjq,
    Function.update_self] at this
  exact hl this

theorem seqState_not_gathered (hk3 : 3 ≤ alg.robots) (s : Fin alg.robots → ZMod n)
    (hs : ¬ Gathered s) : ∀ t, ¬ Gathered (seqState alg hk s t).1 := by
  intro t
  induction t with
  | zero => exact hs
  | succ t ih =>
    show ¬ Gathered (seqStep alg hk (seqState alg hk s t)).1
    have : seqState alg hk s t = ((seqState alg hk s t).1, (seqState alg hk s t).2) := rfl
    rw [this]
    exact seq_step_not_gathered alg hk hk3 _ _ ih

/-- The robot the adversary activates in round `t`. -/
noncomputable def seqAct (s : Fin alg.robots → ZMod n) (t : ℕ) : Fin alg.robots :=
  seqChoice alg hk (seqState alg hk s t).1 (seqState alg hk s t).2

/-- **The pointer advances within two rounds**, and the robot it names is the one activated
when it advances. -/
theorem seq_pointer_progress (hk3 : 3 ≤ alg.robots) (s : Fin alg.robots → ZMod n)
    (hs : ¬ Gathered s) (t : ℕ) :
    ((seqState alg hk s (t + 1)).2 = (seqState alg hk s t).2 + 1 ∧
      seqAct alg hk s t = ptr alg hk (seqState alg hk s t).2) ∨
    ((seqState alg hk s (t + 1)).2 = (seqState alg hk s t).2 ∧
      (seqState alg hk s (t + 2)).2 = (seqState alg hk s t).2 + 1 ∧
      seqAct alg hk s (t + 1) = ptr alg hk (seqState alg hk s t).2) := by
  classical
  set c := (seqState alg hk s t).1
  set p := (seqState alg hk s t).2
  have hst : seqState alg hk s t = (c, p) := rfl
  have hnext : seqState alg hk s (t + 1) = seqStep alg hk (c, p) := by
    show seqStep alg hk (seqState alg hk s t) = _; rw [hst]
  by_cases hsafe : seqSafe alg hk c (ptr alg hk p)
  · left
    refine ⟨?_, ?_⟩
    · rw [hnext]; show (if seqSafe alg hk c (ptr alg hk p) then p + 1 else p) = p + 1
      rw [if_pos hsafe]
    · show seqChoice alg hk c p = _
      unfold seqChoice; rw [if_pos hsafe]
  · right
    have hc : ¬ Gathered c := seqState_not_gathered alg hk hk3 s hs t
    have hp1 : (seqState alg hk s (t + 1)).2 = p := by
      rw [hnext]; show (if seqSafe alg hk c (ptr alg hk p) then p + 1 else p) = p
      rw [if_neg hsafe]
    have hsafe' := seq_safe_after_unsafe alg hk hk3 c p hc hsafe
    rw [← hnext, hp1] at hsafe'
    refine ⟨hp1, ?_, ?_⟩
    · show (seqStep alg hk (seqState alg hk s (t + 1))).2 = p + 1
      have : seqState alg hk s (t + 1) =
          ((seqState alg hk s (t + 1)).1, (seqState alg hk s (t + 1)).2) := rfl
      rw [this, hp1]
      show (if seqSafe alg hk _ (ptr alg hk p) then p + 1 else p) = p + 1
      rw [if_pos hsafe']
    · show seqChoice alg hk (seqState alg hk s (t + 1)).1 (seqState alg hk s (t + 1)).2 = _
      rw [hp1]
      unfold seqChoice; rw [if_pos hsafe']

theorem seq_pointer_reaches (hk3 : 3 ≤ alg.robots) (s : Fin alg.robots → ZMod n)
    (hs : ¬ Gathered s) (t d : ℕ) :
    ∃ t', t ≤ t' ∧ (seqState alg hk s t').2 = (seqState alg hk s t).2 + d := by
  induction d with
  | zero => exact ⟨t, le_rfl, rfl⟩
  | succ d ih =>
    obtain ⟨t', ht', hp⟩ := ih
    rcases seq_pointer_progress alg hk hk3 s hs t' with ⟨h1, -⟩ | ⟨-, h2, -⟩
    · exact ⟨t' + 1, by omega, by rw [h1, hp]; ring⟩
    · exact ⟨t' + 2, by omega, by rw [h2, hp]; ring⟩

theorem seq_isSequential (hk3 : 3 ≤ alg.robots) (s : Fin alg.robots → ZMod n)
    (hs : ¬ Gathered s) :
    IsSequential (fun t => ({seqAct alg hk s t} : Set (Fin alg.robots))) := by
  refine ⟨fun t => ⟨_, rfl⟩, fun a t => ?_⟩
  obtain ⟨t', ht', hp⟩ := seq_pointer_reaches alg hk hk3 s hs t
    ((alg.robots - 1) * (seqState alg hk s t).2 + a.val)
  have hkp : (alg.robots - 1) * (seqState alg hk s t).2 + (seqState alg hk s t).2 =
      alg.robots * (seqState alg hk s t).2 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ alg.robots)]
  have hm : ptr alg hk (seqState alg hk s t').2 = a := by
    apply Fin.ext
    show (seqState alg hk s t').2 % alg.robots = a.val
    rw [hp, show (seqState alg hk s t).2 + ((alg.robots - 1) * (seqState alg hk s t).2 + a.val)
        = alg.robots * (seqState alg hk s t).2 + a.val by rw [← hkp]; ring]
    simp [Nat.mod_eq_of_lt a.isLt]
  rcases seq_pointer_progress alg hk hk3 s hs t' with ⟨-, h1⟩ | ⟨-, -, h2⟩
  · refine ⟨t', ht', ?_⟩
    show a ∈ ({seqAct alg hk s t'} : Set (Fin alg.robots))
    rw [h1, hm]; rfl
  · refine ⟨t' + 1, by omega, ?_⟩
    show a ∈ ({seqAct alg hk s (t' + 1)} : Set (Fin alg.robots))
    rw [h2, hm]; rfl

/-- **The adversary's execution** under a sequential variant (any order) without
multiplicity detection. -/
noncomputable def seqExecution (axes : GatherAxes) (hμ : axes.multiplicity = .none)
    (hsch : axes.scheduler = .sequential) (ho : axes.order = .arbitrary) (w : RingInstance)
    (alg : RingProgram) (hk : 0 < alg.robots) (hk3 : 3 ≤ alg.robots)
    (hs : ¬ Gathered (w.start alg.robots)) : Execution axes w alg where
  pos t := (seqState alg hk (w.start alg.robots) t).1
  active t := {seqAct alg hk (w.start alg.robots) t}
  orient t j := orientRule alg hk (seqState alg hk (w.start alg.robots) t).1 j
  start := rfl
  step_active t j hj := by
    rw [Set.mem_singleton_iff] at hj
    show (seqStep alg hk (seqState alg hk (w.start alg.robots) t)).1 j = _
    subst hj
    unfold seqAct
    show Function.update _ _ _ _ = _
    rw [Function.update_self, hμ]
    rfl
  step_idle t j hj := by
    rw [Set.mem_singleton_iff] at hj
    show (seqStep alg hk (seqState alg hk (w.start alg.robots) t)).1 j = _
    unfold seqAct at hj
    show Function.update _ _ _ _ = _
    rw [Function.update_of_ne hj]
  sched := by
    rw [hsch, ho]
    exact seq_isSequential alg hk hk3 _ hs

end Sequential

/-- **[Navarra2025Oblivious] Theorem III.1, in the engine**: no program of `k ≥ 3` robots
without multiplicity detection gathers, under a fair sequential scheduler, from any start that
is not already gathered. -/
theorem ring_sequential_not_ringSolves (alg : RingProgram) (w : RingInstance)
    (hk3 : 3 ≤ alg.robots) (hs : ¬ Gathered (w.start alg.robots)) :
    ¬ ringSolves Models.axes_ring_sequential alg w := by
  rintro ⟨-, hall⟩
  have hk : 0 < alg.robots := by omega
  exact not_gathers_of_forall (seqState_not_gathered alg hk hk3 _ hs)
    (hall (seqExecution Models.axes_ring_sequential rfl rfl rfl w alg hk hk3 hs))

/-- **[Navarra2025Oblivious] Theorem III.1, over the generated model of `ring-sequential`**:
no rule run by a team of `k ≥ 3` robots gathers from an instance of the model (its start is
not gathered, `Models.startNotGathered`). -/
theorem ring_sequential_not_solves (u : Models.model_ring_sequential.Algo)
    (w : Models.model_ring_sequential.World)
    (hk3 : 3 ≤ Models.model_ring_sequential.teamAt u w) :
    ¬ Models.model_ring_sequential.Solves u w :=
  fun ⟨⟨_, hsol⟩, hs⟩ => ring_sequential_not_ringSolves (u.run w.k) w.ring hk3 hs hsol

/-- The program of `k` robots that never move. -/
def idleK (k : ℕ) : RingProgram where
  robots := k
  move _ _ := .stay

theorem idleK_pos {axes : GatherAxes} {w : RingInstance} {k : ℕ}
    (e : Execution axes w (idleK k)) : ∀ t, e.pos t = e.pos 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    by_cases ha : j ∈ e.active t
    · rw [e.step_active t j ha, ← ih]
      simp [dest, idleK, Move.delta]
    · rw [e.step_idle t j ha, ih]

/-- **Rows `obligation_lb_Navarra2025Oblivious_ring_sequential_0` and
`obligation_optimal_time_ring_sequential`, PROVED over the generated model, as generated**
([Navarra2025Oblivious] Theorem III.1).  The model of `ring-sequential` excludes the starts
that are already gathered (`Models.startNotGathered`, the source exclusion of the generator,
5 Nov 2026): a program meets the goal only on a start that is not gathered, and there no
program of `k ≥ 3` robots gathers (`ring_sequential_not_solves`). -/
theorem obligation_lb_Navarra2025Oblivious_ring_sequential_0_proved :
    Claims.gathering_oblivious_graphs.obligation_lb_Navarra2025Oblivious_ring_sequential_0
      Models.model_ring_sequential Models.model_ring_sequential_assumptions :=
  fun u w hk => ring_sequential_not_solves u w hk

/-- Row 11: the same proposition as row 10. -/
theorem obligation_optimal_time_ring_sequential_proved :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_ring_sequential
      Models.model_ring_sequential Models.model_ring_sequential_assumptions :=
  fun u w hk => ring_sequential_not_solves u w hk

/-! ### Non-vacuity of rows 10 and 11: two robots gather under the sequential scheduler

The one-robot program is no longer a witness (a start of one robot is gathered, so it is
excluded).  The witness is a team of **two**: on the ring of three nodes, every robot that
sees an occupied neighbour moves onto it.  The scheduler activates one robot per round, so
after the first round the robots are gathered, and a gathered robot sees no occupied
neighbour and stays. -/

/-- The program of two robots: move onto an occupied neighbour, if any. -/
abbrev pairProg : RingProgram where
  robots := 2
  move _ v := if v 1 ≠ 0 then .fwd else if v (-1) ≠ 0 then .bwd else .stay

/-- The ring of three nodes, the team of two on the nodes `0` and `1`. -/
abbrev pairInst : RingInstance := ⟨3, le_rfl, fun _ j => if j.val = 0 then 0 else 1⟩

theorem pair_dest_start (o : Bool) (a : Fin 2) :
    dest .none pairProg (pairInst.start 2) o a = pairInst.start 2 (1 - a) := by
  revert o a; decide

theorem pair_dest_gathered (x : ZMod 3) (o : Bool) (a : Fin 2) :
    dest .none pairProg (n := 3) (fun _ => x) o a = x := by
  revert x o a; decide

/-- **The two-robot program gathers from the start `pairInst`, under the sequential
scheduler without multiplicity detection.** -/
theorem pair_ringSolves : ringSolves Models.axes_ring_sequential pairProg pairInst := by
  have hadm : ringAdmits Models.axes_ring_sequential pairProg pairInst := trivial
  refine ⟨hadm, fun e => ?_⟩
  obtain ⟨a, ha⟩ := e.sched.1 0
  have h0 : e.pos 0 = pairInst.start 2 := e.start
  have h1 : ∀ j, e.pos 1 j = pairInst.start 2 (1 - a) := by
    intro j
    by_cases hj : j = a
    · subst hj
      rw [e.step_active 0 j (by rw [ha]; rfl), h0]
      exact pair_dest_start _ _
    · have hj' : j ∉ e.active 0 := by rw [ha]; exact hj
      rw [e.step_idle 0 j hj', h0]
      have : j = 1 - a := by
        have key : ∀ j a : Fin 2, j ≠ a → j = 1 - a := by decide
        exact key j a hj
      rw [this]
  refine ⟨1, pairInst.start 2 (1 - a), fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact h1
  | succ t _ ih =>
    intro j
    by_cases hj : j ∈ e.active t
    · rw [e.step_active t j hj]
      have hc : e.pos t = fun _ => pairInst.start 2 (1 - a) := funext ih
      rw [hc]
      exact pair_dest_gathered _ _ _
    · rw [e.step_idle t j hj]; exact ih j

/-- The rule of `pairProg`: move onto an occupied neighbour, if any. -/
def pairRule : UniformRingProgram := uniformOf pairProg

/-- The instance: the ring of three nodes, the team of two on the nodes `0` and `1`. -/
def pairInstT : TeamRingInstance := ⟨pairInst, 2, by decide⟩

/-- **The rule gathers the team of two from `pairInstT`, in the generated model.** -/
theorem pair_solves :
    Models.model_ring_sequential.admits pairRule pairInstT ∧
      Models.model_ring_sequential.Solves pairRule pairInstT := by
  have hng : Models.startNotGathered pairRule pairInstT := by
    intro h; exact absurd (h (0 : Fin 2) (1 : Fin 2)) (by decide)
  have hadm : ringAdmits Models.axes_ring_sequential pairProg pairInst := trivial
  exact ⟨⟨⟨rfl, hadm⟩, hng⟩, ⟨rfl, pair_ringSolves⟩, hng⟩

/-- **Non-vacuity of rows 10 and 11, in the same model**: a rule (one program for every
team) meets the goal on an admitted instance of the team of two -- the team below the bound
`k ≥ 3` -- which is not gathered. -/
theorem ring_sequential_goal_met :
    ∃ u : Models.model_ring_sequential.Algo, ∃ w : Models.model_ring_sequential.World,
      Models.model_ring_sequential.teamAt u w = 2 ∧
      Models.model_ring_sequential.admits u w ∧ Models.model_ring_sequential.Solves u w :=
  ⟨pairRule, pairInstT, rfl, pair_solves⟩

/-! ### The classes of the impossibilities are inhabited (6 Nov 2026)

With the team in the instance, the per-instance rows 10-12 are about the admitted instances
whose team is in the class (`3 ≤ k`, `2 ≤ k`).  Those instances exist: the team of three on
three distinct nodes of the ring of three nodes is admitted in `ring-sequential` (its start is
not gathered), and the team of two on two nodes is admitted in `ring-ssync-blind` (dispersed). -/

/-- The ring of three nodes, robot `j` of every team on node `j`. -/
def spreadRing : RingInstance := ⟨3, le_rfl, fun _ j => (j.val : ZMod 3)⟩

theorem ring_sequential_class_inhabited :
    ∃ w : Models.model_ring_sequential.World, ∀ u : Models.model_ring_sequential.Algo,
      Models.model_ring_sequential.admits u w ∧ 3 ≤ Models.model_ring_sequential.teamAt u w := by
  refine ⟨⟨spreadRing, 3, by decide⟩, fun u => ⟨⟨⟨rfl, trivial⟩, ?_⟩, le_rfl⟩⟩
  intro h
  exact absurd (h (0 : Fin 3) (1 : Fin 3)) (by decide)

theorem ring_ssync_blind_class_inhabited :
    ∃ w : Models.model_ring_ssync_blind.World, ∀ u : Models.model_ring_ssync_blind.Algo,
      Models.model_ring_ssync_blind.admits u w ∧ 2 ≤ Models.model_ring_ssync_blind.teamAt u w :=
  have hinj : Function.Injective (spreadRing.start 2) := by decide
  ⟨⟨spreadRing, 2, by decide⟩, fun _ => ⟨⟨rfl, hinj⟩, le_rfl⟩⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Proofs
