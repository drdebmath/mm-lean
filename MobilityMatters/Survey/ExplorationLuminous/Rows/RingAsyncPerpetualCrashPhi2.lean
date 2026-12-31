module

public import MobilityMatters.Papers.Nagahama2023RingPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncPerpetualCrashPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncPerpetualCrashPhi2
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-!
# Row `_0` of the variant "Rings, ASYNC, perpetual, up to `f` crashes, `φ ≥ 2`" of `exploration-luminous`, over the generated model (hub task #699)

The generated model `model_ring_async_perpetual_crash_phi2` is `assemblePhi2F 1`
(`Assemble/LuminousRingAsyncCrash.lean`, audit #247): the model of [Nagahama2023Ring] with
`φ = 2` (views of radius two, no chirality, the light the only memory, no knowledge of `n`, a
designated start), its ASYNC executions, and at most one crash (`CrashAsyncExec`: a crashed
robot keeps its node and colour, stays visible, executes no phase from its crash on; fairness
only for the robots that never crash).

**The algorithm** ([Ooshita2024Crash] Theorem 11, p.12:12, at `f = 1`): `f + 1 = 2` groups of
two robots, each running the fault-free algorithm (Algorithm 1 of [Nagahama2023Ring], two robots,
colours `W`, `G`) with colours tagged by the group, `(g, c)`, four colours in all (`algCrash`).
A robot reads its group from its colour and applies Algorithm 1 to the robots of its own group
(`tagged`, `filterView`); every group starts in `G W` on the nodes `0, 1`.

**The proof.**  One crash leaves a group with no crashed robot (`exists_safe_group`).  The
robots of that group, read at the instants at which one of them executes a phase
(`Nat.nth (Act e g)`; between two such instants the group's state does not change, `Z_const`),
form a fault-free ASYNC execution of Algorithm 1 (`sub`: the views of the group are the views of
the projected configuration, `view2_proj`, `newPos2_tagged`; fairness and the non-empty
activation come from the fairness of its robots).  Theorem 1 of [Nagahama2023Ring] under ASYNC
(`theorem1_async`, every `n ≥ 5`) gives that every node is visited infinitely often by that
group, whose robots never crash.

| source | Lean name | status |
|---|---|---|
| [Ooshita2024Crash] Theorem 11 at `f = 1`, `φ = 2`: `2f + 2 = 4` robots, `4` colours, every ring `n ≥ 5`, ASYNC, at most one crash | `obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0` (via `algCrash_solves`) | PROVED |

**Declared deviations of audit #247 that the proof relies on:** the model is rebased on the
paper model `Assemble.LuminousRingAsyncCrash.assemblePhi2F 1`; the row is restated on the
source's range `n ≥ 5` (Theorem 11; `ClaimOn`, CHANGED_BY_DESIGN); the goal is the live-robot
goal of [Ooshita2025Colors] Definition 1 (`ExploresPerpLiveA`), stronger than Definition 1 of
[Ooshita2024Crash], and it is the goal proved.  The colour count `4 = 2 (f + 1)` is that of the
group-tagged construction of Theorem 11 with the two colours of Algorithm 1.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsRingAsyncPerpetualCrashPhi2

set_option linter.unusedSectionVars false

open MobilityMatters.Formalization
open MobilityMatters.Papers.Ooshita2022Ring (Config occ Move Orient asyncConf asyncStage mirrorAct
  Colour)
open MobilityMatters.Papers.Nagahama2023Ring
open MobilityMatters.Assemble.LuminousRingAsyncCrash
open MobilityMatters.Assemble.LuminousRingPhi2 (RingAlgo2)
open MobilityMatters.Survey.ExplorationLuminous.Models

/-! ## A. Groups and tagged colours -/

/-- The group of a robot, or of a colour: `0` for `0, 1`, `1` for `2, 3`. -/
def grp (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩

/-- The robot of group `g` with index `j` in its group. -/
def emb (g j : Fin 2) : Fin 4 := ⟨2 * g.val + j.val, by omega⟩

/-- The index of a robot in its group. -/
def idx (i : Fin 4) : Fin 2 := ⟨i.val % 2, by omega⟩

/-- The paper's colours, numbered. -/
def code : Colour → Fin 2
  | .W => 0
  | .G => 1

/-- The colour `(g, c)`: colour `c` of Algorithm 1 tagged with group `g`. -/
def tag (g : Fin 2) (c : Colour) : Fin 4 := ⟨2 * g.val + (code c).val, by omega⟩

/-- The colour of Algorithm 1 in a tagged colour. -/
def base (c : Fin 4) : Colour := if c.val % 2 = 0 then .W else .G

@[simp] lemma grp_tag (g : Fin 2) (c : Colour) : grp (tag g c) = g := by
  cases c <;> fin_cases g <;> rfl

@[simp] lemma base_tag (g : Fin 2) (c : Colour) : base (tag g c) = c := by
  cases c <;> fin_cases g <;> rfl

lemma tag_base (x : Fin 4) : tag (grp x) (base x) = x := by
  fin_cases x <;> rfl

@[simp] lemma grp_emb (g j : Fin 2) : grp (emb g j) = g := by
  fin_cases g <;> fin_cases j <;> rfl

lemma emb_grp_idx (i : Fin 4) : emb (grp i) (idx i) = i := by
  fin_cases i <;> rfl

/-- The view of a robot restricted to the robots of group `g`, colours untagged. -/
def filterView (g : Fin 2) (v : View2 (Fin 4)) : View2 Colour :=
  ⟨(v.l2.filter (fun a => grp a = g)).map base, (v.l1.filter (fun a => grp a = g)).map base,
    (v.own.filter (fun a => grp a = g)).map base, (v.r1.filter (fun a => grp a = g)).map base,
    (v.r2.filter (fun a => grp a = g)).map base, base v.colour⟩

lemma filterView_rev (g : Fin 2) (v : View2 (Fin 4)) :
    filterView g v.rev = (filterView g v).rev := rfl

/-- **The tagged algorithm**: a robot of group `g` (read from its colour) runs `A` on the
robots of its own group and keeps the tag `g`. -/
def tagged (A : Algo2 Colour) : Algo2 (Fin 4) := fun v =>
  (A (filterView (grp v.colour) v)).map (fun a => (tag (grp v.colour) a.1, a.2))

lemma tagged_wellDefined {A : Algo2 Colour} (hA : WellDefined2 A) : WellDefined2 (tagged A) := by
  intro v
  have hc : v.rev.colour = v.colour := rfl
  simp only [tagged, hc, filterView_rev]
  rw [hA, Option.map_map, Option.map_map]
  rfl

/-! ## B. The group seen alone -/

variable {G : Type} [CommRing G] [DecidableEq G]

/-- The robots of group `g`, colours untagged. -/
def proj (g : Fin 2) (c : Config G (Fin 4) 4) : Config G Colour 2 :=
  fun j => ((c (emb g j)).1, base (c (emb g j)).2)

/-- Every robot carries the tag of its group. -/
def Inv (c : Config G (Fin 4) 4) : Prop := ∀ i, grp (c i).2 = grp i

/-- A node and untagged colour, tagged with group `g`. -/
def lift (g : Fin 2) (p : G × Colour) : G × Fin 4 := (p.1, tag g p.2)

/-- A node and tagged colour, untagged. -/
def unlift (p : G × Fin 4) : G × Colour := (p.1, base p.2)

@[simp] lemma unlift_lift (g : Fin 2) (p : G × Colour) : unlift (lift g p) = p := by
  simp [unlift, lift]

omit [CommRing G] in
lemma occ_term {c : Config G (Fin 4) 4} (hc : Inv c) (g : Fin 2) (x : G) (i : Fin 4) :
    ((if (c i).1 = x then ({(c i).2} : Multiset (Fin 4)) else 0).filter
      (fun a => grp a = g)).map base =
      if grp i = g then (if (c i).1 = x then ({base (c i).2} : Multiset Colour) else 0) else 0 := by
  rw [← hc i]
  split_ifs <;> simp_all [Multiset.filter_singleton]

omit [CommRing G] in
lemma occ_proj {c : Config G (Fin 4) 4} (hc : Inv c) (g : Fin 2) (x : G) :
    occ (proj g c) x = ((occ c x).filter (fun a => grp a = g)).map base := by
  simp only [occ, proj, Fin.sum_univ_four, Fin.sum_univ_two, Multiset.filter_add,
    Multiset.map_add, occ_term hc]
  have e0 : grp 0 = 0 := rfl
  have e1 : grp 1 = 0 := rfl
  have e2 : grp 2 = 1 := rfl
  have e3 : grp 3 = 1 := rfl
  have m00 : emb 0 0 = 0 := rfl
  have m01 : emb 0 1 = 1 := rfl
  have m10 : emb 1 0 = 2 := rfl
  have m11 : emb 1 1 = 3 := rfl
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases g <;> simp [e0, e1, e2, e3, m00, m01, m10, m11, h10, h10.symm]

lemma view2_proj {c : Config G (Fin 4) 4} (hc : Inv c) (g j : Fin 2) (o : Orient) :
    view2 (proj g c) j o = filterView g (view2 c (emb g j) o) := by
  simp only [view2, filterView, occ_proj hc]
  rfl

lemma tagged_view {A : Algo2 Colour} {c : Config G (Fin 4) 4} (hc : Inv c) (g j : Fin 2)
    (o : Orient) :
    tagged A (view2 c (emb g j) o) = (A (view2 (proj g c) j o)).map (fun a => (tag g a.1, a.2)) := by
  have hg : grp (view2 c (emb g j) o).colour = g := by
    show grp (c (emb g j)).2 = g
    rw [hc, grp_emb]
  simp only [tagged, hg, view2_proj hc]

lemma conf_eq_lift {c : Config G (Fin 4) 4} (hc : Inv c) (g j : Fin 2) :
    c (emb g j) = lift g (proj g c j) := by
  have h := tag_base (c (emb g j)).2
  rw [hc, grp_emb] at h
  simp [lift, proj, h]

lemma newPos2_tagged {A : Algo2 Colour} {c : Config G (Fin 4) 4} (hc : Inv c) (g j : Fin 2)
    (s : ℤ) : newPos2 (tagged A) c (emb g j) s = lift g (newPos2 A (proj g c) j s) := by
  unfold newPos2 act2
  rw [tagged_view hc, tagged_view hc]
  rcases h1 : A (view2 (proj g c) j .fwd) with _ | ⟨col, mv⟩
  · rcases h2 : A (view2 (proj g c) j .bwd) with _ | ⟨col2, mv2⟩
    · simp [conf_eq_lift hc]
    · simp [lift, proj]
  · simp [lift, proj]

lemma grp_newPos2 {A : Algo2 Colour} {c : Config G (Fin 4) 4} (hc : Inv c) (i : Fin 4) (s : ℤ) :
    grp (newPos2 (tagged A) c i s).2 = grp i := by
  rw [← emb_grp_idx i, newPos2_tagged hc]
  simp [lift]

/-! ## C. The algorithm -/

/-- **Theorem 11 of [Ooshita2024Crash] at `f = 1` with Algorithm 1 of [Nagahama2023Ring]**:
two groups of two robots, colours `(g, c)` for the group `g` and the colour `c ∈ {W, G}` of
Algorithm 1; every group starts in `G W` on the nodes `0, 1`. -/
def startC (n : ℕ) : Config (ZMod n) (Fin 4) 4 := fun i => lift (grp i) (E1 (0 : ZMod n) 0 (idx i))

def algCrash : RingAlgo2 where
  colours := 4
  robots := 4
  robots_pos := by norm_num
  rule := tagged algorithm1
  well := tagged_wellDefined algorithm1_wellDefined
  start := startC

lemma inv_start (n : ℕ) : Inv (startC n) := by
  intro i
  simp [startC, lift]

lemma proj_start (n : ℕ) (g : Fin 2) : proj g (startC n) = E1 (0 : ZMod n) 0 := by
  funext j
  have h1 : grp (emb g j) = g := grp_emb g j
  have h2 : idx (emb g j) = j := by fin_cases g <;> fin_cases j <;> rfl
  simp [proj, startC, lift, h1, h2]

/-! ## D. The crash-free group is a fault-free ASYNC execution -/

section exec

variable {n : ℕ}
  (e : CrashAsyncExec (G := ZMod n) (newPos2 (tagged algorithm1)) (startC n) 1)

lemma stage_le (t : ℕ) (i : Fin 4) : e.stage t i ≤ 2 := by
  induction t with
  | zero => simp [e.stage_start]
  | succ t _ =>
    rw [e.step_stage, asyncStage]
    have := e.phases_le t i
    split_ifs <;> omega

/-- The invariant: every robot, and every plan in use, carries its group's tag. -/
lemma inv_all (t : ℕ) : Inv (e.conf t) ∧ ∀ i, e.stage t i ≠ 0 → grp (e.plan t i).2 = grp i := by
  induction t with
  | zero =>
    refine ⟨by rw [e.start]; exact inv_start n, fun i h => absurd (e.stage_start i) h⟩
  | succ t ih =>
    obtain ⟨hc, hp⟩ := ih
    have hplan : ∀ i, (e.stage t i = 0 ∧ 1 ≤ e.phases t i) ∨ e.stage t i ≠ 0 →
        grp (e.plan (t + 1) i).2 = grp i := by
      intro i hi
      rw [e.step_plan]
      split_ifs with h
      · exact grp_newPos2 hc i _
      · exact hp i (by tauto)
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [e.step_conf, asyncConf]
      have hle := e.phases_le t i
      split_ifs with h1 h2 <;> first | exact hplan i (by omega) | exact hc i
    · apply hplan i
      rw [e.step_stage, asyncStage] at hi
      by_cases h0 : e.stage t i = 0
      · left; refine ⟨h0, ?_⟩
        by_contra h1
        apply hi
        split_ifs <;> omega
      · right; exact h0

variable (g : Fin 2)

/-- Some robot of group `g` executes a phase at instant `t`. -/
def Act (t : ℕ) : Prop := ∃ j, 1 ≤ e.phases t (emb g j)

instance (t : ℕ) : Decidable (Act e g t) := by unfold Act; infer_instance


/-- The state of group `g` at instant `t`. -/
def Z (t : ℕ) : Fin 2 → (ZMod n × Fin 4) × ℕ × (ZMod n × Fin 4) :=
  fun j => (e.conf t (emb g j), e.stage t (emb g j), e.plan t (emb g j))

lemma Z_succ_of_not {t : ℕ} (h : ¬ Act e g t) : Z e g (t + 1) = Z e g t := by
  funext j
  have h0 : e.phases t (emb g j) = 0 := by
    by_contra h1
    exact h ⟨j, by omega⟩
  have hs := stage_le e t (emb g j)
  simp only [Z, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [e.step_conf, asyncConf, h0, Nat.add_zero, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [e.step_stage, asyncStage, h0, Nat.add_zero, ite_eq_right (by omega)]
  · rw [e.step_plan, h0, ite_eq_right (by omega)]

lemma Z_const (t : ℕ) : ∀ d, (∀ s, t ≤ s → s < t + d → ¬ Act e g s) →
    Z e g (t + d) = Z e g t := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, Z_succ_of_not e g (h _ (by omega) (by omega)),
      ih (fun s h1 h2 => h s h1 (by omega))]

variable {e g}

lemma act_inf (hg : ∀ j, emb g j ∉ e.crashed) : (Set.ofPred (Act e g)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨t', ht', -, hp⟩ := e.fair (emb g 0) (hg 0) (b + 1)
  have := hb (show t' ∈ Set.ofPred (Act e g) from ⟨0, hp⟩)
  omega

variable (hinf : (Set.ofPred (Act e g)).Infinite)
include hinf

lemma Z_count (t : ℕ) : Z e g t = Z e g (Nat.nth (Act e g) (Nat.count (Act e g) t)) := by
  have hle : t ≤ Nat.nth (Act e g) (Nat.count (Act e g) t) := Nat.le_nth_count hinf t
  have hu : Nat.count (Act e g) (Nat.nth (Act e g) (Nat.count (Act e g) t)) =
      Nat.count (Act e g) t := Nat.count_nth_of_infinite hinf _
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Z_const e g t d]
  intro s h1 h2 hs
  have := Nat.count_strict_mono hs (show s < Nat.nth (Act e g) (Nat.count (Act e g) t) by omega)
  have := Nat.count_monotone (Act e g) h1
  omega

lemma Z_zero : Z e g (Nat.nth (Act e g) 0) = Z e g 0 := by
  rw [Z_count hinf 0, Nat.count_zero]

lemma Z_nth_succ (m : ℕ) :
    Z e g (Nat.nth (Act e g) (m + 1)) = Z e g (Nat.nth (Act e g) m + 1) := by
  rw [Z_count hinf (Nat.nth (Act e g) m + 1), Nat.count_succ, Nat.count_nth_of_infinite hinf,
    ite_eq_left (Nat.nth_mem_of_infinite hinf m)]

omit hinf in
lemma Z_parts {a b : ℕ} (h : Z e g a = Z e g b) (j : Fin 2) :
    e.conf a (emb g j) = e.conf b (emb g j) ∧ e.stage a (emb g j) = e.stage b (emb g j) ∧
      e.plan a (emb g j) = e.plan b (emb g j) := by
  have := congrFun h j
  simpa only [Z, Prod.mk.injEq] using this

variable (hg : ∀ j, emb g j ∉ e.crashed)
include hg

/-- **The crash-free group, read at the instants at which it acts**, is a fault-free ASYNC
execution of Algorithm 1 from `G W` on the nodes `0, 1`. -/
noncomputable def sub : AExec algorithm1 (E1 (0 : ZMod n) 0) where
  conf m := proj g (e.conf (Nat.nth (Act e g) m))
  stage m j := e.stage (Nat.nth (Act e g) m) (emb g j)
  plan m j := unlift (e.plan (Nat.nth (Act e g) m) (emb g j))
  phases m j := e.phases (Nat.nth (Act e g) m) (emb g j)
  dir m j := e.dir (Nat.nth (Act e g) m) (emb g j)
  start := by
    funext j
    obtain ⟨hc, -, -⟩ := Z_parts (Z_zero hinf) j
    rw [← proj_start n g]
    simp only [proj, hc]
    rw [e.start]
  stage_start j := by
    obtain ⟨-, hs, -⟩ := Z_parts (Z_zero hinf) j
    rw [hs, e.stage_start]
  phases_le m j := e.phases_le _ _
  step_plan m j := by
    obtain ⟨-, -, hp⟩ := Z_parts (Z_nth_succ hinf m) j
    rw [hp, e.step_plan, asyncPlan2]
    split_ifs
    · rw [newPos2_tagged (inv_all e _).1, unlift_lift]
    · rfl
  step_conf m j := by
    obtain ⟨hc, -, hp⟩ := Z_parts (Z_nth_succ hinf m) j
    simp only [proj, unlift]
    rw [hc, hp, e.step_conf]
    simp only [asyncConf]
    split_ifs <;> rfl
  step_stage m j := by
    obtain ⟨-, hs, -⟩ := Z_parts (Z_nth_succ hinf m) j
    rw [hs, e.step_stage]
  dir_range m j := e.dir_range _ _
  nonempty m := Nat.nth_mem_of_infinite hinf m
  fair j m := by
    obtain ⟨t', ht', hs0, hp1⟩ := e.fair (emb g j) (hg j) (Nat.nth (Act e g) m)
    have ha : Act e g t' := ⟨j, hp1⟩
    refine ⟨Nat.count (Act e g) t', ?_, ?_⟩
    · have := Nat.count_monotone (Act e g) ht'
      rwa [Nat.count_nth_of_infinite hinf] at this
    · rw [Nat.nth_count ha]
      exact ⟨hs0, hp1⟩

end exec

/-- One crash leaves a group without a crashed robot. -/
lemma exists_safe_group {n : ℕ}
    (e : CrashAsyncExec (G := ZMod n) (newPos2 (tagged algorithm1)) (startC n) 1) :
    ∃ g, ∀ j, emb g j ∉ e.crashed := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, h0⟩ := hcon 0
  obtain ⟨j1, h1⟩ := hcon 1
  have hne : emb 0 j0 ≠ emb 1 j1 := by
    intro h
    have := congrArg grp h
    simp at this
  have hsub : ({emb 0 j0, emb 1 j1} : Finset (Fin 4)) ⊆ e.crashed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  have := e.budget
  omega

/-- **The tagged algorithm explores every ring `C_n`, `n ≥ 5`, perpetually under ASYNC when at
most one robot crashes**, every node being visited infinitely often by a robot that has not
crashed. -/
theorem algCrash_solves {n : ℕ} (hn : 5 ≤ n) : SolvesPerpPhi2Crash 1 algCrash n := by
  intro e
  change CrashAsyncExec (G := ZMod n) (newPos2 (tagged algorithm1)) (startC n) 1 at e
  obtain ⟨g, hg⟩ := exists_safe_group e
  have hinf := act_inf hg
  intro x t
  obtain ⟨m, hm, j, hx⟩ := theorem1_async hn 0 (sub hinf hg) x t
  exact ⟨Nat.nth (Act e g) m, le_trans hm ((Nat.nth_strictMono hinf).id_le m), emb g j,
    Or.inl (hg j), hx⟩

/-! ## E. The row -/

/-- **[Ooshita2024Crash] Theorem 11 at `f = 1`, `φ = 2`: four robots and four colours explore
every ring `C_n`, `n ≥ 5`, perpetually under ASYNC with at most one crash — PROVED over the
generated model.** -/
theorem obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0 :
    Claims.exploration_luminous.obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0
      model_ring_async_perpetual_crash_phi2 model_ring_async_perpetual_crash_phi2_assumptions :=
  ⟨algCrash, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨⟨5, by norm_num⟩, trivial, le_rfl⟩, fun w _ hw => algCrash_solves hw⟩

end MobilityMatters.Survey.ExplorationLuminous.RowsRingAsyncPerpetualCrashPhi2
