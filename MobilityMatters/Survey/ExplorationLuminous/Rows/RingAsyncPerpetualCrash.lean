module

public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncPerpetualCrash
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncPerpetualCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncPerpetualCrash

@[expose] public section

/-!
# The row of `ring_async_perpetual_crash` (exploration-luminous), over the generated model

The generated model is `model_ring_async_perpetual_crash = Assemble.LuminousRingAsyncCrash.assembleAsyncF 1`
(audit #247): the paper's ring model with `φ = 1`, ASYNC executions with at most one crash, every ring
`C_n` with `n ≥ 3`, an algorithm with a designated start (towers allowed), and the goal that every node
is visited infinitely often **by a robot that has not crashed** (`ExploresPerpLiveA`).

## The proof ([Ooshita2024Crash] Theorem 11 at `f = 1`, p. 12:12)

The paper converts the fault-free algorithm `A` of [Ooshita2022Ring] (three robots, two colours, `n ≥ 3`;
the paper's [19]) into `A′`: colours `{0, 1} × Col_A` (four colours), six robots in two groups; robot
`r_{3g+i}` starts with colour `(g, c_i)` on node `w_i`, and every group runs `A` on the colours of its own
group.  At most one robot crashes, so one group has no crashed robot and runs `A` correctly.

In Lean (`crashAlg`): `A` is `algorithm3` from `WWG` (`sA 0 0 0 1`); a colour of `Fin 4` is a pair
(group, colour of `A`) through `tagE`; a robot of `Fin 6` is a pair (group, robot of `A`) through `robE`;
the rule `tagAlgo` keeps, in each multiset of the view, the colours of the robot's own group (`projV`),
applies `A` and tags the new colour with the group.  For a group `g` without a crashed robot:

* the group tag of every robot never changes (`inv_all`), so the view a robot of `g` filters is exactly
  its view in the configuration of group `g` alone (`projV_view`), and its move is the move of `A`
  (`newPos_rob`);
* listing the instants at which some robot of `g` executes a phase (`tauG`; between two of them group
  `g` is frozen, `freezeN`) gives a fault-free fair ASYNC execution of `algorithm3` from `WWG`
  (`projExec`); fairness comes from the crash execution's fairness for robots that never crash;
* Theorem 13 of [Ooshita2022Ring] under ASYNC (`theorem13_async`, `n ≥ 4`; `theorem13_async_three`,
  `n = 3`) makes that group visit every node infinitely often, and its robots never crash.

| source | Lean name | status |
|---|---|---|
| [Ooshita2024Crash] Thm 11, `φ = 1`, `f = 1`: 6 robots, 4 colours, ASYNC, `n ≥ 3` | `obligation_Ooshita2024Crash_ring_async_perpetual_crash_0` | PROVED |
| the algorithm `A′` of the proof | `crashAlg` | DEFINED |
| `A′` solves every admitted ring with at most one crash | `crash_solves` | PROVED |
| a group without a crash runs `A` as a fault-free ASYNC execution | `projExec` | DEFINED |

Declared deviations of audit #247 the proof relies on, both in the direction of the claim:
the goal is the live-robot goal of [Ooshita2025Colors] Def. 1, **stronger** than [Ooshita2024Crash]
Def. 1 (it is met because the explorers belong to the group without a crash); the start is designated
by the algorithm and may have towers (finding LR-start), as in the paper's construction, where the two
groups start on the same nodes `w_1, w_2, w_3`.
-/

noncomputable section

namespace MobilityMatters.Survey.ExplorationLuminous.RowsRingAsyncPerpetualCrash

open MobilityMatters.Formalization
open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Assemble.LuminousRingAsyncCrash
open MobilityMatters.Survey.ExplorationLuminous.Models

/-! ## Robots and colours as pairs (group, member) -/

/-- Robot `r` is member `r % 3` of group `r / 3`. -/
def robTo (r : Fin 6) : Fin 2 × Fin 3 :=
  (⟨r.val / 3, by have := r.isLt; omega⟩, ⟨r.val % 3, by omega⟩)

/-- Member `j` of group `g` is robot `3g + j`. -/
def robOf (p : Fin 2 × Fin 3) : Fin 6 :=
  ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

theorem robOf_robTo : ∀ r : Fin 6, robOf (robTo r) = r := by decide

theorem robTo_robOf (p : Fin 2 × Fin 3) : robTo (robOf p) = p := by
  obtain ⟨a, b⟩ := p
  revert a b
  decide

/-- Robots as (group, member). -/
def robE : Fin 6 ≃ Fin 2 × Fin 3 where
  toFun := robTo
  invFun := robOf
  left_inv := robOf_robTo
  right_inv := robTo_robOf

/-- Colour `i` is colour `W` (`i` even) or `G` (`i` odd) of group `i / 2`. -/
def tagTo (i : Fin 4) : Fin 2 × Colour :=
  (⟨i.val / 2, by have := i.isLt; omega⟩, if i.val % 2 = 0 then Colour.W else Colour.G)

/-- Colour `c` of group `g` is `2g` (`W`) or `2g + 1` (`G`). -/
def tagOf (p : Fin 2 × Colour) : Fin 4 :=
  ⟨2 * p.1.val + (if p.2 = Colour.W then 0 else 1), by have := p.1.isLt; split <;> omega⟩

theorem tagOf_tagTo : ∀ i : Fin 4, tagOf (tagTo i) = i := by decide

theorem tagTo_tagOf (p : Fin 2 × Colour) : tagTo (tagOf p) = p := by
  obtain ⟨a, c⟩ := p
  cases c <;> revert a <;> decide

/-- Colours as (group, colour of `algorithm3`). -/
def tagE : Fin 4 ≃ Fin 2 × Colour where
  toFun := tagTo
  invFun := tagOf
  left_inv := tagOf_tagTo
  right_inv := tagTo_tagOf

/-- Member `j` of group `g`. -/
def rob (g : Fin 2) (j : Fin 3) : Fin 6 := robE.symm (g, j)

@[simp] theorem robE_rob (g : Fin 2) (j : Fin 3) : robE (rob g j) = (g, j) := by
  simp [rob]

/-! ## Filtering a view to one group, and the tagged rule -/

/-- The colours of group `g` in a multiset, untagged. -/
def projM (g : Fin 2) (m : Multiset (Fin 4)) : Multiset Colour :=
  (m.filter (fun c => (tagE c).1 = g)).map (fun c => (tagE c).2)

/-- `projM g` is additive. -/
def projHom (g : Fin 2) : Multiset (Fin 4) →+ Multiset Colour where
  toFun := projM g
  map_zero' := by simp [projM]
  map_add' a b := by simp [projM, Multiset.filter_add, Multiset.map_add]

theorem projM_ite (g : Fin 2) (P : Prop) [Decidable P] (a : Fin 4) :
    projM g (if P then ({a} : Multiset (Fin 4)) else 0) =
      if P ∧ (tagE a).1 = g then ({(tagE a).2} : Multiset Colour) else 0 := by
  by_cases hP : P <;> by_cases hg : (tagE a).1 = g <;>
    simp [projM, hP, hg, Multiset.filter_singleton]

/-- The view restricted to group `g`. -/
def projV (g : Fin 2) (v : View (Fin 4)) : View Colour :=
  ⟨projM g v.left, projM g v.own, projM g v.right, (tagE v.colour).2⟩

/-- **The rule of `A′`**: apply `A` to the colours of the robot's own group, keep the group. -/
def tagAlgo (A : Algo Colour) (v : View (Fin 4)) : Option (Fin 4 × Move) :=
  (A (projV (tagE v.colour).1 v)).map (fun a => (tagE.symm ((tagE v.colour).1, a.1), a.2))

theorem tagAlgo_well {A : Algo Colour} (hA : WellDefined A) : WellDefined (tagAlgo A) := by
  intro v
  obtain ⟨l, o, r, c⟩ := v
  have h1 : projV (tagE c).1 (View.rev ⟨l, o, r, c⟩) = (projV (tagE c).1 ⟨l, o, r, c⟩).rev := rfl
  show (A (projV (tagE c).1 (View.rev ⟨l, o, r, c⟩))).map
      (fun a => (tagE.symm ((tagE c).1, a.1), a.2)) =
    ((A (projV (tagE c).1 ⟨l, o, r, c⟩)).map
      (fun a => (tagE.symm ((tagE c).1, a.1), a.2))).map mirrorAct
  rw [h1, hA (projV (tagE c).1 ⟨l, o, r, c⟩)]
  cases A (projV (tagE c).1 ⟨l, o, r, c⟩) <;> rfl

/-! ## One group of a configuration -/

section Group

variable {G : Type} [CommRing G] [DecidableEq G]

/-- Node and untagged colour. -/
def projR (p : G × Fin 4) : G × Colour := (p.1, (tagE p.2).2)

/-- Node and colour tagged with group `g`. -/
def unprojR (g : Fin 2) (p : G × Colour) : G × Fin 4 := (p.1, tagE.symm (g, p.2))

omit [CommRing G] [DecidableEq G] in
theorem unprojR_projR (g : Fin 2) (p : G × Fin 4) (h : (tagE p.2).1 = g) :
    unprojR g (projR p) = p := by
  obtain ⟨x, col⟩ := p
  change (tagE col).1 = g at h
  subst h
  simp [unprojR, projR]

/-- The configuration of group `g` alone. -/
def projConf (g : Fin 2) (c : Config G (Fin 4) 6) : Config G Colour 3 :=
  fun j => projR (c (rob g j))

/-- Every robot carries the tag of its group. -/
abbrev TagInv (c : Config G (Fin 4) 6) : Prop := ∀ r, (tagE (c r).2).1 = (robE r).1

variable {c : Config G (Fin 4) 6}

omit [CommRing G] in
theorem projM_occ (hc : TagInv c) (g : Fin 2) (x : G) :
    projM g (occ c x) = occ (projConf g c) x := by
  have hsum := map_sum (projHom g)
    (fun r => if (c r).1 = x then ({(c r).2} : Multiset (Fin 4)) else 0) Finset.univ
  calc projM g (occ c x)
      = ∑ r, projM g (if (c r).1 = x then ({(c r).2} : Multiset (Fin 4)) else 0) := hsum
    _ = ∑ r, (if (c r).1 = x ∧ (robE r).1 = g then ({(tagE (c r).2).2} : Multiset Colour)
          else 0) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [projM_ite, hc r]
    _ = ∑ p : Fin 2 × Fin 3, (if (c (robE.symm p)).1 = x ∧ p.1 = g then
          ({(tagE (c (robE.symm p)).2).2} : Multiset Colour) else 0) :=
        Fintype.sum_equiv robE _ _ (fun r => by simp only [Equiv.symm_apply_apply])
    _ = ∑ a : Fin 2, ∑ b : Fin 3, (if (c (robE.symm (a, b))).1 = x ∧ a = g then
          ({(tagE (c (robE.symm (a, b))).2).2} : Multiset Colour) else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ b : Fin 3, (if (c (robE.symm (g, b))).1 = x ∧ g = g then
          ({(tagE (c (robE.symm (g, b))).2).2} : Multiset Colour) else 0) :=
        Fintype.sum_eq_single g (fun a ha =>
          Finset.sum_eq_zero (fun b _ => by simp [ha]))
    _ = occ (projConf g c) x := by
        unfold occ
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases h : (c (robE.symm (g, b))).1 = x <;> simp [h, projConf, projR, rob]

theorem projV_view (hc : TagInv c) (g : Fin 2) (j : Fin 3) (o : Orient) :
    projV g (view c (rob g j) o) = view (projConf g c) j o := by
  simp only [projV, view, projM_occ hc]
  rfl

variable {A : Algo Colour}

theorem tag_view (hc : TagInv c) (g : Fin 2) (j : Fin 3) (o : Orient) :
    tagAlgo A (view c (rob g j) o) =
      (A (view (projConf g c) j o)).map (fun a => (tagE.symm (g, a.1), a.2)) := by
  have hg : (tagE (c (rob g j)).2).1 = g := by rw [hc (rob g j)]; simp
  unfold tagAlgo
  rw [show (view c (rob g j) o).colour = (c (rob g j)).2 from rfl, hg, projV_view hc]

/-- **A robot of group `g` moves as `A` moves it in the configuration of group `g`.** -/
theorem newPos_rob (hc : TagInv c) (g : Fin 2) (j : Fin 3) (d : ℤ) :
    newPos (tagAlgo A) c (rob g j) d = unprojR g (newPos A (projConf g c) j d) := by
  unfold newPos act
  rw [tag_view hc g j .fwd, tag_view hc g j .bwd]
  rcases h1 : A (view (projConf g c) j .fwd) with _ | ⟨col, mv⟩
  · rcases h2 : A (view (projConf g c) j .bwd) with _ | ⟨col, mv⟩
    · show c (rob g j) = unprojR g (projConf g c j)
      exact (unprojR_projR g _ (by rw [hc (rob g j)]; simp)).symm
    · rfl
  · rfl

theorem newPos_tag (hc : TagInv c) (r : Fin 6) (d : ℤ) :
    (tagE (newPos (tagAlgo A) c r d).2).1 = (robE r).1 := by
  have h := newPos_rob (A := A) hc (robE r).1 (robE r).2 d
  rw [show rob (robE r).1 (robE r).2 = r by simp [rob]] at h
  rw [h]
  simp [unprojR]

end Group

/-! ## The algorithm `A′` -/

/-- The start of `A′`: member `j` of group `g` on the node of robot `j` of `WWG`, with its colour
tagged `g` (the two groups start on the same three nodes, as in the paper). -/
def startC (n : ℕ) : Config (ZMod n) (Fin 4) 6 := fun r =>
  ((sA (0 : ZMod n) 0 0 1 (robE r).2).1,
    tagE.symm ((robE r).1, (sA (0 : ZMod n) 0 0 1 (robE r).2).2))

/-- **The algorithm `A′` of [Ooshita2024Crash] Theorem 11 at `f = 1`**: six robots, four colours. -/
def crashAlg : RingAlgo where
  colours := 4
  robots := 6
  robots_pos := by norm_num
  rule := tagAlgo algorithm3
  well := tagAlgo_well algorithm3_wellDefined
  start := startC

/-- The ASYNC executions of `A′` with at most one crash on `C_n`. -/
abbrev CExec (n : ℕ) :=
  CrashAsyncExec (G := ZMod n) (Col := Fin 4) (k := 6) (newPos (tagAlgo algorithm3)) (startC n) 1

section Exec

variable {n : ℕ} (e : CExec n)

theorem stage_le (t : ℕ) (r : Fin 6) : e.stage t r ≤ 2 := by
  cases t with
  | zero => rw [e.stage_start]; omega
  | succ t =>
    have := e.phases_le t r
    rw [e.step_stage]
    unfold asyncStage
    split_ifs <;> omega

/-- A robot that executes no phase keeps its node, colour, stage and plan. -/
theorem freeze1 (t : ℕ) (r : Fin 6) (h : e.phases t r = 0) :
    e.conf (t + 1) r = e.conf t r ∧ e.stage (t + 1) r = e.stage t r ∧
      e.plan (t + 1) r = e.plan t r := by
  have hs := stage_le e t r
  refine ⟨?_, ?_, ?_⟩
  · rw [e.step_conf t r, h]
    unfold asyncConf
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [e.step_stage t r, h]
    unfold asyncStage
    split_ifs <;> omega
  · rw [e.step_plan t r]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The group tags never change**; a plan computed at a Look carries the robot's tag. -/
theorem inv_all (t : ℕ) :
    TagInv (e.conf t) ∧ ∀ r, 1 ≤ e.stage t r → (tagE (e.plan t r).2).1 = (robE r).1 := by
  induction t with
  | zero =>
    refine ⟨fun r => ?_, fun r hr => ?_⟩
    · rw [e.start]
      simp [startC]
    · rw [e.stage_start] at hr
      omega
  | succ t ih =>
    obtain ⟨hc, hp⟩ := ih
    have hplan : ∀ r, (e.stage t r = 0 ∧ 1 ≤ e.phases t r) ∨ 1 ≤ e.stage t r →
        (tagE (e.plan (t + 1) r).2).1 = (robE r).1 := by
      intro r hr
      rw [e.step_plan t r]
      split_ifs with h
      · exact newPos_tag hc r _
      · rcases hr with hr | hr
        · exact absurd hr h
        · exact hp r hr
    refine ⟨fun r => ?_, fun r hr => hplan r ?_⟩
    · have h2 : (e.conf (t + 1) r).2 =
          if e.stage t r ≤ 1 ∧ 2 ≤ e.stage t r + e.phases t r then (e.plan (t + 1) r).2
          else (e.conf t r).2 := by
        rw [e.step_conf t r]; rfl
      rw [h2]
      split_ifs with h
      · exact hplan r (by omega)
      · exact hc r
    · rw [e.step_stage t r] at hr
      unfold asyncStage at hr
      split_ifs at hr <;> omega

/-- At most one robot crashes, so some group has no crashed robot. -/
theorem exists_good : ∃ g : Fin 2, ∀ j, rob g j ∉ e.crashed := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  obtain ⟨j0, h0⟩ := h 0
  obtain ⟨j1, h1⟩ := h 1
  have heq := Finset.card_le_one.mp e.budget _ h0 _ h1
  have h2 := congrArg (fun r => (robE r).1) heq
  simp at h2

variable (g : Fin 2)

/-- Some robot of group `g` executes a phase at instant `t`. -/
abbrev GAct (t : ℕ) : Prop := ∃ j : Fin 3, 1 ≤ e.phases t (rob g j)

theorem zero_of_not (t : ℕ) (h : ¬ GAct e g t) (j : Fin 3) : e.phases t (rob g j) = 0 := by
  by_contra hc
  exact h ⟨j, by omega⟩

theorem freezeN (a : ℕ) : ∀ d : ℕ, (∀ i < d, ∀ j, e.phases (a + i) (rob g j) = 0) →
    ∀ j, e.conf (a + d) (rob g j) = e.conf a (rob g j) ∧
      e.stage (a + d) (rob g j) = e.stage a (rob g j) ∧
      e.plan (a + d) (rob g j) = e.plan a (rob g j) := by
  intro d
  induction d with
  | zero => intro _ j; exact ⟨rfl, rfl, rfl⟩
  | succ d ih =>
    intro h j
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi j' => h i (by omega) j') j
    obtain ⟨f1, f2, f3⟩ := freeze1 e (a + d) (rob g j) (h d (by omega) j)
    exact ⟨f1.trans h1, f2.trans h2, f3.trans h3⟩

theorem hexOf (hg : ∀ j, rob g j ∉ e.crashed) (t : ℕ) : ∃ t', t ≤ t' ∧ GAct e g t' := by
  obtain ⟨t', ht', -, h1⟩ := e.fair (rob g 0) (hg 0) t
  exact ⟨t', ht', 0, h1⟩

variable (hex : ∀ t, ∃ t', t ≤ t' ∧ GAct e g t')

/-- The first instant `≥ t` at which group `g` acts. -/
def nextAct (t : ℕ) : ℕ := Nat.find (hex t)

/-- The instants at which group `g` acts, in order. -/
def tauG : ℕ → ℕ
  | 0 => nextAct e g hex 0
  | s + 1 => nextAct e g hex (tauG s + 1)

theorem nextAct_ge (t : ℕ) : t ≤ nextAct e g hex t := (Nat.find_spec (hex t)).1

theorem nextAct_act (t : ℕ) : GAct e g (nextAct e g hex t) := (Nat.find_spec (hex t)).2

theorem nextAct_le (t t' : ℕ) (h1 : t ≤ t') (h2 : GAct e g t') : nextAct e g hex t ≤ t' :=
  Nat.find_min' (hex t) ⟨h1, h2⟩

theorem tauG_zero : tauG e g hex 0 = nextAct e g hex 0 := rfl

theorem tauG_succ (s : ℕ) : tauG e g hex (s + 1) = nextAct e g hex (tauG e g hex s + 1) := rfl

theorem tauG_act (s : ℕ) : GAct e g (tauG e g hex s) := by
  cases s <;> exact nextAct_act e g hex _

theorem tauG_lt (s : ℕ) : tauG e g hex s < tauG e g hex (s + 1) := by
  rw [tauG_succ]
  have := nextAct_ge e g hex (tauG e g hex s + 1)
  omega

theorem tauG_mono : StrictMono (tauG e g hex) := strictMono_nat_of_lt_succ (tauG_lt e g hex)

theorem le_tauG (s : ℕ) : s ≤ tauG e g hex s := by
  induction s with
  | zero => omega
  | succ s ih => have := tauG_lt e g hex s; omega

theorem gapG (s t : ℕ) (h1 : tauG e g hex s < t) (h2 : t < tauG e g hex (s + 1)) :
    ¬ GAct e g t := by
  intro ha
  have := nextAct_le e g hex (tauG e g hex s + 1) t (by omega) ha
  rw [tauG_succ] at h2
  omega

theorem gap0 (t : ℕ) (h : t < tauG e g hex 0) : ¬ GAct e g t := by
  intro ha
  have := nextAct_le e g hex 0 t (Nat.zero_le _) ha
  rw [tauG_zero] at h
  omega

theorem tauG_surj (t : ℕ) (ht : GAct e g t) : ∃ s, tauG e g hex s = t := by
  have hex' : ∃ s, t < tauG e g hex (s + 1) :=
    ⟨t, by have := le_tauG e g hex (t + 1); omega⟩
  obtain ⟨s0, hs0, hmin⟩ : ∃ s0, t < tauG e g hex (s0 + 1) ∧
      ∀ s1 < s0, ¬ t < tauG e g hex (s1 + 1) :=
    ⟨Nat.find hex', Nat.find_spec hex', fun s1 h => Nat.find_min hex' h⟩
  have hle : tauG e g hex s0 ≤ t := by
    cases s0 with
    | zero =>
      by_contra hc
      exact gap0 e g hex t (by omega) ht
    | succ s1 =>
      have := hmin s1 (by omega)
      omega
  refine ⟨s0, ?_⟩
  by_contra hne
  exact gapG e g hex s0 t (by omega) hs0 ht

theorem at_zero (j : Fin 3) :
    e.conf (tauG e g hex 0) (rob g j) = e.conf 0 (rob g j) ∧
      e.stage (tauG e g hex 0) (rob g j) = e.stage 0 (rob g j) ∧
      e.plan (tauG e g hex 0) (rob g j) = e.plan 0 (rob g j) := by
  have h := freezeN e g 0 (tauG e g hex 0)
    (fun i hi j' => zero_of_not e g _ (gap0 e g hex _ (by omega)) j') j
  rw [Nat.zero_add] at h
  exact h

theorem at_succ (s : ℕ) (j : Fin 3) :
    e.conf (tauG e g hex (s + 1)) (rob g j) = e.conf (tauG e g hex s + 1) (rob g j) ∧
      e.stage (tauG e g hex (s + 1)) (rob g j) = e.stage (tauG e g hex s + 1) (rob g j) ∧
      e.plan (tauG e g hex (s + 1)) (rob g j) = e.plan (tauG e g hex s + 1) (rob g j) := by
  obtain ⟨d, hd⟩ : ∃ d, tauG e g hex (s + 1) = tauG e g hex s + 1 + d :=
    ⟨tauG e g hex (s + 1) - (tauG e g hex s + 1), by have := tauG_lt e g hex s; omega⟩
  have h := freezeN e g (tauG e g hex s + 1) d
    (fun i hi j' => zero_of_not e g _ (gapG e g hex s _ (by omega) (by omega)) j') j
  rw [hd]
  exact h

end Exec

/-- **Group `g`, on the instants at which it acts, is a fault-free fair ASYNC execution of
`algorithm3` from `WWG`** (when no robot of `g` crashes). -/
def projExec {n : ℕ} (e : CExec n) (g : Fin 2) (hg : ∀ j, rob g j ∉ e.crashed)
    (hex : ∀ t, ∃ t', t ≤ t' ∧ GAct e g t') :
    AsyncExecution algorithm3 (sA (0 : ZMod n) 0 0 1) where
  conf := fun s => projConf g (e.conf (tauG e g hex s))
  stage := fun s j => e.stage (tauG e g hex s) (rob g j)
  plan := fun s j => projR (e.plan (tauG e g hex s) (rob g j))
  phases := fun s j => e.phases (tauG e g hex s) (rob g j)
  dir := fun s j => e.dir (tauG e g hex s) (rob g j)
  start := by
    funext j
    show projR (e.conf (tauG e g hex 0) (rob g j)) = sA (0 : ZMod n) 0 0 1 j
    rw [(at_zero e g hex j).1, e.start]
    simp [startC, projR]
  stage_start := fun j => by
    show e.stage (tauG e g hex 0) (rob g j) = 0
    rw [(at_zero e g hex j).2.1, e.stage_start]
  phases_le := fun s j => e.phases_le _ _
  step_plan := by
    intro s j
    show projR (e.plan (tauG e g hex (s + 1)) (rob g j)) =
      asyncPlan algorithm3 (projConf g (e.conf (tauG e g hex s))) j
        (e.dir (tauG e g hex s) (rob g j)) (e.stage (tauG e g hex s) (rob g j))
        (e.phases (tauG e g hex s) (rob g j)) (projR (e.plan (tauG e g hex s) (rob g j)))
    rw [(at_succ e g hex s j).2.2, e.step_plan (tauG e g hex s) (rob g j)]
    unfold asyncPlan
    split_ifs
    · rw [newPos_rob (inv_all e (tauG e g hex s)).1]
      simp [unprojR, projR]
    · rfl
  step_conf := by
    intro s j
    show projR (e.conf (tauG e g hex (s + 1)) (rob g j)) =
      asyncConf (projConf g (e.conf (tauG e g hex s))) j (e.stage (tauG e g hex s) (rob g j))
        (e.phases (tauG e g hex s) (rob g j)) (projR (e.plan (tauG e g hex (s + 1)) (rob g j)))
    rw [(at_succ e g hex s j).1, (at_succ e g hex s j).2.2,
      e.step_conf (tauG e g hex s) (rob g j)]
    unfold asyncConf
    split_ifs <;> rfl
  step_stage := by
    intro s j
    show e.stage (tauG e g hex (s + 1)) (rob g j) =
      asyncStage (e.stage (tauG e g hex s) (rob g j)) (e.phases (tauG e g hex s) (rob g j))
    rw [(at_succ e g hex s j).2.1, e.step_stage (tauG e g hex s) (rob g j)]
  dir_range := fun s j => e.dir_range _ _
  nonempty := fun s => tauG_act e g hex s
  fair := by
    intro j s
    obtain ⟨t', ht', h0, h1⟩ := e.fair (rob g j) (hg j) (tauG e g hex s)
    obtain ⟨s', hs'⟩ := tauG_surj e g hex t' ⟨j, h1⟩
    refine ⟨s', ?_, ?_⟩
    · by_contra hlt
      have := tauG_mono e g hex (Nat.lt_of_not_le hlt)
      omega
    · show e.stage (tauG e g hex s') (rob g j) = 0 ∧ 1 ≤ e.phases (tauG e g hex s') (rob g j)
      rw [hs']
      exact ⟨h0, h1⟩

/-- **`A′` explores every ring `C_n`, `n ≥ 3`, perpetually under ASYNC with at most one crash**,
every node being visited infinitely often by a robot that has not crashed. -/
theorem crash_solves {n : ℕ} (hn : 3 ≤ n) : SolvesPerpAsyncCrash 1 crashAlg n := by
  intro e
  obtain ⟨g, hg⟩ := exists_good e
  have hsol : SolvesASYNC algorithm3 (sA (0 : ZMod n) 0 0 1) ExploresPerpetuallyA := by
    rcases Nat.lt_or_ge n 4 with h | h
    · obtain rfl : n = 3 := by omega
      exact theorem13_async_three
    · exact theorem13_async h 0
  intro x t
  obtain ⟨s', hs', j, hj⟩ := hsol (projExec e g hg (hexOf e g hg)) x t
  exact ⟨tauG e g (hexOf e g hg) s', le_trans hs' (le_tauG e g (hexOf e g hg) s'),
    rob g j, Or.inl (hg j), hj⟩

theorem final_solves : ∀ w : model_ring_async_perpetual_crash.World,
    model_ring_async_perpetual_crash.admits crashAlg w →
      model_ring_async_perpetual_crash.Solves crashAlg w := by
  rintro ⟨n, hn⟩ -
  exact crash_solves hn

/-- **[Ooshita2024Crash] Theorem 11 at `f = 1`, `φ = 1`** (p. 12:12): six robots with four colours
explore every ring `C_n`, `n ≥ 3`, perpetually under ASYNC when at most one robot crashes. -/
theorem obligation_Ooshita2024Crash_ring_async_perpetual_crash_0 :
    Claims.exploration_luminous.obligation_Ooshita2024Crash_ring_async_perpetual_crash_0
      model_ring_async_perpetual_crash model_ring_async_perpetual_crash_assumptions := by
  unfold Claims.exploration_luminous.obligation_Ooshita2024Crash_ring_async_perpetual_crash_0 Claim
  exact ⟨crashAlg, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨(⟨3, le_refl 3⟩ : {n : ℕ // 3 ≤ n}), trivial⟩, final_solves⟩

end MobilityMatters.Survey.ExplorationLuminous.RowsRingAsyncPerpetualCrash

end
