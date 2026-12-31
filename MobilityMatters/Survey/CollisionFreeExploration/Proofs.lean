module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoPresencePath
public import MobilityMatters.Survey.CollisionFreeExploration.Models.AnonymousNoBound
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresence
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebbles
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebblesBipartite
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoRadius1
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.Labelled
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresence
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoRadius1
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.AnonymousNoBound

@[expose] public section

/-!
# Proofs of the obligations of the family `collision-free-exploration`

The obligations are the ones of `Claims.collision_free_exploration`, stated over the models of
`Survey/CollisionFreeExploration/Models.lean` (assembler `Assemble/CollisionFree.lean`).

* **Two agents sensing presence, no pebbles** (`two-presence`): no algorithm explores
  ([Das2025Collisionfree], Section 1.2).  On the path of three nodes, with the agents woken
  together on its two ends, the two agents see the same thing in every round as long as they
  stay on the ends, so they act alike: they never visit the middle node, or both step on it in
  the same round (`twoPresence_question`).
* **Two agents, vision of radius 1** (`two-radius-1`): no algorithm explores
  ([Bhagat2025Deterministic], Section 4).  On the star with three leaves, an agent alone on a
  leaf sees the same view in every round; it either stops there, waits there for ever, or
  steps on the centre after a fixed number of rounds that depends only on its leaf.  Of the
  three leaves two behave alike: two waiters never visit the centre, and the adversary wakes two
  movers so that they step on the centre in the same round (`twoRadius1_question`).
* **Anonymous graphs, nothing known** (`anonymous-no-bound`): no algorithm explores
  ([Bhagat2025Deterministic], Section 4) -- see `anonymousNoBound_question`.

The path of three nodes (`p3`, `p3Inst`, `tpInst`, `p3_bipartite`), the generic fact
`pebbles_zero` and the two-presence obstruction `tp_not_solves` are in the lemma file
`Lemmas/TwoPresencePath.lean` (namespace `TwoPresencePath`), shared with the bipartite rows.

Each impossibility comes with a **non-vacuity witness**: an algorithm of the same model that
solves an admitted instance (`*_solvable`), so the impossibility is not an artefact of a model
in which nothing can be solved.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Proofs

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoPresencePath

-- The path of three nodes and the two-presence obstruction live in the lemma file
-- `Lemmas/TwoPresencePath.lean`; the instance `tpInst` is re-exported for the files that open
-- this namespace (`TeamShapes.lean`).
export MobilityMatters.Survey.CollisionFreeExploration.TwoPresencePath (tpInst)

/-! ## Generic facts -/

/-- Once every agent has stopped, nothing changes. -/
theorem run_const_of_stopped (axes : CFAxes) (alg : CFAlgo) (w : CFInstance) (t : ℕ)
    (h : ∀ i, (run axes alg w t i).stopped = true) :
    ∀ s, ∀ i, run axes alg w (t + s) i = run axes alg w t i :=
  fun s i => run_add_of_stopped axes alg w t i (h i) s

/-! ## The path of three nodes

The path `p3`, its instances `p3Inst`, `tpInst` and the obstruction `tp_not_solves` are in
`Lemmas/TwoPresencePath.lean`. -/

/-- The instances on the path of three nodes are well formed for every two-agent variant on
arbitrary graphs. -/
theorem p3Inst_wf (axes : CFAxes) (hteam : axes.team = .two)
    (htop : axes.topology = .arbitrary) (s : Fin 2 → Fin 3) (hs : s 0 ≠ s 1)
    (wk : Fin 2 → ℕ) (hwk : axes.start = .simultaneous → ∀ i, wk i = 0) :
    WellFormed axes (p3Inst s wk) := by
  refine ⟨p3_portsOk, p3_connected, ?_, ?_, fun _ => le_refl _, hwk, ?_⟩
  · intro a b hab
    change Fin 2 at a b
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hs
    · exact absurd hab.symm hs
    · rfl
  · rw [hteam]; exact ⟨rfl, le_refl _⟩
  · rw [htop]; trivial

/-- **`two-presence` is impossible** ([Das2025Collisionfree], Section 1.2): no algorithm of
two agents sensing presence one edge away, without pebbles, explores every graph without
collisions. -/
theorem twoPresence_question :
    Question model_two_presence Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hsol⟩
  exact tp_not_solves alg.1 alg.2
    (hsol ⟨tpInst, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩ trivial)

/-! ## A solver for an admitted instance under presence: the model is not vacuous -/

/-- The rule: on a node of degree `2`, cross port `1`; elsewhere stop. -/
def degRule : CFAlgo where
  colours := 0
  oracle _ _ := 0
  act _ h := match h.getLast? with
    | some V => if V.deg = 2 then .move 1 else .stop
    | none => .stop

/-- The instance: one agent on an end, the other on the middle node, woken together. -/
abbrev tpEasy : CFInstance := p3Inst ![0, 1] ![0, 0]

/-- The rule solves the instance, in every variant whose run is the one checked below. -/
theorem degRule_solves_of (axes : CFAxes) (hids : axes.nodeIds = .anonymous)
    (hcov : axes.coverage = .team)
    (hrun2 : ∀ i, (run axes degRule tpEasy 2 i).stopped = true)
    (hpos : ∀ t < 3, ∀ i j, i ≠ j → pos axes degRule tpEasy t i ≠ pos axes degRule tpEasy t j)
    (hv : pos axes degRule tpEasy 0 0 = (0 : Fin 3) ∧ pos axes degRule tpEasy 0 1 = (1 : Fin 3) ∧
      pos axes degRule tpEasy 1 1 = (2 : Fin 3)) :
    Solves axes degRule tpEasy := by
  have hconst := run_const_of_stopped axes degRule tpEasy 2 hrun2
  refine ⟨?_, ?_, ?_⟩
  · intro t i j hij
    rcases Nat.lt_or_ge t 3 with ht | ht
    · exact hpos t ht i j hij
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      have := hpos 2 (by omega) i j hij
      unfold pos at this ⊢
      rw [hconst s i, hconst s j]
      exact this
  · unfold Covers
    rw [hcov]
    show ∀ v : Fin 3, ∃ t i, pos axes degRule tpEasy t i = v
    intro v
    fin_cases v
    · exact ⟨0, 0, hv.1⟩
    · exact ⟨0, 1, hv.2.1⟩
    · exact ⟨1, 1, hv.2.2⟩
  · intro i
    exact ⟨2, hrun2 i, fun h => by rw [hids] at h; cases h⟩

/-- `degRule` solves `tpEasy` under `axes_two_presence`. This is the specialisation of
`degRule_solves_of` to the two-presence axes, where `hids` and `hcov` hold by `rfl` and the
stopping, distinctness and initial-position hypotheses hold by `decide`. -/
theorem degRule_solves : Solves axes_two_presence degRule tpEasy :=
  degRule_solves_of _ rfl rfl (by decide) (by decide) (by decide)

/-- **The model of `two-presence` is not vacuous**: an admissible algorithm solves an admitted
instance. -/
theorem twoPresence_solvable :
    ∃ (alg : model_two_presence.Algo) (w : model_two_presence.World),
      model_two_presence.Solves alg w :=
  ⟨⟨degRule, fun _ _ => le_refl _, fun _ => rfl⟩,
    ⟨tpEasy, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩, degRule_solves⟩

/-- The class of instances of the rows R4 and R6 of `two-presence` (hub task 186, reviewed
table `INSTANCE_CLASS`): every wake-up round is `0` ([Das2025Collisionfree] §1.2, p. 3: "even
if the agents wake up at the same time"). -/
def TwoPresenceWake0 (w : model_two_presence.World) : Prop := ∀ i, w.1.wake i = 0

/-- **`two-presence` is impossible on the simultaneous starts**: the path of three nodes with the
agents on its ends, woken together, defeats every algorithm. -/
theorem twoPresence_questionOn :
    QuestionOnT model_two_presence TwoPresenceWake0 Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  QuestionOnT.of_forall fun alg _ _ =>
    ⟨⟨tpInst, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩, ⟨trivial, trivial⟩,
      fun i => by change Fin 2 at i; fin_cases i <;> rfl, tp_not_solves alg.1 alg.2⟩

/-- **The class is met** (non-vacuity of `twoPresence_questionOn`): `degRule` solves the
simultaneous start `tpEasy`. -/
theorem twoPresence_wake0_met : QuestionOnT.Met model_two_presence TwoPresenceWake0 Bound.finite :=
  ⟨⟨degRule, fun _ _ => le_refl _, fun _ => rfl⟩, 0,
    ⟨tpEasy, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩, ⟨trivial, trivial⟩,
    fun i => by change Fin 2 at i; fin_cases i <;> rfl, degRule_solves⟩

/-! ## `two-radius-1`: two agents with vision of radius 1 cannot explore -/

section TwoRadius1

/-- The **star with three leaves**: the centre `0` has the port `p` toward the leaf `p + 1`;
every leaf has the port `0` toward the centre. -/
abbrev k13 : CFGraph where
  n := 4
  deg v := if v.val = 0 then 3 else 1
  nbr v p := if v.val = 0 then (if p = 0 then 1 else if p = 1 then 2 else 3) else 0
  back v _ := if v.val = 0 then 0 else v.val - 1

/-- The ports of the star `k13` are well formed: the back port of a port inverts `nbr`, and
distinct ports from a node lead to distinct neighbours. -/
theorem k13_portsOk : k13.PortsOk := by
  refine ⟨by decide, by decide, ?_⟩
  intro v p q hp hq h
  change Fin 4 at v
  fin_cases v <;> simp [k13] at hp hq h ⊢ <;>
    first | omega | (split_ifs at h <;> omega)

/-- The star `k13` is connected: every pair of its four nodes is joined by a port walk,
through the centre `0` when neither endpoint is the centre. -/
theorem k13_connected : k13.Connected := by
  intro u v
  change Fin 4 at u v
  fin_cases u <;> fin_cases v
  exacts [⟨[], by decide⟩, ⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩,
    ⟨[0], by decide⟩, ⟨[], by decide⟩, ⟨[0, 1], by decide⟩, ⟨[0, 2], by decide⟩,
    ⟨[0], by decide⟩, ⟨[0, 0], by decide⟩, ⟨[], by decide⟩, ⟨[0, 2], by decide⟩,
    ⟨[0], by decide⟩, ⟨[0, 0], by decide⟩, ⟨[0, 1], by decide⟩, ⟨[], by decide⟩]

/-- Two agents on the star with three leaves, told the bound `4`. -/
abbrev starInst (s : Fin 2 → Fin 4) (wk : Fin 2 → ℕ) : CFInstance where
  g := k13
  k := 2
  start := s
  wake := wk
  bound := 4

/-- The star instance `starInst s wk` is well formed for `axes_two_radius_1`, provided the two
starting leaves are distinct (`hs : s 0 ≠ s 1`); the wake-up rounds `wk` are unrestricted. The
instance has team size `2` and bound `4`. -/
theorem starInst_wf (s : Fin 2 → Fin 4) (hs : s 0 ≠ s 1) (wk : Fin 2 → ℕ) :
    WellFormed axes_two_radius_1 (starInst s wk) := by
  refine ⟨k13_portsOk, k13_connected, ?_, ?_, ?_, ?_, trivial⟩
  rotate_left
  · show 2 = 2 ∧ 3 ≤ 4
    exact ⟨rfl, by decide⟩
  · intro _; exact le_refl _
  · intro h; exact absurd h (by decide)
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab hs
  · exact absurd hab.symm hs
  · rfl

/-- What an agent on the leaf `ℓ` sees when no other agent is on its leaf or on the centre. -/
def soloView (ℓ : Fin 4) : View :=
  viewCore .anonymous .radius1 k13 (fun _ => 0) ℓ (fun _ => false) none

/-- The action of an agent alone on the leaf `ℓ`, in the `m`-th round after its wake-up. -/
def solo (alg : CFAlgo) (ℓ : Fin 4) (m : ℕ) : CFAction :=
  alg.act ⟨some 4, none⟩ (List.replicate (m + 1) (soloView ℓ))

/-- An action that keeps an agent on its leaf without stopping it. -/
def Quiet (a : CFAction) : Prop := a = .stay ∨ ∃ p, 1 ≤ p ∧ a = .move p

/-- From a leaf, the agent sees its leaf and the centre only. -/
theorem seen_leaf (ℓ : Fin 4) (hℓ : ℓ ≠ 0) (u : Fin 4) (h : Seen .radius1 k13 ℓ u) :
    u = ℓ ∨ u = 0 := by
  obtain ⟨w, hw, he⟩ := h
  match w, hw, he with
  | [], _, he =>
    left
    simp only [CFGraph.endNode, CFGraph.walkEnd, Option.map_some, Option.some.injEq] at he
    exact he.symm
  | [p], _, he =>
    right
    have hℓ' : ℓ.val ≠ 0 := fun h => hℓ (Fin.ext h)
    by_cases hp : p < k13.deg ℓ
    · simp only [CFGraph.endNode, CFGraph.walkEnd, hp, ite_true, Option.map_some,
        Option.some.injEq] at he
      rw [← he]
      show (if ℓ.val = 0 then _ else (0 : Fin 4)) = 0
      rw [ite_eq_right hℓ']
    · simp only [CFGraph.endNode, CFGraph.walkEnd, hp, ite_false, Option.map_none,
        reduceCtorEq] at he
  | _ :: _ :: _, hw, _ => simp at hw

variable (alg : CFAlgo) (hadm : Admissible axes_two_radius_1 alg)

include hadm in
/-- **The round of a lone agent**: while every agent is on its own leaf with a history of
lone views, an awake agent appends the lone view and takes the lone action. -/
theorem star_succ (s : Fin 2 → Fin 4) (hs0 : s 0 ≠ 0) (hs1 : s 1 ≠ 0) (hs : s 0 ≠ s 1)
    (wk : Fin 2 → ℕ) (t : ℕ)
    (hrun : ∀ x, run axes_two_radius_1 alg (starInst s wk) t x =
      ⟨s x, List.replicate (t - wk x) (soloView (s x)), false, none⟩)
    (x : Fin 2) (hx : wk x ≤ t) :
    run axes_two_radius_1 alg (starInst s wk) (t + 1) x =
      applyAct k13 (s x) none (List.replicate (t - wk x + 1) (soloView (s x)))
        (solo alg (s x) (t - wk x)) := by
  have hst : (run axes_two_radius_1 alg (starInst s wk) t x).stopped = false := by
    rw [hrun x]
  have hpos : pos axes_two_radius_1 alg (starInst s wk) t = s := by
    funext j; unfold pos; rw [hrun j]
  have hview : viewAt axes_two_radius_1 alg (starInst s wk)
      (pos axes_two_radius_1 alg (starInst s wk) t) x
        (run axes_two_radius_1 alg (starInst s wk) t x).entry = soloView (s x) := by
    rw [hrun x]
    unfold viewAt soloView
    rw [hpos, pebbles_zero (axes := axes_two_radius_1) rfl hadm]
    apply viewCore_congr
    intro u hu
    have hx0 : s x ≠ 0 := by
      change Fin 2 at x; fin_cases x
      · exact hs0
      · exact hs1
    unfold occOf
    apply decide_eq_false
    rintro ⟨j, hj, hju⟩
    rcases seen_leaf (s x) hx0 u hu with rfl | rfl
    · apply hs
      change Fin 2 at x j
      fin_cases x <;> fin_cases j
      · exact absurd rfl hj
      · exact hju.symm
      · exact hju
      · exact absurd rfl hj
    · change Fin 2 at j
      fin_cases j
      · exact hs0 hju
      · exact hs1 hju
  have hsucc := run_succ_of_awake axes_two_radius_1 alg (starInst s wk) t x hx hst
  rw [hsucc, hview, hrun x]
  have hrep : List.replicate (t - wk x) (soloView (s x)) ++ [soloView (s x)] =
      List.replicate (t - wk x + 1) (soloView (s x)) := by
    rw [List.replicate_succ']
  rw [hrep]
  rfl

include hadm in
/-- **The joint invariant**: up to round `T`, if no lone action before `T` stops an agent or
moves it to the centre, every agent is on its leaf with a history of lone views. -/
theorem star_joint (s : Fin 2 → Fin 4) (hs0 : s 0 ≠ 0) (hs1 : s 1 ≠ 0) (hs : s 0 ≠ s 1)
    (wk : Fin 2 → ℕ) (T : ℕ) (hq : ∀ x m, wk x + m < T → Quiet (solo alg (s x) m)) :
    ∀ t ≤ T, ∀ x, run axes_two_radius_1 alg (starInst s wk) t x =
      ⟨s x, List.replicate (t - wk x) (soloView (s x)), false, none⟩ := by
  intro t ht
  induction t with
  | zero =>
    intro x
    show (⟨s x, [], false, none⟩ : AState 4) = _
    rw [Nat.zero_sub]; rfl
  | succ t ih =>
    have ih' := ih (by omega)
    intro x
    by_cases hx : t < wk x
    · have hsl := run_succ_of_asleep axes_two_radius_1 alg (starInst s wk) t x hx
      rw [hsl, ih' x]
      congr 2
      omega
    · rw [star_succ alg hadm s hs0 hs1 hs wk t ih' x (by omega)]
      have hsx : s x ≠ 0 := by
        change Fin 2 at x; fin_cases x
        · exact hs0
        · exact hs1
      have hd : k13.deg (s x) = 1 := by
        show (if (s x).val = 0 then 3 else 1) = 1
        rw [ite_eq_right (show ¬ (s x).val = 0 from fun h => hsx (Fin.ext h))]
      rcases hq x (t - wk x) (by omega) with h | ⟨p, hp, h⟩
      · rw [h]; show (⟨s x, _, false, none⟩ : AState 4) = _; congr 2; omega
      · rw [h]
        show (⟨k13.after (s x) (.move p), _, false,
          if p < k13.deg (s x) then some (k13.back (s x) p) else none⟩ : AState 4) = _
        have : k13.after (s x) (.move p) = s x := by
          show (if p < k13.deg (s x) then _ else _) = _
          rw [hd, ite_eq_right (by omega)]
        rw [this, hd, ite_eq_right (by omega)]; congr 2; omega

/-- Every agent's lone behaviour on a leaf: it waits for ever, or its first non-quiet action
is a stop, or a step to the centre. -/
theorem classify (ℓ : Fin 4) :
    (∀ m, Quiet (solo alg ℓ m)) ∨
      (∃ m, (∀ j < m, Quiet (solo alg ℓ j)) ∧ solo alg ℓ m = .stop) ∨
      (∃ m, (∀ j < m, Quiet (solo alg ℓ j)) ∧ solo alg ℓ m = .move 0) := by
  classical
  by_cases h : ∃ m, ¬ Quiet (solo alg ℓ m)
  · right
    have hmin : ∀ j < Nat.find h, Quiet (solo alg ℓ j) := fun j hj =>
      not_not.mp (Nat.find_min h hj)
    have hm := Nat.find_spec h
    cases ha : solo alg ℓ (Nat.find h) with
    | stay => exact absurd (show Quiet (solo alg ℓ (Nat.find h)) from Or.inl ha) hm
    | stop => exact Or.inl ⟨_, hmin, ha⟩
    | move p =>
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact Or.inr ⟨_, hmin, ha⟩
      · exact absurd (show Quiet (solo alg ℓ (Nat.find h)) from Or.inr ⟨p, hp, ha⟩) hm
  · left
    simp only [not_exists, not_not] at h
    exact h

/-- The algorithm fails on some admitted instance. -/
def StarFails : Prop :=
  ∃ w, WellFormed axes_two_radius_1 w ∧ ¬ Solves axes_two_radius_1 alg w

include hadm in
/-- **A stopper fails**: woken first, with the other agent asleep, it stops on its leaf and
never visits the centre. -/
theorem stop_fails (ℓ ℓ' : Fin 4) (h0 : ℓ ≠ 0) (h0' : ℓ' ≠ 0) (hne : ℓ ≠ ℓ') (m : ℕ)
    (hmin : ∀ j < m, Quiet (solo alg ℓ j)) (hstop : solo alg ℓ m = .stop) :
    StarFails alg := by
  refine ⟨starInst ![ℓ, ℓ'] ![0, m + 1], starInst_wf _ hne _, ?_⟩
  rintro ⟨-, hcov, -⟩
  have hj := star_joint alg hadm ![ℓ, ℓ'] h0 h0' hne ![0, m + 1] m (by
    intro x m' hm'
    change Fin 2 at x
    fin_cases x
    · exact hmin m' (by simpa using hm')
    · simp at hm'; omega)
  have h1 := star_succ alg hadm ![ℓ, ℓ'] h0 h0' hne ![0, m + 1] m (hj m le_rfl) 0
    (by simp)
  simp only [Matrix.cons_val_zero, Nat.sub_zero] at h1
  rw [hstop] at h1
  have hstopped : (run axes_two_radius_1 alg (starInst ![ℓ, ℓ'] ![0, m + 1]) (m + 1) 0).stopped
      = true := by rw [h1]; rfl
  have hall : ∀ t, pos axes_two_radius_1 alg (starInst ![ℓ, ℓ'] ![0, m + 1]) t 0 = ℓ := by
    intro t
    unfold pos
    rcases Nat.lt_or_ge t (m + 1) with ht | ht
    · rw [hj t (by omega) 0]; rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [run_add_of_stopped _ _ _ _ 0 hstopped d, h1]; rfl
  obtain ⟨t, ht⟩ := (hcov : ∀ (i : Fin 2) (v : Fin 4), ∃ t,
    pos axes_two_radius_1 alg (starInst ![ℓ, ℓ'] ![0, m + 1]) t i = v) 0 0
  exact h0 ((hall t).symm.trans ht)

include hadm in
/-- **Two waiters fail**: woken together, they stay on their leaves for ever. -/
theorem wait_fails (ℓ ℓ' : Fin 4) (h0 : ℓ ≠ 0) (h0' : ℓ' ≠ 0) (hne : ℓ ≠ ℓ')
    (hw : ∀ m, Quiet (solo alg ℓ m)) (hw' : ∀ m, Quiet (solo alg ℓ' m)) :
    StarFails alg := by
  refine ⟨starInst ![ℓ, ℓ'] ![0, 0], starInst_wf _ hne _, ?_⟩
  rintro ⟨-, hcov, -⟩
  obtain ⟨t, ht⟩ := (hcov : ∀ (i : Fin 2) (v : Fin 4), ∃ t,
    pos axes_two_radius_1 alg (starInst ![ℓ, ℓ'] ![0, 0]) t i = v) 0 0
  have hj := star_joint alg hadm ![ℓ, ℓ'] h0 h0' hne ![0, 0] t (by
    intro x m' _
    change Fin 2 at x
    fin_cases x
    · exact hw m'
    · exact hw' m') t le_rfl 0
  unfold pos at ht
  rw [hj] at ht
  exact h0 ht

include hadm in
/-- **Two movers fail**: the adversary wakes them so that they step on the centre in the same
round. -/
theorem move_fails (ℓ ℓ' : Fin 4) (h0 : ℓ ≠ 0) (h0' : ℓ' ≠ 0) (hne : ℓ ≠ ℓ') (m m' : ℕ)
    (hmin : ∀ j < m, Quiet (solo alg ℓ j)) (hmove : solo alg ℓ m = .move 0)
    (hmin' : ∀ j < m', Quiet (solo alg ℓ' j)) (hmove' : solo alg ℓ' m' = .move 0) :
    StarFails alg := by
  refine ⟨starInst ![ℓ, ℓ'] ![m', m], starInst_wf _ hne _, ?_⟩
  rintro ⟨hnc, -, -⟩
  have hj := star_joint alg hadm ![ℓ, ℓ'] h0 h0' hne ![m', m] (m + m') (by
    intro x j hj
    change Fin 2 at x
    fin_cases x
    · exact hmin j (by simp at hj; omega)
    · exact hmin' j (by simp at hj; omega)) (m + m') le_rfl
  have hA := star_succ alg hadm ![ℓ, ℓ'] h0 h0' hne ![m', m] (m + m') hj 0 (by simp)
  have hB := star_succ alg hadm ![ℓ, ℓ'] h0 h0' hne ![m', m] (m + m') hj 1 (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hA hB
  rw [hmove] at hA
  rw [hmove'] at hB
  apply hnc (m + m' + 1) 0 1 (show (0 : Fin 2) ≠ 1 by decide)
  unfold pos
  rw [hA, hB]
  show k13.after ℓ (.move 0) = k13.after ℓ' (.move 0)
  have hl : ∀ v : Fin 4, v ≠ 0 → k13.after v (.move 0) = 0 := by
    intro v hv
    have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
    show (if 0 < k13.deg v then k13.nbr v 0 else v) = 0
    simp [hv']
  rw [hl ℓ h0, hl ℓ' h0']

include hadm in
/-- **Every algorithm fails on the star with three leaves.** -/
theorem star_fails : StarFails alg := by
  have l1 : (1 : Fin 4) ≠ 0 := by decide
  have l2 : (2 : Fin 4) ≠ 0 := by decide
  have l3 : (3 : Fin 4) ≠ 0 := by decide
  have d12 : (1 : Fin 4) ≠ 2 := by decide
  have d13 : (1 : Fin 4) ≠ 3 := by decide
  have d21 : (2 : Fin 4) ≠ 1 := by decide
  have d23 : (2 : Fin 4) ≠ 3 := by decide
  have d31 : (3 : Fin 4) ≠ 1 := by decide
  rcases classify alg 1 with w1 | ⟨m1, q1, s1⟩ | ⟨m1, q1, v1⟩
  · rcases classify alg 2 with w2 | ⟨m2, q2, s2⟩ | ⟨m2, q2, v2⟩
    · exact wait_fails alg hadm 1 2 l1 l2 d12 w1 w2
    · exact stop_fails alg hadm 2 1 l2 l1 d21 m2 q2 s2
    · rcases classify alg 3 with w3 | ⟨m3, q3, s3⟩ | ⟨m3, q3, v3⟩
      · exact wait_fails alg hadm 1 3 l1 l3 d13 w1 w3
      · exact stop_fails alg hadm 3 1 l3 l1 d31 m3 q3 s3
      · exact move_fails alg hadm 2 3 l2 l3 d23 m2 m3 q2 v2 q3 v3
  · exact stop_fails alg hadm 1 2 l1 l2 d12 m1 q1 s1
  · rcases classify alg 2 with w2 | ⟨m2, q2, s2⟩ | ⟨m2, q2, v2⟩
    · rcases classify alg 3 with w3 | ⟨m3, q3, s3⟩ | ⟨m3, q3, v3⟩
      · exact wait_fails alg hadm 2 3 l2 l3 d23 w2 w3
      · exact stop_fails alg hadm 3 1 l3 l1 d31 m3 q3 s3
      · exact move_fails alg hadm 1 3 l1 l3 d13 m1 m3 q1 v1 q3 v3
    · exact stop_fails alg hadm 2 1 l2 l1 d21 m2 q2 s2
    · exact move_fails alg hadm 1 2 l1 l2 d12 m1 m2 q1 v1 q2 v2

end TwoRadius1

/-- **`two-radius-1` is impossible** ([Bhagat2025Deterministic], Section 4): no algorithm of
two agents with vision of radius 1 explores every graph without collisions, even knowing a
bound on `n`; the star with three leaves defeats every algorithm. -/
theorem twoRadius1_question :
    Question model_two_radius_1 Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hsol⟩
  obtain ⟨w, hw, hn⟩ := star_fails alg.1 alg.2
  exact hn (hsol ⟨w, hw⟩ trivial)

/-! ## A solver for an admitted instance with vision: the models are not vacuous

On the path of three nodes the two ends see different port numbers at the middle node
(radius 1 or 2), and that breaks the symmetry: the agent whose middle port is `1` walks
`2 → 1 → 0 → 1`, the other waits a round and walks `0 → 1 → 2`; the two agents cross the edge
`{0, 1}` in opposite directions in the same round, which is not a collision. -/

/-- The rule of the four-round walk. -/
def planRule : CFAlgo where
  colours := 0
  oracle _ _ := 0
  act _ h :=
    let c := match h.head? with
      | some V => match V.ball [0] with
        | some q => q.1
        | none => 0
      | none => 0
    let r := h.length - 1
    if c = 1 then (if r ≤ 2 then .move 0 else .stop)
    else (if r = 0 then .stay else if r = 1 then .move 0 else if r = 2 then .move 1 else .stop)

/-- `planRule` solves `tpInst` under any `axes` satisfying the stated hypotheses: `hids`
(node ids are anonymous), `hcov` (coverage is `.each`, so every agent must visit every node),
`hrun4` (both agents are stopped by round `4`), `hpos` (the agents are at distinct nodes in
every round `t < 5`), and `hv` (each agent visits every node of the path of three nodes). -/
theorem planRule_solves (axes : CFAxes) (hids : axes.nodeIds = .anonymous)
    (hcov : axes.coverage = .each)
    (hrun4 : ∀ i, (run axes planRule tpInst 4 i).stopped = true)
    (hpos : ∀ t < 5, ∀ i j, i ≠ j → pos axes planRule tpInst t i ≠ pos axes planRule tpInst t j)
    (hv : ∀ (i : Fin 2) (v : Fin 3), ∃ t, pos axes planRule tpInst t i = v) :
    Solves axes planRule tpInst := by
  have hconst := run_const_of_stopped axes planRule tpInst 4 hrun4
  refine ⟨?_, ?_, ?_⟩
  · intro t i j hij
    rcases Nat.lt_or_ge t 4 with ht | ht
    · exact hpos t (by omega) i j hij
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      have := hpos 4 (by omega) i j hij
      unfold pos at this ⊢
      rw [hconst s i, hconst s j]
      exact this
  · unfold Covers; rw [hcov]; exact hv
  · intro i
    exact ⟨4, hrun4 i, fun h => by rw [hids] at h; cases h⟩

/-- The nodes of the two agents of the four-round walk in the rounds `0`--`3`. -/
def planTable (i t : ℕ) : ℕ := (if i = 0 then [0, 0, 1, 2] else [2, 1, 0, 1]).getD t 0

/-- Each agent of the four-round walk visits every node of the path. -/
theorem planRule_visits (axes : CFAxes)
    (h : ∀ t < 4, ∀ i, (pos axes planRule tpInst t i).val = planTable i.val t) :
    ∀ (i : Fin 2) (v : Fin 3), ∃ t, pos axes planRule tpInst t i = v := by
  intro i v
  have e : ∀ t (ht : t < 4) (i : Fin 2) (v : Fin 3),
      planTable i.val t = v.val → pos axes planRule tpInst t i = v :=
    fun t ht i v hv => Fin.ext ((h t ht i).trans hv)
  fin_cases i <;> fin_cases v
  exacts [⟨0, e 0 (by decide) _ _ rfl⟩, ⟨2, e 2 (by decide) _ _ rfl⟩, ⟨3, e 3 (by decide) _ _ rfl⟩,
    ⟨2, e 2 (by decide) _ _ rfl⟩, ⟨1, e 1 (by decide) _ _ rfl⟩, ⟨0, e 0 (by decide) _ _ rfl⟩]

/-- **The model of `two-radius-1` is not vacuous**: the four-round walk solves the path of
three nodes from its two ends, woken together (an admitted instance: the adversary may wake
the agents together). -/
theorem twoRadius1_solvable :
    ∃ (alg : model_two_radius_1.Algo) (w : model_two_radius_1.World),
      model_two_radius_1.Solves alg w :=
  ⟨⟨planRule, fun _ _ => le_refl _, fun _ => rfl⟩,
    ⟨tpInst, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩,
    planRule_solves axes_two_radius_1 rfl rfl (by decide) (by decide)
      (planRule_visits _ (by decide))⟩

/-- **The model of `two-radius-2` is not vacuous** either (the same walk). -/
theorem twoRadius2_solvable :
    ∃ (alg : model_two_radius_2.Algo) (w : model_two_radius_2.World),
      model_two_radius_2.Solves alg w :=
  ⟨⟨planRule, fun _ _ => le_refl _, fun _ => rfl⟩,
    ⟨tpInst, p3Inst_wf _ rfl rfl _ (by decide) _ (by intro h; cases h)⟩,
    planRule_solves axes_two_radius_2 rfl rfl (by decide) (by decide)
      (planRule_visits _ (by decide))⟩

/-- **The model of `anonymous-no-bound` is not vacuous**: the same walk solves the path of
three nodes from its two ends (the agents start together, as the variant says, and are told
nothing). -/
theorem anonymousNoBound_solvable :
    ∃ (alg : model_anonymous_no_bound.Algo) (w : model_anonymous_no_bound.World),
      model_anonymous_no_bound.Solves alg w :=
  ⟨⟨planRule, fun _ _ => le_refl _, fun _ => rfl⟩,
    ⟨tpInst, p3Inst_wf _ rfl rfl _ (by decide) _ (fun _ i => by fin_cases i <;> rfl)⟩,
    planRule_solves axes_anonymous_no_bound rfl rfl (by decide) (by decide)
      (planRule_visits _ (by decide))⟩

/-! ## `anonymous-no-bound`: agents that know nothing cannot explore

[Bhagat2025Deterministic], Section 4: on a ring whose ports are `0` clockwise and `1`
counter-clockwise at every node, two agents started together on antipodal nodes see, in every
round, the same view as an agent alone on an infinite line -- the ring is far larger than
their vision -- so they act alike and stay antipodal.  The view, and so the behaviour, does not
depend on the size of the ring.  An agent that stops after `T` rounds has visited at most
`T + 1` nodes, and a ring with more nodes is not explored. -/

section Ring

/-- The size of the ring: `N = 2h + 8`. -/
def rN (h : ℕ) : ℕ := 2 * h + 8

/-- The ring size `rN h = 2 * h + 8` is positive as an integer, for every `h : ℕ`. -/
theorem rN_pos (h : ℕ) : (0 : ℤ) < (rN h : ℤ) := by unfold rN; push_cast; omega

/-- The node of the ring at the integer position `z`. -/
def ringPos (h : ℕ) (z : ℤ) : Fin (rN h) :=
  ⟨(z % (rN h : ℤ)).toNat, by
    have h1 := Int.emod_nonneg z (ne_of_gt (rN_pos h))
    have h2 := Int.emod_lt_of_pos z (rN_pos h)
    omega⟩

/-- The representative stored in `ringPos h z` is the remainder `z % (rN h : ℤ)` of `z`
modulo the ring size, taken as a natural number. -/
theorem ringPos_val (h : ℕ) (z : ℤ) : ((ringPos h z).val : ℤ) = z % (rN h : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt (rN_pos h)))

/-- Two integer positions give the same node of the ring iff they have the same remainder
modulo `rN h`. -/
theorem ringPos_eq_iff (h : ℕ) (a b : ℤ) :
    ringPos h a = ringPos h b ↔ a % (rN h : ℤ) = b % (rN h : ℤ) := by
  rw [Fin.ext_iff, ← ringPos_val, ← ringPos_val]
  exact ⟨fun e => by rw [e], fun e => by exact_mod_cast e⟩

/-- `ringPos h` sends the natural representative `v.val` of a node `v : Fin (rN h)` back to
`v` itself, since `v.val < rN h` and its remainder modulo `rN h` is `v.val`. -/
theorem ringPos_of_val (h : ℕ) (v : Fin (rN h)) : ringPos h (v.val : ℤ) = v := by
  apply Fin.ext
  have := ringPos_val h (v.val : ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast v.2)] at this
  exact_mod_cast this

/-- **Two positions at distance less than `N` are the same node only if they are equal.** -/
theorem ringPos_add_eq_iff (h : ℕ) (z a b : ℤ) (hab : |a - b| < (rN h : ℤ)) :
    ringPos h (z + a) = ringPos h (z + b) ↔ a = b := by
  rw [ringPos_eq_iff]
  constructor
  · intro e
    have e2 := Int.emod_emod_of_dvd (z + a - (z + b)) (dvd_refl (rN h : ℤ))
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e] at e2
    have hd : (rN h : ℤ) ∣ a - b := by
      have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
      simpa using this
    have := Int.eq_zero_of_abs_lt_dvd hd hab
    linarith
  · rintro rfl; rfl

/-- The step of a port: `+1` for port `0`, `-1` for port `1`. -/
def δ (p : ℕ) : ℤ := if p = 0 then 1 else if p = 1 then -1 else 0

/-- The step `δ p` of a port is `1` for port `0`, `-1` for port `1`, and `0` for any other
port, so its absolute value is at most `1`. -/
theorem abs_δ_le (p : ℕ) : |δ p| ≤ 1 := by
  unfold δ; split_ifs <;> norm_num

/-- The **oriented ring** of `N = 2h + 8` nodes: port `0` leads to the next node, port `1` to
the previous one, at every node. -/
abbrev ringG (h : ℕ) : CFGraph where
  n := rN h
  deg _ := 2
  nbr v p := ringPos h (v.val + δ p)
  back _ p := if p = 0 then 1 else 0

/-- Stepping from the node `ringPos h z` along port `p` in the ring `ringG h` reaches the
node `ringPos h (z + δ p)`: port `0` moves one step forward and port `1` one step back. -/
theorem ringG_nbr (h : ℕ) (z : ℤ) (p : ℕ) :
    (ringG h).nbr (ringPos h z) p = ringPos h (z + δ p) := by
  show ringPos h ((ringPos h z).val + δ p) = _
  rw [ringPos_eq_iff, ringPos_val, Int.emod_add_emod]

/-- The ports of the ring `ringG h` are well formed for every `h : ℕ`: the back port of a
port inverts `nbr`, and distinct ports from a node lead to distinct neighbours (using
`rN h ≥ 8` and `|δ p| ≤ 1`). -/
theorem ringG_portsOk (h : ℕ) : (ringG h).PortsOk := by
  have hN : (8 : ℤ) ≤ rN h := by unfold rN; push_cast; omega
  refine ⟨?_, ?_, ?_⟩
  · intro v p hp
    change p < 2 at hp
    refine ⟨?_, ?_, ?_⟩
    · show (if p = 0 then 1 else 0) < 2; split_ifs <;> omega
    · show (ringG h).nbr (ringPos h (v.val + δ p)) (if p = 0 then 1 else 0) = v
      rw [ringG_nbr]
      have : (v.val : ℤ) + δ p + δ (if p = 0 then 1 else 0) = (v.val : ℤ) + 0 := by
        unfold δ; interval_cases p <;> simp
      rw [this, add_zero, ringPos_of_val]
    · show (if (if p = 0 then 1 else 0) = 0 then 1 else 0) = p
      interval_cases p <;> simp
  · intro v p hp
    change p < 2 at hp
    show ringPos h (v.val + δ p) ≠ v
    intro e
    conv_rhs at e => rw [← ringPos_of_val h v, ← add_zero (v.val : ℤ)]
    rw [ringPos_add_eq_iff] at e
    · unfold δ at e; interval_cases p <;> simp at e
    · have := abs_δ_le p; rw [sub_zero]; linarith
  · intro v p q hp hq e
    change p < 2 at hp
    change q < 2 at hq
    change ringPos h (v.val + δ p) = ringPos h (v.val + δ q) at e
    rw [ringPos_add_eq_iff] at e
    · unfold δ at e; interval_cases p <;> interval_cases q <;> simp_all
    · have := abs_δ_le p; have := abs_δ_le q
      calc |δ p - δ q| ≤ |δ p| + |δ q| := abs_sub _ _
        _ < _ := by linarith

/-- The walk is a walk of the ring: every port is `0` or `1`. -/
def valid (w : List ℕ) : Prop := ∀ p ∈ w, p < 2

instance (w : List ℕ) : Decidable (valid w) := by unfold valid; infer_instance

/-- The displacement of a walk. -/
def disp (w : List ℕ) : ℤ := (w.map δ).sum

theorem abs_disp_le (w : List ℕ) : |disp w| ≤ w.length := by
  induction w with
  | nil => simp [disp]
  | cons p ps ih =>
    have e : disp (p :: ps) = δ p + disp ps := by simp [disp]
    rw [e]
    calc |δ p + disp ps| ≤ |δ p| + |disp ps| := abs_add_le _ _
      _ ≤ 1 + ps.length := by have := abs_δ_le p; linarith
      _ = ((p :: ps).length : ℤ) := by simp; ring

/-- The port by which a walk enters its last node (`i` for the empty walk). -/
def inportOf (i : ℕ) (w : List ℕ) : ℕ :=
  match w.getLast? with
  | none => i
  | some p => if p = 0 then 1 else 0

theorem inportOf_cons (i p : ℕ) (ps : List ℕ) :
    inportOf i (p :: ps) = inportOf (if p = 0 then 1 else 0) ps := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    unfold inportOf
    rw [List.getLast?_cons_cons]
    cases hq : (q :: qs).getLast? with
    | none => simp at hq
    | some r => rfl

/-- **The walks of the ring.** -/
theorem ringG_walkEnd (h : ℕ) (w : List ℕ) :
    ∀ (z : ℤ) (i : ℕ), (ringG h).walkEnd (ringPos h z) i w =
      if valid w then some (ringPos h (z + disp w), inportOf i w) else none := by
  induction w with
  | nil =>
    intro z i
    simp [CFGraph.walkEnd, valid, disp, inportOf]
  | cons p ps ih =>
    intro z i
    show (if p < 2 then (ringG h).walkEnd ((ringG h).nbr (ringPos h z) p)
      ((ringG h).back (ringPos h z) p) ps else none) = _
    by_cases hp : p < 2
    · rw [ite_eq_left hp, ringG_nbr, ih, inportOf_cons]
      have hv : valid (p :: ps) ↔ valid ps := by
        constructor
        · intro hv q hq; exact hv q (List.mem_cons_of_mem _ hq)
        · intro hv q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp
          · exact hv q hq
      have hd : z + δ p + disp ps = z + disp (p :: ps) := by
        simp [disp]; ring
      simp only [hv, hd]
    · rw [ite_eq_right hp]
      have hv : ¬ valid (p :: ps) := fun hv => hp (hv p (by simp))
      rw [ite_eq_right hv]

theorem ringG_endNode (h : ℕ) (z : ℤ) (w : List ℕ) :
    (ringG h).endNode (ringPos h z) w = if valid w then some (ringPos h (z + disp w)) else none := by
  unfold CFGraph.endNode
  rw [ringG_walkEnd]
  split_ifs <;> rfl

/-- The view of an agent alone on an infinite line with ports `0` forward and `1` backward,
which entered its node by the port `e`. -/
def lineView (e : Option ℕ) : View where
  deg := 2
  label := 0
  nbrLabels := []
  pebble := 0
  presence := false
  ball w := if w.length ≤ 2 then
      (if valid w then some (inportOf 0 w, ⟨2, 0, false⟩) else none) else none
  same w w' := decide (w.length ≤ 2 ∧ w'.length ≤ 2 ∧ valid w ∧ valid w' ∧ disp w = disp w')
  link w p w' := decide (w.length ≤ 2 ∧ w'.length ≤ 2 ∧ valid w ∧ p < 2 ∧ valid w' ∧
    disp w + δ p = disp w')
  entry := e

/-- **On the ring, an agent with no other agent within distance `2` sees the line view**,
whatever the size of the ring. -/
theorem ring_view (h : ℕ) (z : ℤ) (occ : Fin (rN h) → Bool)
    (hocc : ∀ a : ℤ, |a| ≤ 2 → occ (ringPos h (z + a)) = false) (e : Option ℕ) :
    viewCore .anonymous .radius2 (ringG h) (fun _ => 0) (ringPos h z) occ e = lineView e := by
  have hN : (8 : ℤ) ≤ rN h := by unfold rN; push_cast; omega
  unfold viewCore lineView
  congr 1
  · funext w
    show (if w.length ≤ 2 then _ else none) = _
    rw [ringG_walkEnd]
    by_cases hl : w.length ≤ 2
    · by_cases hv : valid w
      · simp only [hl, hv, ite_true, Option.map_some]
        rw [hocc _ (by have := abs_disp_le w; omega)]
        rfl
      · simp only [hl, hv, ite_true, ite_false, Option.map_none]
    · simp only [hl, ite_false]
  · funext w w'
    show decide _ = decide _
    rw [decide_eq_decide, ringG_endNode, ringG_endNode]
    by_cases hv : valid w <;> by_cases hv' : valid w' <;> simp only [hv, hv', ite_true, ite_false,
      Option.isSome_some, Option.isSome_none, Option.some.injEq, true_and, and_true,
      and_false, false_and, Bool.false_eq_true, reduceCtorEq]
    constructor
    · rintro ⟨hl, hl', e⟩
      refine ⟨hl, hl', ?_⟩
      rwa [ringPos_add_eq_iff] at e
      have := abs_disp_le w; have := abs_disp_le w'
      calc |disp w - disp w'| ≤ |disp w| + |disp w'| := abs_sub _ _
        _ < _ := by omega
    · rintro ⟨hl, hl', e⟩
      exact ⟨hl, hl', by rw [e]⟩
  · funext w p w'
    show decide _ = decide _
    rw [decide_eq_decide, ringG_endNode, ringG_endNode]
    constructor
    · rintro ⟨hl, hl', u, hu, hp, hu'⟩
      by_cases hv : valid w
      · by_cases hv' : valid w'
        · rw [ite_eq_left hv] at hu
          rw [ite_eq_left hv'] at hu'
          cases hu
          change p < 2 at hp
          rw [ringG_nbr, Option.some.injEq, add_assoc, ringPos_add_eq_iff] at hu'
          · exact ⟨hl, hl', hv, hp, hv', hu'.symm⟩
          · have := abs_disp_le w; have := abs_disp_le w'; have := abs_δ_le p
            calc |disp w' - (disp w + δ p)| ≤ |disp w'| + |disp w + δ p| := abs_sub _ _
              _ ≤ |disp w'| + (|disp w| + |δ p|) := by gcongr; exact abs_add_le _ _
              _ < _ := by omega
        · rw [ite_eq_right hv'] at hu'; cases hu'
      · rw [ite_eq_right hv] at hu; cases hu
    · rintro ⟨hl, hl', hv, hp, hv', e⟩
      refine ⟨hl, hl', ringPos h (z + disp w), by rw [ite_eq_left hv], hp, ?_⟩
      rw [ite_eq_left hv', ringG_nbr, add_assoc, e]

/-- The instance: two agents on antipodal nodes of the ring, started together, told nothing. -/
abbrev ringInst (h : ℕ) : CFInstance where
  g := ringG h
  k := 2
  start := ![ringPos h 0, ringPos h (h + 4)]
  wake _ := 0
  bound := 0

theorem ringG_connected (h : ℕ) : (ringG h).Connected := by
  intro u v
  have hN := rN_pos h
  have hnn := Int.emod_nonneg ((v.val : ℤ) - u.val) (ne_of_gt hN)
  have hd : disp (List.replicate ((((v.val : ℤ) - u.val) % (rN h : ℤ)).toNat) 0) =
      ((v.val : ℤ) - u.val) % (rN h : ℤ) := by
    simp [disp, δ, Int.toNat_of_nonneg hnn]
  have hvalid : valid (List.replicate ((((v.val : ℤ) - u.val) % (rN h : ℤ)).toNat) 0) := by
    intro p hp; rw [List.eq_of_mem_replicate hp]; omega
  refine ⟨List.replicate ((((v.val : ℤ) - u.val) % (rN h : ℤ)).toNat) 0, ?_⟩
  have hu : (ringG h).endNode u = (ringG h).endNode (ringPos h u.val) := by
    rw [ringPos_of_val]
  rw [hu, ringG_endNode, ite_eq_left hvalid, hd]
  congr 1
  have hv : v = ringPos h v.val := (ringPos_of_val h v).symm
  conv_rhs => rw [hv]
  rw [ringPos_eq_iff]
  have : ((u.val : ℤ) + ((v.val : ℤ) - u.val) % (rN h : ℤ)) % (rN h : ℤ) =
      ((u.val : ℤ) + ((v.val : ℤ) - u.val)) % (rN h : ℤ) := by
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
  rw [this]
  congr 1
  ring

theorem ringInst_wf (h : ℕ) : WellFormed axes_anonymous_no_bound (ringInst h) := by
  have hN : (8 : ℤ) ≤ rN h := by unfold rN; push_cast; omega
  refine ⟨ringG_portsOk h, ringG_connected h, ?_, ?_, ?_, fun _ _ => rfl, trivial⟩
  · intro a b hab
    change Fin 2 at a b
    have hne : ringPos h 0 ≠ ringPos h (h + 4) := by
      intro e
      rw [← zero_add (0 : ℤ), ← zero_add ((h : ℤ) + 4), ringPos_add_eq_iff] at e
      · omega
      · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; unfold rN; push_cast; omega
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  · show 2 = 2 ∧ 3 ≤ rN h
    exact ⟨rfl, by unfold rN; omega⟩
  · intro hk; exact absurd hk (by decide)

/-- The **lone run** of an agent on the line: its displacement, its history, whether it
has stopped, and the port by which it entered its node. -/
def soloRing (alg : CFAlgo) : ℕ → ℤ × List View × Bool × Option ℕ
  | 0 => (0, [], false, none)
  | t + 1 =>
    let s := soloRing alg t
    if s.2.2.1 = true then s else
      match alg.act ⟨none, none⟩ (s.2.1 ++ [lineView s.2.2.2]) with
      | .stay => (s.1, s.2.1 ++ [lineView s.2.2.2], false, s.2.2.2)
      | .stop => (s.1, s.2.1 ++ [lineView s.2.2.2], true, s.2.2.2)
      | .move p => (s.1 + δ p, s.2.1 ++ [lineView s.2.2.2], false,
          if p < 2 then some (if p = 0 then 1 else 0) else s.2.2.2)

theorem soloRing_stable (alg : CFAlgo) (T : ℕ) (hT : (soloRing alg T).2.2.1 = true) :
    ∀ s, soloRing alg (T + s) = soloRing alg T := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc]
    show (if (soloRing alg (T + s)).2.2.1 = true then _ else _) = _
    rw [ih, ite_eq_left hT]

theorem soloRing_succ (alg : CFAlgo) (t : ℕ) (hst : (soloRing alg t).2.2.1 = false) :
    soloRing alg (t + 1) =
      match alg.act ⟨none, none⟩ ((soloRing alg t).2.1 ++ [lineView (soloRing alg t).2.2.2]) with
      | .stay => ((soloRing alg t).1, (soloRing alg t).2.1 ++ [lineView (soloRing alg t).2.2.2],
          false, (soloRing alg t).2.2.2)
      | .stop => ((soloRing alg t).1, (soloRing alg t).2.1 ++ [lineView (soloRing alg t).2.2.2],
          true, (soloRing alg t).2.2.2)
      | .move p => ((soloRing alg t).1 + δ p,
          (soloRing alg t).2.1 ++ [lineView (soloRing alg t).2.2.2], false,
          if p < 2 then some (if p = 0 then 1 else 0) else (soloRing alg t).2.2.2) := by
  show (if (soloRing alg t).2.2.1 = true then _ else _) = _
  rw [hst]
  rfl

/-- The offset of an agent: `0` or `h + 4`. -/
def off (h : ℕ) (x : Fin 2) : ℤ := if x = 0 then 0 else h + 4

variable (alg : CFAlgo) (hadm : Admissible axes_anonymous_no_bound alg)

include hadm in
/-- **The two agents follow the lone run**, antipodal for ever. -/
theorem ring_run (h : ℕ) : ∀ t (x : Fin 2), run axes_anonymous_no_bound alg (ringInst h) t x =
    ⟨ringPos h ((soloRing alg t).1 + off h x), (soloRing alg t).2.1, (soloRing alg t).2.2.1,
      (soloRing alg t).2.2.2⟩ := by
  have hN : (8 : ℤ) ≤ rN h := by unfold rN; push_cast; omega
  intro t
  induction t with
  | zero =>
    intro x
    change Fin 2 at x
    fin_cases x
    · show (⟨ringPos h 0, [], false, none⟩ : AState (rN h)) = ⟨ringPos h (0 + 0), [], false, none⟩
      rw [add_zero]
    · show (⟨ringPos h ((h : ℤ) + 4), [], false, none⟩ : AState (rN h)) =
        ⟨ringPos h (0 + ((h : ℤ) + 4)), [], false, none⟩
      rw [zero_add]
  | succ t ih =>
    intro x
    cases hst : (soloRing alg t).2.2.1 with
    | true =>
      have hs : (run axes_anonymous_no_bound alg (ringInst h) t x).stopped = true := by
        rw [ih x]; exact hst
      have hsucc := run_succ_of_stopped axes_anonymous_no_bound alg (ringInst h) t x hs
      rw [hsucc, ih x]
      have : soloRing alg (t + 1) = soloRing alg t := soloRing_stable alg t hst 1
      rw [this]
    | false =>
      have hs : (run axes_anonymous_no_bound alg (ringInst h) t x).stopped = false := by
        rw [ih x]; exact hst
      have hsucc := run_succ_of_awake axes_anonymous_no_bound alg (ringInst h) t x
        (Nat.zero_le t) hs
      have hpos : pos axes_anonymous_no_bound alg (ringInst h) t =
          fun j => ringPos h ((soloRing alg t).1 + off h j) := by
        funext j; unfold pos; rw [ih j]
      have hview : viewAt axes_anonymous_no_bound alg (ringInst h)
          (pos axes_anonymous_no_bound alg (ringInst h) t) x
            (run axes_anonymous_no_bound alg (ringInst h) t x).entry =
          lineView (soloRing alg t).2.2.2 := by
        rw [ih x]
        unfold viewAt
        rw [pebbles_zero (axes := axes_anonymous_no_bound) rfl hadm, hpos]
        apply ring_view
        intro a ha
        unfold occOf
        apply decide_eq_false
        rintro ⟨j, hj, e⟩
        change Fin 2 at x j
        have hoff : |off h j - (off h x + a)| < (rN h : ℤ) ∧ off h j ≠ off h x + a := by
          fin_cases x <;> fin_cases j
          · exact absurd rfl hj
          · simp only [off]; norm_num
            constructor
            · rw [abs_lt]; constructor <;> (unfold rN; push_cast; rw [abs_le] at ha; omega)
            · rw [abs_le] at ha; omega
          · simp only [off]; norm_num
            constructor
            · rw [abs_lt]; constructor <;> (unfold rN; push_cast; rw [abs_le] at ha; omega)
            · rw [abs_le] at ha; omega
          · exact absurd rfl hj
        simp only at e
        rw [add_assoc, ringPos_add_eq_iff _ _ _ _ hoff.1] at e
        exact hoff.2 e
      rw [hsucc, hview, ih x]
      have hk : know axes_anonymous_no_bound (ringInst h) x = ⟨none, none⟩ := rfl
      rw [hk, soloRing_succ alg t hst]
      generalize alg.act ⟨none, none⟩ ((soloRing alg t).2.1 ++ [lineView (soloRing alg t).2.2.2]) = a
      cases a with
      | stay => rfl
      | stop => rfl
      | move p =>
        show (⟨(ringG h).after _ (.move p), _, false, _⟩ : AState (rN h)) = _
        congr 1
        show (if p < 2 then (ringG h).nbr _ p else _) = _
        split_ifs with hp
        · rw [ringG_nbr]; congr 1; ring
        · have : δ p = 0 := by unfold δ; split_ifs <;> omega
          show ringPos h _ = ringPos h ((soloRing alg t).1 + δ p + off h x)
          rw [this, add_zero]

include hadm in
/-- **Every algorithm fails on some ring.** -/
theorem ring_fails : ∃ w, WellFormed axes_anonymous_no_bound w ∧
    ¬ Solves axes_anonymous_no_bound alg w := by
  by_cases hstop : ∃ T, (soloRing alg T).2.2.1 = true
  · obtain ⟨T, hT⟩ := hstop
    refine ⟨ringInst T, ringInst_wf T, ?_⟩
    rintro ⟨-, hcov, -⟩
    let img : Finset (Fin (rN T)) :=
      (Finset.range (T + 1)).image (fun t => ringPos T ((soloRing alg t).1 + off T 0))
    have hcard : img.card < (Finset.univ : Finset (Fin (rN T))).card := by
      calc img.card ≤ (Finset.range (T + 1)).card := Finset.card_image_le
        _ = T + 1 := Finset.card_range _
        _ < rN T := by unfold rN; omega
        _ = _ := by simp
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨t, ht⟩ := (hcov : ∀ (i : Fin 2) (v : Fin (rN T)), ∃ t,
      pos axes_anonymous_no_bound alg (ringInst T) t i = v) 0 v
    apply hv
    unfold pos at ht
    rw [ring_run alg hadm T t 0] at ht
    simp only at ht
    rw [← ht]
    rcases Nat.lt_or_ge t (T + 1) with hlt | hge
    · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
      rw [soloRing_stable alg T hT d]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  · refine ⟨ringInst 0, ringInst_wf 0, ?_⟩
    rintro ⟨-, -, hstp⟩
    obtain ⟨t, ht, -⟩ := hstp 0
    rw [ring_run alg hadm 0 t 0] at ht
    exact hstop ⟨t, ht⟩

end Ring

/-- **`anonymous-no-bound` is impossible** ([Bhagat2025Deterministic], Section 4): two agents
with vision of radius 2, started together, that know nothing about the graph cannot explore
every graph and stop; the oriented rings defeat every algorithm. -/
theorem anonymousNoBound_question :
    Question model_anonymous_no_bound Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, -, -, -, -, -, hsol⟩
  obtain ⟨w, hw, hn⟩ := ring_fails alg.1 alg.2
  exact hn (hsol ⟨w, hw⟩ trivial)

/-! ## The generated `Needs` rows of the pebble variants are false as generated

`Needs M μ b` is the **per-instance** shape: every algorithm below the bound fails in *every*
admitted instance.  The rule `degRule` uses no pebble and solves one admitted instance of the
two pebble variants (the path of three nodes, from an end and the middle), so both generated
rows are false.  This is an artefact of the shape, not a result about the problem (the
survey's bound is uniform: no algorithm with fewer colours solves *every* instance); it is
recorded here only to justify the status of the rows. -/

theorem pebblesBipartite_needs_false :
    ¬ Needs model_two_presence_pebbles_bipartite (fun alg _ => model_two_presence_pebbles_bipartite.colours alg) 1 := by
  intro h
  refine h ⟨degRule, fun _ _ => le_refl _, fun hh => by cases hh⟩
    ⟨tpEasy, ?_⟩ trivial (by show 0 < 1; omega) ?_
  · refine ⟨p3_portsOk, p3_connected, ?_, ⟨rfl, le_refl _⟩, fun _ => le_refl _,
      (fun hh => by cases hh), p3_bipartite⟩
    intro a b hab
    change Fin 2 at a b
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  · exact degRule_solves_of _ rfl rfl (by decide) (by decide) (by decide)

theorem pebbles_needs_false :
    ¬ Needs model_two_presence_pebbles (fun alg _ => model_two_presence_pebbles.colours alg) 2 := by
  intro h
  refine h ⟨degRule, fun _ _ => le_refl _, fun hh => by cases hh⟩
    ⟨tpEasy, ?_⟩ trivial (by show 0 < 2; omega)
    (degRule_solves_of axes_two_presence_pebbles rfl rfl (by decide) (by decide) (by decide))
  refine ⟨p3_portsOk, p3_connected, ?_, ⟨rfl, le_refl _⟩, fun _ => le_refl _,
    (fun hh => by cases hh), trivial⟩
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-! ## The rows -/

namespace Rows

open Claims.collision_free_exploration

theorem obligation_lb_Das2025Collisionfree_two_presence_0 :
    Claims.collision_free_exploration.obligation_lb_Das2025Collisionfree_two_presence_0
      model_two_presence model_two_presence_assumptions TwoPresenceWake0 :=
  twoPresence_questionOn

theorem obligation_optimal_colours_two_presence :
    Claims.collision_free_exploration.obligation_optimal_colours_two_presence
      model_two_presence model_two_presence_assumptions := (QuestionT_finite_iff_Question _).2 twoPresence_question

theorem obligation_optimal_time_two_presence :
    Claims.collision_free_exploration.obligation_optimal_time_two_presence
      model_two_presence model_two_presence_assumptions TwoPresenceWake0 :=
  twoPresence_questionOn

theorem obligation_lb_Bhagat2025Deterministic_two_radius_1_0 :
    Claims.collision_free_exploration.obligation_lb_Bhagat2025Deterministic_two_radius_1_0
      model_two_radius_1 model_two_radius_1_assumptions := (QuestionT_finite_iff_Question _).2 twoRadius1_question

theorem obligation_optimal_colours_two_radius_1 :
    Claims.collision_free_exploration.obligation_optimal_colours_two_radius_1
      model_two_radius_1 model_two_radius_1_assumptions := (QuestionT_finite_iff_Question _).2 twoRadius1_question

theorem obligation_optimal_time_two_radius_1 :
    Claims.collision_free_exploration.obligation_optimal_time_two_radius_1
      model_two_radius_1 model_two_radius_1_assumptions := (QuestionT_finite_iff_Question _).2 twoRadius1_question

theorem obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 :
    Claims.collision_free_exploration.obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0
      model_anonymous_no_bound model_anonymous_no_bound_assumptions :=
  (QuestionT_finite_iff_Question _).2 anonymousNoBound_question

theorem obligation_optimal_colours_anonymous_no_bound :
    Claims.collision_free_exploration.obligation_optimal_colours_anonymous_no_bound
      model_anonymous_no_bound model_anonymous_no_bound_assumptions :=
  (QuestionT_finite_iff_Question _).2 anonymousNoBound_question

theorem obligation_optimal_time_anonymous_no_bound :
    Claims.collision_free_exploration.obligation_optimal_time_anonymous_no_bound
      model_anonymous_no_bound model_anonymous_no_bound_assumptions :=
  (QuestionT_finite_iff_Question _).2 anonymousNoBound_question

end Rows

end MobilityMatters.Survey.CollisionFreeExploration.Proofs
