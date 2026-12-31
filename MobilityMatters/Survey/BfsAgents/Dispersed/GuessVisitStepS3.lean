module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Lattice.Fold
public import MobilityMatters.Survey.BfsAgents.Shared.Gvs3cAct

@[expose] public section

/-!
# bfs-agents / dispersed: stage S3 (convergecast) computes the subtree minimum and its port (GuessVisitStepS3.lean, gvStep_s3) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_s3` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Division by the phase length. -/
theorem gvS3c_dm {Φ : ℕ} (hΦ : 0 < Φ) (ph c : ℕ) (hc : c < Φ) :
    (ph * Φ + c) / Φ = ph ∧ (ph * Φ + c) % Φ = c := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΦ, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-- The stage of `S3`. -/
theorem gvS3c_stage (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvE2 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE3 x.L x.B) :
    gvStage d l x me obs =
      if me = none ∧ x.fst = x.clk / gvPhi x.B + 1 ∧
          (x.dep + 1) % 2 = (x.clk % gvPhi x.B - gvE2 x.L x.B) % 2
        then gvS3 d l x (gvKids x.L (x.clk / gvPhi x.B + 1) obs) else x := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  unfold gvStage
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

/-- The move of `S3`. -/
theorem gvS3c_actS3 (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (h1 : gvE2 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE3 x.L x.B) :
    gvAct d l x = if x.fst = x.clk / gvPhi x.B + 1 ∧
        x.dep % 2 = (x.clk % gvPhi x.B - gvE2 x.L x.B) % 2 then x.par else none := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  unfold gvAct
  rw [ite_eq_left ⟨hl, hok, hon⟩, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h2]

/-- An active agent takes one stage. -/
theorem gvS3c_act (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B) (k : ℕ)
    (hP : k / gvPhi B < gvP B) (i : Fin w.team) (hl : w.labels i < 2 ^ L)
    (hok : (gvSt w L B k i).ok = false) :
    (gvSt w L B k i).clk = k ∧ (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
    gvSt w L B (k + 1) i =
      { gvStage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
          (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) with
        clk := k + 1 } :=
  gvAct_step w L B hL hfit k hP i hl hok

/-- The fields that `S3` never changes. -/
def GvS3cFr (x z : GvState) : Prop :=
  z.L = x.L ∧ z.B = x.B ∧ z.par = x.par ∧ z.fid = x.fid ∧ z.fst = x.fst ∧ z.dep = x.dep ∧
    z.lbest = x.lbest ∧ z.lport = x.lport ∧ z.lopen = x.lopen ∧ z.dec = x.dec ∧ z.dw = x.dw ∧
    z.dst = x.dst ∧ z.mtl = x.mtl ∧ z.ok = x.ok

/-- `GvS3cFr` is reflexive: every state keeps its own `S3`-invariant fields. -/
theorem gvS3c_fr_refl (x : GvState) : GvS3cFr x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `GvS3cFr` is transitive: if `y` keeps the fields of `x` and `z` those of `y`, then `z` keeps those of `x`. -/
theorem gvS3c_fr_trans {x y z : GvState} (h1 : GvS3cFr x y) (h2 : GvS3cFr y z) :
    GvS3cFr x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h2
  unfold GvS3cFr
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
  exact h1

/-- The `S3` update `gvS3 d l x kids` (in either branch, all children `done` or not) keeps all fields listed in `GvS3cFr`. -/
theorem gvS3c_fr_s3 (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState)) :
    GvS3cFr x (gvS3 d l x kids) := by
  unfold gvS3
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Setting only the clock `clk` of a state keeps all fields listed in `GvS3cFr`. -/
theorem gvS3c_fr_clk (x : GvState) (c : ℕ) : GvS3cFr x { x with clk := c } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The record equation from the kept fields. -/
theorem gvS3c_eta (x z : GvState) (h : GvS3cFr x z) :
    z = { x with
      clk := z.clk, done := z.done, aw := z.aw, aport := z.aport, aopen := z.aopen,
      cnt := z.cnt, sdeg := z.sdeg, mdeg := z.mdeg, mlab := z.mlab } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  cases x
  cases z
  simp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  rfl

/-- A receiving round all of whose visiting children are `done`. -/
theorem gvS3c_all (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState))
    (h : ∀ k ∈ kids, k.2.done = true) :
    (gvS3 d l x kids).done = true ∧
    (gvS3 d l x kids).aw = (kids.map fun k => k.2.aw).inf ⊓ x.lbest ∧
    (gvS3 d l x kids).aport = (if x.lbest = (kids.map fun k => k.2.aw).inf ⊓ x.lbest then ⊤ else
        ((kids.filter fun k => k.2.aw = (kids.map fun k => k.2.aw).inf ⊓ x.lbest).map
          fun k => k.1).inf) ∧
    (gvS3 d l x kids).aopen = (x.lopen || !decide (∀ k ∈ kids, k.2.aopen = false)) := by
  unfold gvS3
  rw [ite_eq_left h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A receiving round with a visiting child not `done`. -/
theorem gvS3c_notall (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState))
    (h : ¬ ∀ k ∈ kids, k.2.done = true) : (gvS3 d l x kids).done = false := by
  unfold gvS3
  rw [ite_eq_right h]

/-- The infimum of a nonempty multiset of `WithTop ℕ` is one of its elements. -/
theorem gvS3c_inf_mem (s : Multiset (WithTop ℕ)) (h : s ≠ 0) : s.inf ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl h
  | cons a s ih =>
    rw [Multiset.inf_cons]
    by_cases hs : s = 0
    · subst hs
      simp
    · rcases le_total a s.inf with h' | h'
      · rw [inf_eq_left.mpr h']
        exact Multiset.mem_cons.mpr (Or.inl rfl)
      · rw [inf_eq_right.mpr h']
        exact Multiset.mem_cons.mpr (Or.inr (ih hs))

/-- The visiting stamped children of `y`. -/
theorem gvS3c_kid_mem (w : GraphAgentInstance) (s : Fin w.team → ℕ) (L st : ℕ) (y : Fin w.team)
    (k : WithTop ℕ × GvState) :
    k ∈ gvKids L st (vObs gvProg w s y) ↔ ∃ j, (j ≠ y ∧ vLoc gvProg w s j = vLoc gvProg w s y) ∧
      ((vArr gvProg w s j).isSome = true ∧ w.labels j < 2 ^ L) ∧ (gvView (s j)).fst = st ∧
      k = ((vArr gvProg w s j).elim ⊤ fun q => (q : WithTop ℕ), gvView (s j)) := by
  simp only [gvKids, vObs, Multiset.mem_filter, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨o, ⟨⟨j, hj, rfl⟩, ho⟩, rfl⟩, hst⟩
    exact ⟨j, hj, ho, hst, rfl⟩
  · rintro ⟨j, hj, ho, hst, rfl⟩
    exact ⟨⟨_, ⟨⟨j, hj, rfl⟩, ho⟩, rfl⟩, hst⟩

/-- The subtree of `y` in the forest of the phase start. -/
noncomputable def gvS3cSub (w : GraphAgentInstance) (L B ph : ℕ) (y : Fin w.team) :
    Finset (Fin w.team) := by
  classical
  exact Finset.univ.filter fun j => Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y

/-- Membership in `gvS3cSub w L B ph y`: `j` lies in the subtree of `y` iff `j` reaches `y` along parent edges of the phase-start forest (reflexive-transitive closure of `GvPar`). -/
theorem gvS3cSub_mem (w : GraphAgentInstance) (L B ph : ℕ) (j y : Fin w.team) :
    j ∈ gvS3cSub w L B ph y ↔ Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y := by
  classical
  unfold gvS3cSub
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- The lightest `lb` of the subtree of `y`. -/
noncomputable def gvS3cAW (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (y : Fin w.team) : WithTop ℕ :=
  (gvS3cSub w L B ph y).inf lb

/-- If `j` is in the subtree of `y` (it reaches `y` along `GvPar`), then the subtree minimum `gvS3cAW` at `y` is at most `lb j`. -/
theorem gvS3cAW_le (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    {j y : Fin w.team} (h : Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y) :
    gvS3cAW w L B ph lb y ≤ lb j :=
  Finset.inf_le ((gvS3cSub_mem w L B ph j y).mpr h)

/-- The subtree minimum `gvS3cAW` at `y` is attained: some `j` in the subtree of `y` has `lb j` equal to it. -/
theorem gvS3cAW_att (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (y : Fin w.team) :
    ∃ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y ∧ gvS3cAW w L B ph lb y = lb j := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf (gvS3cSub w L B ph y)
    ⟨y, (gvS3cSub_mem w L B ph y y).mpr Relation.ReflTransGen.refl⟩ lb
  exact ⟨j, (gvS3cSub_mem w L B ph j y).mp hj, he⟩

/-- Characterisation of the subtree minimum: if `m` is a lower bound of `lb` on the subtree of `y` (`h1`) and is attained there (`h2`), then `m = gvS3cAW w L B ph lb y`. -/
theorem gvS3cAW_uniq (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (y : Fin w.team) {m : WithTop ℕ}
    (h1 : ∀ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y → m ≤ lb j)
    (h2 : ∃ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y ∧ m = lb j) :
    m = gvS3cAW w L B ph lb y := by
  obtain ⟨j, hj, he⟩ := h2
  apply le_antisymm
  · exact Finset.le_inf fun b hb => h1 b ((gvS3cSub_mem w L B ph b y).mp hb)
  · rw [he]
    exact gvS3cAW_le w L B ph lb hj

/-- `S3AP`: the port of the lightest edge of the subtree, as `GvCast` asks. -/
def GvS3cAP (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (y : Fin w.team) (a : WithTop ℕ) : Prop :=
  (lb y = gvS3cAW w L B ph lb y → a = ⊤) ∧
  (lb y ≠ gvS3cAW w L B ph lb y → ∃ (q : Fin w.D) (c : Fin w.team), a = ((q.val : ℕ) : WithTop ℕ) ∧
    q.val < w.G.degree (w.start y) ∧ w.G.nbr (w.start y) q = w.start c ∧
    GvPar w L B (ph * gvPhi B) c y ∧ gvS3cAW w L B ph lb c = gvS3cAW w L B ph lb y)

/-- The facts of offset `E2` used by the convergecast. -/
def GvS3cE2 (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (dd : Fin w.team → ℕ) : Prop :=
  ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B + gvE2 L B) i).fst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep = dd i ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).par = (gvSt w L B (ph * gvPhi B) i).par ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).ok = false ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).lbest = lb i ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).lopen = decide (lb i ≠ ⊤) ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).done = false

/-- The invariant of `S3` in macro round `t`, `s` rounds into the stage: the kept fields, the
values of a `done` agent (and its children are `done`), and depth `dd y` is `done` from
`s = 2n - dd y` on. -/
def GvS3cInv (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (dd : Fin w.team → ℕ) (t s : ℕ) : Prop :=
  ∀ y : Fin w.team,
    GvS3cFr (gvSt w L B (ph * gvPhi B + gvE2 L B) y) (gvSt w L B t y) ∧
    ((gvSt w L B t y).done = true →
      (gvSt w L B t y).aw = gvS3cAW w L B ph lb y ∧
      GvS3cAP w L B ph lb y (gvSt w L B t y).aport ∧
      ((gvSt w L B t y).aopen = true ↔
        ∃ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y ∧ lb j ≠ ⊤) ∧
      ∀ c, GvPar w L B (ph * gvPhi B) c y → (gvSt w L B t c).done = true) ∧
    (2 * w.n ≤ s + dd y → (gvSt w L B t y).done = true)

/-- One round of `S3` keeps the invariant. -/
theorem gvS3c_step (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B)
    (lb : Fin w.team → WithTop ℕ) (dd : Fin w.team → ℕ) (hE : GvS3cE2 w L B ph lb dd)
    (hdd : ∀ c y, GvPar w L B (ph * gvPhi B) c y → dd c = dd y + 1)
    (s t : ℕ) (hs : s < gvT B) (ht : t = ph * gvPhi B + (gvE2 L B + s))
    (ih : GvS3cInv w L B ph lb dd t s) : GvS3cInv w L B ph lb dd (t + 1) (s + 1) := by
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE5 : gvE2 L B + gvT B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega
  obtain ⟨hq, hr⟩ := gvS3c_dm hΦ ph (gvE2 L B + s) (by omega)
  rw [← ht] at hq hr
  have hP : t / gvPhi B < gvP B := by rw [hq]; exact hph
  have hw1 : gvE2 L B ≤ t % gvPhi B := by rw [hr]; omega
  have hw2 : t % gvPhi B < gvE3 L B := by rw [hr]; unfold gvE3; omega
  have hF : ∀ j, (gvSt w L B t j).fst = ph + 1 ∧ (gvSt w L B t j).dep = dd j ∧
      (gvSt w L B t j).par = (gvSt w L B (ph * gvPhi B) j).par ∧ (gvSt w L B t j).ok = false ∧
      (gvSt w L B t j).lbest = lb j ∧ (gvSt w L B t j).lopen = decide (lb j ≠ ⊤) := by
    intro j
    obtain ⟨-, -, f3, -, f5, f6, f7, -, f9, -, -, -, -, f14⟩ := (ih j).1
    obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := hE j
    exact ⟨f5.trans e1, f6.trans e2, f3.trans e3, f14.trans e4, f7.trans e5, f9.trans e6⟩
  have hstep : ∀ j, (gvSt w L B t j).clk = t ∧ (gvSt w L B t j).L = L ∧
      (gvSt w L B t j).B = B ∧ gvSt w L B (t + 1) j =
      { gvStage (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
          (vArr gvProg w (gvRun w L B t) j) (vObs gvProg w (gvRun w L B t) j) with
        clk := t + 1 } :=
    fun j => gvS3c_act w L B hL hfit t hP j (hfits j) (hF j).2.2.2.1
  have hA : ∀ j, gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
      if dd j % 2 = s % 2 then (gvSt w L B t j).par else none := by
    intro j
    obtain ⟨hc, hL', hB', -⟩ := hstep j
    have hon : gvOn (gvSt w L B t j) = true := by simp [gvOn, hB', hc, hfit, hP, hL']
    have h := gvS3c_actS3 (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
      (by rw [hL']; exact hfits j) (hF j).2.2.2.1 hon (by rw [hc, hB', hL']; exact hw1)
      (by rw [hc, hB', hL']; exact hw2)
    rw [hc, hB', hL', hq, hr, Nat.add_sub_cancel_left, (hF j).1, (hF j).2.1] at h
    show gvAct _ _ (gvSt w L B t j) = _
    rw [h]
    by_cases hp : dd j % 2 = s % 2
    · rw [ite_eq_left ⟨rfl, hp⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h' => hp h'.2), ite_eq_right hp]
  have hS : ∀ j, gvSt w L B (t + 1) j =
      { (if vArr gvProg w (gvRun w L B t) j = none ∧ (dd j + 1) % 2 = s % 2 then
          gvS3 (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
            (gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) j))
        else gvSt w L B t j) with clk := t + 1 } := by
    intro j
    obtain ⟨hc, hL', hB', hst⟩ := hstep j
    have hs3 := gvS3c_stage (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
      (vArr gvProg w (gvRun w L B t) j) (vObs gvProg w (gvRun w L B t) j)
      (by rw [hc, hB', hL']; exact hw1) (by rw [hc, hB', hL']; exact hw2)
    rw [hc, hB', hL', hq, hr, Nat.add_sub_cancel_left, (hF j).1, (hF j).2.1] at hs3
    rw [hst, hs3]
    by_cases hp : vArr gvProg w (gvRun w L B t) j = none ∧ (dd j + 1) % 2 = s % 2
    · rw [ite_eq_left ⟨hp.1, rfl, hp.2⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h' => hp ⟨h'.1, h'.2.2⟩), ite_eq_right hp]
  have hhome : ∀ y, (dd y + 1) % 2 = s % 2 → vPort gvProg w (gvRun w L B t) y = none := by
    intro y hy
    have hA' := hA y
    rw [ite_eq_right (by omega)] at hA'
    simp [vPort, hA']
  have hkid : ∀ y, (dd y + 1) % 2 = s % 2 →
      ∀ k ∈ gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) y),
      ∃ (c : Fin w.team) (q : Fin w.D), GvPar w L B (ph * gvPhi B) c y ∧
        k.2 = gvSt w L B t c ∧ k.1 = ((q.val : ℕ) : WithTop ℕ) ∧
        q.val < w.G.degree (w.start y) ∧ w.G.nbr (w.start y) q = w.start c := by
    intro y hy k hk
    obtain ⟨j, ⟨-, hloc⟩, ⟨hsome, -⟩, -, rfl⟩ := (gvS3c_kid_mem w _ L (ph + 1) y k).mp hk
    have hlocy : vLoc gvProg w (gvRun w L B t) y = w.start y := by simp [vLoc, hhome y hy]
    cases hvp : vPort gvProg w (gvRun w L B t) j with
    | none => simp [vArr, hvp] at hsome
    | some p =>
      obtain ⟨h1, h2⟩ := gvStamp_vPort w _ j p hvp
      rw [hA j] at h1
      split_ifs at h1 with hd
      have hn : w.G.nbr (w.start j) p = w.start y := by
        rw [← hlocy, ← hloc]; simp [vLoc, hvp]
      refine ⟨j, w.G.rev (w.start j) p, ⟨p, by rw [← (hF j).2.2.1]; exact h1, h2, hn⟩, rfl,
        by simp [vArr, hvp], ?_, ?_⟩
      · have := w.G.rev_valid (w.start j) p h2
        rwa [hn] at this
      · have := w.G.rev_spec (w.start j) p h2
        rwa [hn] at this
  have hchild : ∀ y c, (dd y + 1) % 2 = s % 2 → GvPar w L B (ph * gvPhi B) c y →
      (vArr gvProg w (gvRun w L B t) c).isSome = true ∧
      ∃ k ∈ gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) y), k.2 = gvSt w L B t c := by
    rintro y c hy ⟨p, hp, hlt, hn⟩
    have hdc := hdd c y ⟨p, hp, hlt, hn⟩
    have hvp : vPort gvProg w (gvRun w L B t) c = some p := by
      have hc' : dd c % 2 = s % 2 := by omega
      unfold vPort
      rw [hA c, ite_eq_left hc', (hF c).2.2.1, hp]
      simp [hlt]
    have hlocy : vLoc gvProg w (gvRun w L B t) y = w.start y := by simp [vLoc, hhome y hy]
    have hsome : (vArr gvProg w (gvRun w L B t) c).isSome = true := by simp [vArr, hvp]
    refine ⟨hsome, ((vArr gvProg w (gvRun w L B t) c).elim ⊤ (fun q => (q : WithTop ℕ)),
      gvSt w L B t c), (gvS3c_kid_mem w _ L (ph + 1) y _).mpr
        ⟨c, ⟨?_, ?_⟩, ⟨hsome, hfits c⟩, (hF c).1, rfl⟩, rfl⟩
    · rintro rfl; omega
    · rw [hlocy]; simp [vLoc, hvp, hn]
  have hdoneT : ∀ y, (gvSt w L B t y).done = true → (gvSt w L B (t + 1) y).done = true := by
    intro y hd
    rw [hS y]
    split_ifs with hc
    · show (gvS3 _ _ _ _).done = true
      apply (gvS3c_all _ _ _ _ ?_).1
      intro k hk
      obtain ⟨c, q, hcy, hk2, -⟩ := hkid y hc.2 k hk
      rw [hk2]; exact ((ih y).2.1 hd).2.2.2 c hcy
    · exact hd
  intro y
  have hFr : GvS3cFr (gvSt w L B (ph * gvPhi B + gvE2 L B) y) (gvSt w L B (t + 1) y) := by
    refine gvS3c_fr_trans (ih y).1 ?_
    rw [hS y]
    split_ifs
    · exact gvS3c_fr_trans (gvS3c_fr_s3 _ _ _ _) (gvS3c_fr_clk _ _)
    · exact gvS3c_fr_clk _ _
  have hSy := hS y
  by_cases hc : vArr gvProg w (gvRun w L B t) y = none ∧ (dd y + 1) % 2 = s % 2
  · rw [ite_eq_left hc] at hSy
    obtain ⟨kids, hkd⟩ : ∃ kids, kids = gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) y) :=
      ⟨_, rfl⟩
    rw [← hkd] at hSy
    have hkidK := hkid y hc.2
    rw [← hkd] at hkidK
    have hchildK : ∀ c, GvPar w L B (ph * gvPhi B) c y → ∃ k ∈ kids, k.2 = gvSt w L B t c := by
      intro c hcy
      rw [hkd]
      exact (hchild y c hc.2 hcy).2
    by_cases hall : ∀ k ∈ kids, k.2.done = true
    · obtain ⟨d1, d2, d3, d4⟩ :=
        gvS3c_all (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y) kids hall
      rw [(hF y).2.2.2.2.1] at d2 d3
      rw [(hF y).2.2.2.2.2] at d4
      have hkaw : ∀ k ∈ kids, ∃ c, GvPar w L B (ph * gvPhi B) c y ∧ k.2.aw = gvS3cAW w L B ph lb c ∧
          (gvSt w L B t c).done = true ∧ k.2 = gvSt w L B t c := by
        intro k hk
        obtain ⟨c, q, hcy, hk2, -⟩ := hkidK k hk
        have hdc : (gvSt w L B t c).done = true := by rw [← hk2]; exact hall k hk
        exact ⟨c, hcy, by rw [hk2]; exact ((ih c).2.1 hdc).1, hdc, hk2⟩
      have hlow : ∀ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j y →
          (kids.map fun k => k.2.aw).inf ⊓ lb y ≤ lb j := by
        intro j hj
        rcases Relation.ReflTransGen.cases_tail hj with h | ⟨c, hjc, hcy⟩
        · rw [← h]; exact inf_le_right
        · obtain ⟨k, hk, hk2⟩ := hchildK c hcy
          obtain ⟨c', -, hkc, -, hk2'⟩ := hkaw k hk
          have hcc : gvS3cAW w L B ph lb c' = gvS3cAW w L B ph lb c := by
            rw [← hkc, hk2]
            have hdc : (gvSt w L B t c).done = true := by rw [← hk2]; exact hall k hk
            exact ((ih c).2.1 hdc).1
          calc (kids.map fun k => k.2.aw).inf ⊓ lb y ≤ (kids.map fun k => k.2.aw).inf :=
                inf_le_left
            _ ≤ k.2.aw := Multiset.inf_le (Multiset.mem_map_of_mem _ hk)
            _ = gvS3cAW w L B ph lb c := by rw [hkc, hcc]
            _ ≤ lb j := gvS3cAW_le w L B ph lb hjc
      have hkex : ¬ lb y ≤ (kids.map fun k => k.2.aw).inf →
          ∃ k ∈ kids, k.2.aw = (kids.map fun k => k.2.aw).inf ⊓ lb y := by
        intro hI
        have hne : kids.map (fun k => k.2.aw) ≠ 0 := by
          intro h0; apply hI; rw [h0, Multiset.inf_zero]; exact le_top
        obtain ⟨k, hk, hkI⟩ := Multiset.mem_map.mp (gvS3c_inf_mem _ hne)
        refine ⟨k, hk, ?_⟩
        rw [inf_eq_left.mpr (le_of_lt (lt_of_not_ge hI))]
        exact hkI
      have hM : (kids.map fun k => k.2.aw).inf ⊓ lb y = gvS3cAW w L B ph lb y := by
        apply gvS3cAW_uniq w L B ph lb y hlow
        by_cases hI : lb y ≤ (kids.map fun k => k.2.aw).inf
        · exact ⟨y, Relation.ReflTransGen.refl, inf_eq_right.mpr hI⟩
        · obtain ⟨k, hk, hkI⟩ := hkex hI
          obtain ⟨c, hcy, hkc, -, -⟩ := hkaw k hk
          obtain ⟨j, hjc, hj⟩ := gvS3cAW_att w L B ph lb c
          exact ⟨j, Relation.ReflTransGen.tail hjc hcy, by rw [← hkI, hkc, hj]⟩
      rw [hM] at d3
      have hd1 : (gvSt w L B (t + 1) y).done = true := by rw [hSy]; exact d1
      refine ⟨hFr, fun _ => ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩, fun _ => hd1⟩
      · rw [hSy]; exact d2.trans hM
      · intro h
        rw [hSy]
        show (gvS3 _ _ _ _).aport = ⊤
        rw [d3, ite_eq_left h]
      · intro h
        rw [hSy]
        show ∃ (q : Fin w.D) (c : Fin w.team), (gvS3 _ _ _ _).aport = _ ∧ _
        rw [d3, ite_eq_right h]
        have hI : ¬ lb y ≤ (kids.map fun k => k.2.aw).inf := by
          intro hI; apply h; rw [← hM, inf_eq_right.mpr hI]
        obtain ⟨k0, hk0, hk0w⟩ := hkex hI
        rw [hM] at hk0w
        have hne : (kids.filter fun k => k.2.aw = gvS3cAW w L B ph lb y).map
            (fun k => k.1) ≠ 0 := by
          intro h0
          have hm : k0.1 ∈ (kids.filter fun k => k.2.aw = gvS3cAW w L B ph lb y).map
              (fun k => k.1) := Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hk0, hk0w⟩)
          rw [h0] at hm
          exact absurd hm (Multiset.notMem_zero _)
        obtain ⟨k, hkf, hk1⟩ := Multiset.mem_map.mp (gvS3c_inf_mem _ hne)
        obtain ⟨hk, hkw⟩ := Multiset.mem_filter.mp hkf
        obtain ⟨c, q, hcy, hk2, hq1, hqd, hqn⟩ := hkidK k hk
        refine ⟨q, c, by rw [← hk1, hq1], hqd, hqn, hcy, ?_⟩
        have hdc : (gvSt w L B t c).done = true := by rw [← hk2]; exact hall k hk
        rw [← ((ih c).2.1 hdc).1, ← hk2]
        exact hkw
      · rw [hSy]
        show (gvS3 _ _ _ _).aopen = true ↔ _
        rw [d4]
        have key : (decide (lb y ≠ ⊤) || !decide (∀ k ∈ kids, k.2.aopen = false)) = true ↔
            (lb y ≠ ⊤ ∨ ¬ ∀ k ∈ kids, k.2.aopen = false) := by simp
        rw [key]
        constructor
        · rintro (h | h)
          · exact ⟨y, Relation.ReflTransGen.refl, h⟩
          · push Not at h
            obtain ⟨k, hk, hka⟩ := h
            obtain ⟨c, hcy, -, hdc, hk2⟩ := hkaw k hk
            have hca : (gvSt w L B t c).aopen = true := by
              rw [← hk2]; simpa using hka
            obtain ⟨j, hjc, hj⟩ := (((ih c).2.1 hdc).2.2.1).mp hca
            exact ⟨j, Relation.ReflTransGen.tail hjc hcy, hj⟩
        · rintro ⟨j, hj, hl⟩
          rcases Relation.ReflTransGen.cases_tail hj with h | ⟨c, hjc, hcy⟩
          · left; rw [h]; exact hl
          · right
            intro hall'
            obtain ⟨k, hk, hk2⟩ := hchildK c hcy
            have hdc : (gvSt w L B t c).done = true := by rw [← hk2]; exact hall k hk
            have hca := (((ih c).2.1 hdc).2.2.1).mpr ⟨j, hjc, hl⟩
            have := hall' k hk
            rw [hk2, hca] at this
            exact Bool.noConfusion this
      · intro c hcy
        have hc1 := (hchild y c hc.2 hcy).1
        have hSc := hS c
        rw [ite_eq_right (fun h => by rw [h.1] at hc1; simp at hc1)] at hSc
        rw [hSc]
        obtain ⟨k, hk, hk2⟩ := hchildK c hcy
        show (gvSt w L B t c).done = true
        rw [← hk2]; exact hall k hk
    · have hnd : (gvSt w L B (t + 1) y).done = false := by
        rw [hSy]; exact gvS3c_notall _ _ _ _ hall
      refine ⟨hFr, fun hd => ?_, fun hn => ?_⟩
      · rw [hnd] at hd; exact Bool.noConfusion hd
      · exfalso
        apply hall
        intro k hk
        obtain ⟨c, q, hcy, hk2, -⟩ := hkidK k hk
        rw [hk2]
        exact (ih c).2.2 (by have := hdd c y hcy; omega)
  · rw [ite_eq_right hc] at hSy
    refine ⟨hFr, fun hd => ?_, fun hn => ?_⟩
    · have hd0 : (gvSt w L B t y).done = true := by rw [hSy] at hd; exact hd
      obtain ⟨a1, a2, a3, a4⟩ := (ih y).2.1 hd0
      refine ⟨by rw [hSy]; exact a1, by rw [hSy]; exact a2, by rw [hSy]; exact a3,
        fun c hcy => hdoneT c (a4 c hcy)⟩
    · rw [hSy]
      show (gvSt w L B t y).done = true
      by_cases h2 : 2 * w.n ≤ s + dd y
      · exact (ih y).2.2 h2
      · exfalso
        have hpar : (dd y + 1) % 2 = s % 2 := by omega
        exact hc ⟨by simp [vArr, hhome y hpar], hpar⟩


/-- Stage S3 (convergecast) computes the subtree minimum and its port. -/
theorem gvStep_s3 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (hm : GvMwoe w rt lb lp) (h2 : GvAtS2 w L B ph lb lp) :
    ∃ (aw ap : Fin w.team → WithTop ℕ) (ao : Fin w.team → Bool),
      GvCast w L B ph lb aw ap ao ∧ GvAtS3 w L B ph aw ap ao := by
  obtain ⟨hw, hL, hfits, hK, hT, hfit, hph, hG, -⟩ := hc
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE5 : gvE2 L B + gvT B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega
  have hE : GvS3cE2 w L B ph lb dd := by
    intro i
    have e2 := h2 i
    have e1 := h1 i
    refine ⟨by simp only [e2, e1], by simp only [e2, e1], by simp only [e2, e1],
      by simp only [e2, e1]; exact (hG.1 i).1, by simp only [e2, e1], by simp only [e2, e1],
      by simp only [e2, e1]⟩
  have hdd : ∀ c y, GvPar w L B (ph * gvPhi B) c y → dd c = dd y + 1 :=
    fun c y h => ((hf c).2.2.2 y h).2
  have hInv : ∀ s, s ≤ gvT B → GvS3cInv w L B ph lb dd (ph * gvPhi B + (gvE2 L B + s)) s := by
    intro s
    induction s with
    | zero =>
      intro _ y
      rw [Nat.add_zero]
      refine ⟨gvS3c_fr_refl _, fun hd => ?_, fun hn => ?_⟩
      · rw [(hE y).2.2.2.2.2.2] at hd; exact Bool.noConfusion hd
      · have := (hf y).2.1; omega
    | succ s ihs =>
      intro hs
      have h := gvS3c_step w L B hL hfits hfit ph hph lb dd hE hdd s _ (by omega) rfl
        (ihs (by omega))
      have he : ph * gvPhi B + (gvE2 L B + (s + 1)) = ph * gvPhi B + (gvE2 L B + s) + 1 := by
        omega
      rw [he]; exact h
  have hI := hInv (gvT B) le_rfl
  have he3 : ph * gvPhi B + (gvE2 L B + gvT B) = ph * gvPhi B + gvE3 L B := rfl
  rw [he3] at hI
  have hdone : ∀ i, (gvSt w L B (ph * gvPhi B + gvE3 L B) i).done = true :=
    fun i => (hI i).2.2 (by have := (hf i).2.1; omega)
  refine ⟨gvS3cAW w L B ph lb, fun i => (gvSt w L B (ph * gvPhi B + gvE3 L B) i).aport,
    fun i => (gvSt w L B (ph * gvPhi B + gvE3 L B) i).aopen, fun i => ?_, fun i => ?_⟩
  · obtain ⟨-, ⟨a2, a3⟩, a4, -⟩ := (hI i).2.1 (hdone i)
    exact ⟨fun j hj => gvS3cAW_le w L B ph lb hj, gvS3cAW_att w L B ph lb i, a2, a3, a4⟩
  · obtain ⟨a1, -⟩ := (hI i).2.1 (hdone i)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, f14⟩ := (hI i).1
    have hok : (gvSt w L B (ph * gvPhi B + gvE3 L B) i).ok = false := f14.trans (hE i).2.2.2.1
    obtain ⟨hq, -⟩ := gvS3c_dm hΦ ph (gvE3 L B) (by unfold gvE3; omega)
    obtain ⟨hclk, -, -, -⟩ :=
      gvS3c_act w L B hL hfit _ (by rw [hq]; exact hph) i (hfits i) hok
    refine ⟨(gvSt w L B (ph * gvPhi B + gvE3 L B) i).cnt,
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).sdeg,
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).mdeg,
      (gvSt w L B (ph * gvPhi B + gvE3 L B) i).mlab, ?_⟩
    refine (gvS3c_eta _ _ (hI i).1).trans ?_
    rw [hclk, hdone i, a1]


end MobilityMatters.Survey.BfsAgents.DispersedAbs
