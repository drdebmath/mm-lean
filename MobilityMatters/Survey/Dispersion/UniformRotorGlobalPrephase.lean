module

public import MobilityMatters.Survey.Dispersion.UniformRotorGlobal
public import MobilityMatters.Survey.Dispersion.Shared.MacRankofInj
public import MobilityMatters.Survey.Dispersion.Shared.DupMacOthersEq

@[expose] public section

/-!
# The pre-phase of the global-view rotor program computes the node tags (hub task 1648, subtask 3103)

After the `2k` rounds of the pre-phase every agent is back at its start, its rotor memory is untouched, the clocks read `2k`, no flag is up, and every tag is the largest label at the agent's node (`GRun.Good R (2k) 0`).

| Statement | Lean name | Status |
|---|---|---|
| pre-phase: after `2k` rounds every agent is home with unchanged rotor memory, `Good (2k) 0` | `GRun.prephase` | PROVED |

`#print axioms GRun.prephase`: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorGlobal

open Classical
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor

/-- The lights of the others in the global view: every agent but `i`. -/
theorem others_eq {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) :
    (gview G pos lt i).others = (Finset.univ.filter fun a => a ≠ i).val.map lt :=
  MobilityMatters.Survey.Dispersion.Shared.others_eq G pos lt i

/-- An even round `2r` of the pre-phase (the departure of the prober of rank `r`). -/
theorem gcore_even {D : ℕ} (v : GView D) (K r : ℕ) (g : GReg) (hg : rg v.own = g)
    (hK : vteam v = K) (hc : g.clock = 2 * r) (hr : r < K) :
    (gcore D v).1 = v.own.mem ∧ (gcore D v).2.1.clock = 2 * r + 1 ∧
    (gcore D v).2.1.cnt = v.extra ∧ (gcore D v).2.1.joined = g.joined ∧
    (r = 0 → (gcore D v).2.1.tag = gkey v.own) ∧ (r ≠ 0 → (gcore D v).2.1.tag = g.tag) ∧
    (∀ h : vrank v = r ∧ 0 < v.degree ∧ 0 < D, (gcore D v).2.1.mv = true ∧
      (gcore D v).2.1.ret = (v.arrival ⟨0, h.2.2⟩).val ∧
      (gcore D v).2.2 = .leave ⟨0, h.2.2⟩) ∧
    (¬ (vrank v = r ∧ 0 < v.degree ∧ 0 < D) →
      (gcore D v).2.1.mv = g.mv ∧ (gcore D v).2.2 = .stay) := by
  subst hg
  have h1 : 2 * r < 2 * K := by omega
  have h2 : 2 * r % 2 = 0 := by omega
  have h3 : 2 * r / 2 = r := by omega
  have h4 : nextClock K (2 * r) = 2 * r + 1 := by
    unfold nextClock; split_ifs <;> omega
  have h5 : (2 * r = 0) = (r = 0) := propext (by omega)
  unfold gcore
  simp only [hK, hc, h1, h2, h3, h4, h5, ↓reduceIte]
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hv : vrank v = 0 <;> by_cases hd : 0 < v.degree ∧ 0 < D <;> simp [hv, hd]
  · by_cases hv : vrank v = r <;> by_cases hd : 0 < v.degree ∧ 0 < D <;> simp [hr0, hv, hd]

/-- An odd round `2r + 1` of the pre-phase (the return of the prober of rank `r`). -/
theorem gcore_odd {D : ℕ} (v : GView D) (K r : ℕ) (g : GReg) (hg : rg v.own = g)
    (hK : vteam v = K) (hc : g.clock = 2 * r + 1) (hr : r < K) :
    (gcore D v).1 = v.own.mem ∧ (gcore D v).2.1.clock = 2 * r + 2 ∧
    (gcore D v).2.1.joined = g.joined ∧
    (vrank v = r → (gcore D v).2.1.tag = g.tag ∧ (gcore D v).2.1.mv = false ∧
      (∀ q, g.mv = true → toPort D g.ret = some q → (gcore D v).2.2 = .leave q) ∧
      (g.mv = false → (gcore D v).2.2 = .stay)) ∧
    (vrank v ≠ r → (gcore D v).2.1.mv = g.mv ∧ (gcore D v).2.2 = .stay ∧
      (v.extra < g.cnt → (gcore D v).2.1.tag = max g.tag (mvKey v)) ∧
      (¬ v.extra < g.cnt → (gcore D v).2.1.tag = g.tag)) := by
  subst hg
  have h1 : 2 * r + 1 < 2 * K := by omega
  have h2 : (2 * r + 1) % 2 = 1 := by omega
  have h3 : (2 * r + 1) / 2 = r := by omega
  have h4 : nextClock K (2 * r + 1) = 2 * r + 2 := by
    unfold nextClock; split_ifs <;> omega
  unfold gcore
  simp only [hK, hc, h1, h2, h3, h4, Nat.add_one_ne_zero, ↓reduceIte]
  by_cases hv : vrank v = r
  · by_cases hm : (rg v.own).mv = true
    · cases htp : toPort D (rg v.own).ret with
      | none => simp [hv, hm]
      | some q0 => simp [hv, hm]
    · simp [hv, hm]
  · by_cases he : v.extra < (rg v.own).cnt <;> simp [hv, he]

namespace GRun

variable {n D k : ℕ} (R : GRun n D k)

/-- The tag key of the light of agent `a` at time `t` is the label of `a`: the key a light shows is its agent's label, which is constant over the run. Used to read tags and ranks off global views. -/
theorem gkey_lt (t : ℕ) (a : Fin k) : gkey (R.lt t a) = R.lab a := by
  unfold gkey; rw [R.label_eq]; rfl

/-- In the global view of agent `i` at any time the team size equals `k`: the `k - 1` other lights plus `i` itself. Supplies the hypothesis `vteam v = K` of `gcore_even` and `gcore_odd`. -/
theorem vteam_eq (P : Fin k → Fin n) (t : ℕ) (i : Fin k) :
    vteam (gview R.G P (R.lt t) i) = k := by
  unfold vteam
  rw [others_eq, Multiset.card_map, ← Finset.card_def, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have := R.hk
  omega

/-- The rank of agent `i` computed from its global view equals `R.rankOf i`, the number of agents with a smaller label. Links the view-level rank used by `gcore` to the run-level rank used in the pre-phase invariant. -/
theorem vrank_eq (P : Fin k → Fin n) (t : ℕ) (i : Fin k) :
    vrank (gview R.G P (R.lt t) i) = R.rankOf i := by
  unfold vrank rankOf
  rw [others_eq, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    ← Finset.card_def, Finset.filter_filter]
  apply congrArg Finset.card
  ext a
  have hown : gkey (gview R.G P (R.lt t) i).own = R.lab i := R.gkey_lt t i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, R.gkey_lt, hown]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun hai => ?_, h⟩
    subst hai
    exact lt_irrefl _ h

/-- The largest key among the other agents whose moving flag is up, as computed from the global view, is the supremum of the labels of those agents. Used in `pinv_succ` to identify the new tag after a probe returns. -/
theorem mvKey_eq (P : Fin k → Fin n) (t : ℕ) (i : Fin k) :
    mvKey (gview R.G P (R.lt t) i) =
      ((Finset.univ.filter fun a => a ≠ i).filter
        fun a => (rg (R.lt t a)).mv = true).sup R.lab := by
  unfold mvKey
  rw [others_eq, Multiset.filter_map, Multiset.map_map, Finset.sup_def, Finset.filter_val]
  simp only [Function.comp_def, R.gkey_lt, Finset.filter_val]

/-- One-round unfolding of a global run: the next position, memory and rotor register of agent `i` are given by `moveTo` and the components of `gcore` applied to its global view at time `t`. Used by `pre_mid` and `pinv_succ` to turn `gcore_even` and `gcore_odd` into statements about the run. -/
theorem step' (t : ℕ) (i : Fin k) :
    R.pos (t + 1) i = moveTo R.G (R.pos t i) (gcore D (gview R.G (R.pos t) (R.lt t) i)).2.2 ∧
    (R.lt (t + 1) i).mem = (gcore D (gview R.G (R.pos t) (R.lt t) i)).1 ∧
    rg (R.lt (t + 1) i) = (gcore D (gview R.G (R.pos t) (R.lt t) i)).2.1 :=
  MobilityMatters.Survey.Dispersion.Shared.GRun.step' R t i

theorem rankOf_lt (a : Fin k) : R.rankOf a < k :=
  MobilityMatters.Survey.Dispersion.Shared.GRun.rankOf_lt R a

theorem rankOf_inj {a b : Fin k} (h : R.rankOf a = R.rankOf b) : a = b := by
  exact MobilityMatters.Survey.Dispersion.Shared.rank_inj_of_lab R.lab R.hlab h

/-- The agents whose labels the tag of `i` holds after the probes `0 … r-1`. -/
noncomputable def preSet (r : ℕ) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun a => R.pos 0 a = R.pos 0 i ∧ (a = i ∨ R.rankOf a < r)

/-- The agent `i` leaves in the probe `r`. -/
def Leaves (r : ℕ) (i : Fin k) : Prop :=
  R.rankOf i = r ∧ 0 < R.G.degree (R.pos 0 i) ∧ 0 < D

/-- The invariant of the pre-phase at the time `2r`. -/
def PInv (r : ℕ) : Prop :=
  ∀ i, R.pos (2 * r) i = R.pos 0 i ∧ (R.lt (2 * r) i).mem = (R.lt 0 i).mem ∧
    (rg (R.lt (2 * r) i)).clock = 2 * r ∧ (rg (R.lt (2 * r) i)).mv = false ∧
    (rg (R.lt (2 * r) i)).joined = false ∧
    (r = 0 ∨ (rg (R.lt (2 * r) i)).tag = (R.preSet r i).sup R.lab)

theorem preSet_zero (i : Fin k) : (R.preSet 0 i).sup R.lab = R.lab i := by
  have : R.preSet 0 i = {i} := by
    ext a
    simp only [preSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Nat.not_lt_zero, or_false]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [this, Finset.sup_singleton]

theorem preSet_succ_none {r : ℕ} {i : Fin k}
    (hnone : ∀ a, R.pos 0 a = R.pos 0 i → R.rankOf a = r → a = i) :
    R.preSet (r + 1) i = R.preSet r i := by
  ext a
  simp only [preSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, ha | ha⟩
    · exact ⟨hp, Or.inl ha⟩
    · by_cases har : R.rankOf a < r
      · exact ⟨hp, Or.inr har⟩
      · exact ⟨hp, Or.inl (hnone a hp (by omega))⟩
  · rintro ⟨hp, ha | ha⟩
    · exact ⟨hp, Or.inl ha⟩
    · exact ⟨hp, Or.inr (by omega)⟩

theorem preSet_succ_ins {r : ℕ} {i p : Fin k} (hp : R.rankOf p = r)
    (hpi : R.pos 0 p = R.pos 0 i) :
    R.preSet (r + 1) i = insert p (R.preSet r i) := by
  ext a
  simp only [preSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hb | hb⟩
    · exact Or.inr ⟨ha, Or.inl hb⟩
    · by_cases har : R.rankOf a < r
      · exact Or.inr ⟨ha, Or.inr har⟩
      · left; exact R.rankOf_inj (by omega)
  · rintro (rfl | ⟨ha, hb | hb⟩)
    · exact ⟨hpi, Or.inr (by omega)⟩
    · exact ⟨ha, Or.inl hb⟩
    · exact ⟨ha, Or.inr (by omega)⟩

theorem preSet_k (i : Fin k) :
    R.preSet k i = Finset.univ.filter fun a => R.pos 0 a = R.pos 0 i := by
  ext a
  simp only [preSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inr (R.rankOf_lt a)⟩⟩

theorem pinv_zero : R.PInv 0 := by
  intro i
  refine ⟨by simp, by simp, ?_, ?_, ?_, Or.inl rfl⟩ <;> simp [R.hlt0, rg, GReg.init]

/-- The state at the time `2r + 1`, in the middle of the probe `r`. -/
theorem pre_mid {r : ℕ} (hr : r < k) (hI : R.PInv r) (i : Fin k) :
    (R.lt (2 * r + 1) i).mem = (R.lt 0 i).mem ∧ (rg (R.lt (2 * r + 1) i)).clock = 2 * r + 1 ∧
    (rg (R.lt (2 * r + 1) i)).cnt = (Finset.univ.filter fun a => R.pos 0 a = R.pos 0 i).card ∧
    (rg (R.lt (2 * r + 1) i)).joined = false ∧
    (rg (R.lt (2 * r + 1) i)).tag = (R.preSet r i).sup R.lab ∧
    (∀ h : R.Leaves r i, (rg (R.lt (2 * r + 1) i)).mv = true ∧
      (rg (R.lt (2 * r + 1) i)).ret = (R.G.rev (R.pos 0 i) ⟨0, h.2.2⟩).val ∧
      R.pos (2 * r + 1) i = R.G.nbr (R.pos 0 i) ⟨0, h.2.2⟩) ∧
    (¬ R.Leaves r i → (rg (R.lt (2 * r + 1) i)).mv = false ∧ R.pos (2 * r + 1) i = R.pos 0 i) := by
  have hP : R.pos (2 * r) = R.pos 0 := funext fun a => (hI a).1
  obtain ⟨-, hm, hc, hmv, hj, htag⟩ := hI i
  obtain ⟨s1, s2, s3⟩ := R.step' (2 * r) i
  have hv := gcore_even (gview R.G (R.pos (2 * r)) (R.lt (2 * r)) i) k r
    (rg (R.lt (2 * r) i)) rfl (R.vteam_eq _ _ _) hc hr
  rw [R.vrank_eq, ← s2, ← s3] at hv
  rw [hP] at s1 hv
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hv
  refine ⟨e1.trans hm, e2, e3, e4.trans hj, ?_, ?_, ?_⟩
  · by_cases h0 : r = 0
    · rw [e5 h0, h0, R.preSet_zero]
      exact R.gkey_lt _ _
    · exact (e6 h0).trans (htag.resolve_left h0)
  · intro h
    obtain ⟨m1, m2, m3⟩ := e7 ⟨h.1, h.2.1, h.2.2⟩
    refine ⟨m1, m2, ?_⟩
    rw [s1, m3]
    rfl
  · intro h
    obtain ⟨m1, m2⟩ := e8 (fun h' => h ⟨h'.1, h'.2.1, h'.2.2⟩)
    refine ⟨m1.trans hmv, ?_⟩
    rw [s1, m2]
    rfl

theorem pinv_succ {r : ℕ} (hr : r < k) (hI : R.PInv r) : R.PInv (r + 1) := by
  have M := R.pre_mid hr hI
  have hQ : ∀ a, ¬ R.Leaves r a → R.pos (2 * r + 1) a = R.pos 0 a :=
    fun a h => ((M a).2.2.2.2.2.2 h).2
  have hmvL : ∀ a, (rg (R.lt (2 * r + 1) a)).mv = true ↔ R.Leaves r a := by
    intro a
    by_cases h : R.Leaves r a
    · simp [h, ((M a).2.2.2.2.2.1 h).1]
    · simp [h, ((M a).2.2.2.2.2.2 h).1]
  intro i
  have e : 2 * (r + 1) = 2 * r + 1 + 1 := by ring
  rw [e]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := M i
  obtain ⟨s1, s2, s3⟩ := R.step' (2 * r + 1) i
  have hv := gcore_odd (gview R.G (R.pos (2 * r + 1)) (R.lt (2 * r + 1)) i) k r
    (rg (R.lt (2 * r + 1) i)) rfl (R.vteam_eq _ _ _) m2 hr
  rw [R.vrank_eq, R.mvKey_eq, ← s2, ← s3] at hv
  obtain ⟨o1, o2, o3, o4, o5⟩ := hv
  have hmem : (R.lt (2 * r + 1 + 1) i).mem = (R.lt 0 i).mem := o1.trans m1
  have hclk : (rg (R.lt (2 * r + 1 + 1) i)).clock = 2 * r + 1 + 1 := by rw [o2]
  have hj : (rg (R.lt (2 * r + 1 + 1) i)).joined = false := o3.trans m4
  by_cases hri : R.rankOf i = r
  · obtain ⟨t1, t2, t3, t4⟩ := o4 hri
    refine ⟨?_, hmem, hclk, t2, hj, Or.inr ?_⟩
    · by_cases hL : R.Leaves r i
      · obtain ⟨l1, l2, l3⟩ := m6 hL
        have htp : toPort D (rg (R.lt (2 * r + 1) i)).ret =
            some (R.G.rev (R.pos 0 i) ⟨0, hL.2.2⟩) := by
          rw [l2]; unfold toPort; simp
        rw [s1, t3 _ l1 htp, l3]
        exact R.G.rev_spec _ _ hL.2.1
      · obtain ⟨l1, l2⟩ := m7 hL
        rw [s1, t4 l1, l2]
        rfl
    · rw [t1, m5, R.preSet_succ_none]
      intro a _ ha
      exact R.rankOf_inj (ha.trans hri.symm)
  · obtain ⟨t1, t2, t3, t4⟩ := o5 hri
    have hnL : ¬ R.Leaves r i := fun h => hri h.1
    obtain ⟨l1, l2⟩ := m7 hnL
    have hpos : R.pos (2 * r + 1 + 1) i = R.pos 0 i := by
      rw [s1, t2, l2]
      rfl
    refine ⟨hpos, hmem, hclk, t1.trans l1, hj, Or.inr ?_⟩
    by_cases hex : ∃ p, R.Leaves r p ∧ R.pos 0 p = R.pos 0 i
    · obtain ⟨p, hpL, hpp⟩ := hex
      have hpi : p ≠ i := fun h => hri (h ▸ hpL.1)
      have hQp : R.pos (2 * r + 1) p ≠ R.pos 0 i := by
        rw [((M p).2.2.2.2.2.1 hpL).2.2, ← hpp]
        exact R.hloop _ _ hpL.2.1
      have hlt : (gview R.G (R.pos (2 * r + 1)) (R.lt (2 * r + 1)) i).extra <
          (rg (R.lt (2 * r + 1) i)).cnt := by
        rw [m3]
        show (Finset.univ.filter fun a => R.pos (2 * r + 1) a = R.pos (2 * r + 1) i).card < _
        rw [l2]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp [hpp], by simp [hQp]⟩
        · intro a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro ha
          by_cases haL : R.Leaves r a
          · have : a = p := R.rankOf_inj (haL.1.trans hpL.1.symm)
            subst this
            exact absurd ha hQp
          · rw [← hQ a haL]
            exact ha
      rw [t3 hlt, m5, R.preSet_succ_ins hpL.1 hpp, Finset.sup_insert]
      have hset : ((Finset.univ.filter fun a => a ≠ i).filter
          fun a => (rg (R.lt (2 * r + 1) a)).mv = true) = {p} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmvL]
        constructor
        · rintro ⟨_, ha⟩
          exact R.rankOf_inj (ha.1.trans hpL.1.symm)
        · rintro rfl
          exact ⟨hpi, hpL⟩
      rw [hset, Finset.sup_singleton, max_comm]
    · simp only [not_exists, not_and] at hex
      have hnlt : ¬ (gview R.G (R.pos (2 * r + 1)) (R.lt (2 * r + 1)) i).extra <
          (rg (R.lt (2 * r + 1) i)).cnt := by
        rw [m3]
        show ¬ (Finset.univ.filter fun a => R.pos (2 * r + 1) a = R.pos (2 * r + 1) i).card < _
        rw [l2, not_lt]
        apply Finset.card_le_card
        intro a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro ha
        have : ¬ R.Leaves r a := fun h => hex a h ha
        rw [hQ a this]
        exact ha
      rw [t4 hnlt, m5, R.preSet_succ_none]
      intro a ha har
      by_contra hai
      have hdp : 0 < R.G.degree (R.pos 0 a) := by
        rcases R.hdeg (R.pos 0 a) with h1 | h1
        · exact absurd (Fin.ext (by have := a.isLt; have := i.isLt; omega)) hai
        · exact h1
      exact hex a ⟨har, hdp, lt_of_lt_of_le hdp (R.G.degree_le _)⟩ ha

theorem pinv (r : ℕ) (h : r ≤ k) : R.PInv r := by
  induction r with
  | zero => exact R.pinv_zero
  | succ r ih => exact R.pinv_succ (by omega) (ih (by omega))

theorem prephase : R.Good (2 * k) 0 ∧
    ∀ i, R.pos (2 * k) i = R.pos 0 i ∧ (R.lt (2 * k) i).mem = (R.lt 0 i).mem := by
  have hI := R.pinv k le_rfl
  have hP : R.pos (2 * k) = R.pos 0 := funext fun a => (hI a).1
  refine ⟨fun i => ?_, fun i => ⟨(hI i).1, (hI i).2.1⟩⟩
  obtain ⟨-, -, hc, hmv, hj, htag⟩ := hI i
  have hk0 : k ≠ 0 := by have := R.hk; omega
  refine ⟨by rw [hc]; ring, hmv, hj, ?_⟩
  rw [htag.resolve_left hk0, R.preSet_k, tagOf, hP]

end GRun

end MobilityMatters.Survey.Dispersion.UniformRotorGlobal
