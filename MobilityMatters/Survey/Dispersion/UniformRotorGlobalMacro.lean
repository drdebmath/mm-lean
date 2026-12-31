module

public import MobilityMatters.Survey.Dispersion.UniformRotorGlobal
public import MobilityMatters.Survey.Dispersion.Shared.MacRankofInj
public import MobilityMatters.Survey.Dispersion.Shared.DupMacOthersEq

@[expose] public section

/-!
# One macro-step of the global-view rotor program is one rotor-router step of the designated agent (hub task 1648, stub)

From a `Good` state at the start of macro-step `m`, three global rounds later the state is `Good` for `(m+1) % k`, only the agent of rank `m` has moved (in the first round) and its rotor memory and position are those of `UniformRotor.rule` applied to its co-located memories (`Oview`); every other agent keeps its position and rotor memory.
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorGlobal

open Classical
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor

/-- The lights of the others in the global view: every agent but `i`.
Thin application of `MobilityMatters.Survey.Dispersion.Shared.others_eq` (hub task 7767). -/
theorem mac_others_eq {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) :
    (gview G pos lt i).others = (Finset.univ.filter fun a => a ≠ i).val.map lt :=
  MobilityMatters.Survey.Dispersion.Shared.others_eq G pos lt i

/-- A supremum over a filter of the others is a supremum over the other agents. -/
theorem mac_sup_others {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) (q : GMem D → Prop) [DecidablePred q]
    (f : GMem D → ℕ) :
    (((gview G pos lt i).others.filter q).map f).sup =
      ((Finset.univ.filter fun a => a ≠ i).filter fun a => q (lt a)).sup (fun a => f (lt a)) := by
  rw [mac_others_eq, Multiset.filter_map, Multiset.map_map, Finset.sup_def, Finset.filter_val]
  rfl

/-- The node sets after one agent `d` moved: `d` is inserted at its new node and erased
elsewhere. -/
theorem mac_filter_upd {n k : ℕ} (P1 P : Fin k → Fin n) (d : Fin k)
    (h : ∀ b, b ≠ d → P1 b = P b) (x : Fin n) :
    (Finset.univ.filter fun a => P1 a = x) =
      if P1 d = x then insert d (Finset.univ.filter fun a => P a = x)
      else (Finset.univ.filter fun a => P a = x).erase d := by
  ext b
  by_cases hb : b = d
  · subst hb; split_ifs with hx <;> simp [hx]
  · split_ifs with hx <;> simp [hb, h b hb]

/-- A node holding one agent has its label as tag. -/
theorem mac_tagOf_single {n k : ℕ} (P : Fin k → Fin n) (lab : Fin k → ℕ) (i : Fin k)
    (h : (Finset.univ.filter fun a => P a = P i).card = 1) : tagOf P lab i = lab i := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hi : i ∈ (Finset.univ.filter fun a => P a = P i) := by simp
  rw [ha, Finset.mem_singleton] at hi
  unfold tagOf; rw [ha, hi, Finset.sup_singleton]

/-- If an action `a` takes an agent at node `v` to a different node (`moveTo G v a ≠ v`), then `a` is a leaving action (`isLeave a = true`). Proved by case analysis on `a`. -/
theorem mac_isLeave_of_ne {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n)
    (a : AgentAct (Fin D)) (h : moveTo G v a ≠ v) : isLeave a = true := by
  cases a <;> simp_all [moveTo, isLeave]

/-- Sub-step `0` of a macro-step: the designated agent applies the rotor rule. -/
theorem mac_gcore_s0 {D : ℕ} (v : GView D) (K m : ℕ) (hK : vteam v = K)
    (hc : (rg v.own).clock = 2 * K + 3 * m) (hm : m < K) :
    (gcore D v).2.1.clock = 2 * K + 3 * m + 1 ∧ (gcore D v).2.1.cnt = v.extra ∧
    (gcore D v).2.1.tag = (rg v.own).tag ∧ (gcore D v).2.1.joined = (rg v.own).joined ∧
    (vrank v = m → (gcore D v).1 = (rule D v.degree (proj v.own) (Oview v)).1.mem ∧
      (gcore D v).2.1.mv = isLeave (rule D v.degree (proj v.own) (Oview v)).2 ∧
      (gcore D v).2.2 = (rule D v.degree (proj v.own) (Oview v)).2) ∧
    (vrank v ≠ m → (gcore D v).1 = v.own.mem ∧ (gcore D v).2.1.mv = (rg v.own).mv ∧
      (gcore D v).2.2 = .stay) := by
  have h1 : ¬ (2 * K + 3 * m < 2 * K) := by omega
  have h2 : (2 * K + 3 * m - 2 * K) / 3 = m := by omega
  have h3 : (2 * K + 3 * m - 2 * K) % 3 = 0 := by omega
  have h4 : nextClock K (2 * K + 3 * m) = 2 * K + 3 * m + 1 := by
    unfold nextClock; split_ifs <;> omega
  unfold gcore
  simp only [hK, hc, h1, h2, h3, h4, ↓reduceIte]
  by_cases hv : vrank v = m
  · simp [hv]
  · simp [hv]

/-- Sub-step `1`: the agents whose count dropped recompute their tag, those whose count rose
mark themselves joined. -/
theorem mac_gcore_s1 {D : ℕ} (v : GView D) (K m : ℕ) (hK : vteam v = K)
    (hc : (rg v.own).clock = 2 * K + 3 * m + 1) (hm : m < K) :
    (gcore D v).1 = v.own.mem ∧ (gcore D v).2.2 = .stay ∧
    (gcore D v).2.1.clock = 2 * K + 3 * m + 2 ∧ (gcore D v).2.1.cnt = v.extra ∧
    (gcore D v).2.1.mv = (rg v.own).mv ∧
    (vrank v = m → (gcore D v).2.1.tag = (rg v.own).tag ∧
      (gcore D v).2.1.joined = (rg v.own).joined) ∧
    (vrank v ≠ m → v.extra < (rg v.own).cnt →
      (gcore D v).2.1.tag = max (((v.others.filter fun l =>
          (rg l).tag = (rg v.own).tag ∧ (rg l).mv = false).map gkey).sup) (gkey v.own) ∧
      (gcore D v).2.1.joined = (rg v.own).joined) ∧
    (vrank v ≠ m → ¬ v.extra < (rg v.own).cnt → (rg v.own).cnt < v.extra →
      (gcore D v).2.1.tag = (rg v.own).tag ∧ (gcore D v).2.1.joined = true) ∧
    (vrank v ≠ m → ¬ v.extra < (rg v.own).cnt → ¬ (rg v.own).cnt < v.extra →
      (gcore D v).2.1.tag = (rg v.own).tag ∧ (gcore D v).2.1.joined = (rg v.own).joined) := by
  have h1 : ¬ (2 * K + 3 * m + 1 < 2 * K) := by omega
  have h2 : (2 * K + 3 * m + 1 - 2 * K) / 3 = m := by omega
  have h3 : (2 * K + 3 * m + 1 - 2 * K) % 3 = 1 := by omega
  have h4 : nextClock K (2 * K + 3 * m + 1) = 2 * K + 3 * m + 2 := by
    unfold nextClock; split_ifs <;> omega
  unfold gcore
  simp only [hK, hc, h1, h2, h3, h4, ↓reduceIte]
  by_cases hv : vrank v = m
  · simp [hv]
  · by_cases he : v.extra < (rg v.own).cnt
    · simp [hv, he]
    · by_cases he' : (rg v.own).cnt < v.extra
      · simp [hv, he, he']
      · simp [hv, he, he']

/-- Sub-step `2`: the walker and the joined agents agree on the new tag. -/
theorem mac_gcore_s2 {D : ℕ} (v : GView D) (K m : ℕ) (hK : vteam v = K)
    (hc : (rg v.own).clock = 2 * K + 3 * m + 2) (_hm : m < K) :
    (gcore D v).1 = v.own.mem ∧ (gcore D v).2.2 = .stay ∧
    (gcore D v).2.1.clock = nextClock K (2 * K + 3 * m + 2) ∧
    (vrank v = m → (gcore D v).2.1.mv = false ∧ (gcore D v).2.1.joined = (rg v.own).joined ∧
      ((rg v.own).mv = false → (gcore D v).2.1.tag = (rg v.own).tag) ∧
      ((rg v.own).mv = true → v.extra = 1 → (gcore D v).2.1.tag = gkey v.own) ∧
      ((rg v.own).mv = true → v.extra ≠ 1 → (∃ l ∈ v.others, (rg l).joined = true) →
        (gcore D v).2.1.tag = max (((v.others.filter fun l => (rg l).joined = true).map
          fun l => (rg l).tag).sup) (gkey v.own)) ∧
      ((rg v.own).mv = true → v.extra ≠ 1 → ¬ (∃ l ∈ v.others, (rg l).joined = true) →
        (gcore D v).2.1.tag = (rg v.own).tag)) ∧
    (vrank v ≠ m → (gcore D v).2.1.mv = (rg v.own).mv ∧ (gcore D v).2.1.joined = false ∧
      ((rg v.own).joined = true → (gcore D v).2.1.tag = max (rg v.own).tag (mvKey v)) ∧
      ((rg v.own).joined = false → (gcore D v).2.1.tag = (rg v.own).tag)) := by
  have h1 : ¬ (2 * K + 3 * m + 2 < 2 * K) := by omega
  have h2 : (2 * K + 3 * m + 2 - 2 * K) / 3 = m := by omega
  have h3 : (2 * K + 3 * m + 2 - 2 * K) % 3 = 2 := by omega
  unfold gcore
  simp only [hK, hc, h1, h2, h3, ↓reduceIte]
  by_cases hv : vrank v = m
  · by_cases hmv : (rg v.own).mv = true
    · by_cases he : v.extra = 1
      · simp [hv, hmv, he]
      · by_cases hex : ∃ l ∈ v.others, (rg l).joined = true
        · simp only [hv, hmv, he, hex, ↓reduceIte]
          simp
        · simp only [hv, hmv, he, hex, ↓reduceIte]
          simp
    · simp at hmv
      simp [hv, hmv]
  · by_cases hj : (rg v.own).joined = true
    · simp [hv, hj]
    · simp at hj
      simp [hv, hj]

namespace GRun

variable {n D k : ℕ} (R : GRun n D k)

/-- The key of the global memory of agent `a` at any round `t` is its fixed label `R.lab a` (the label never changes, by `R.label_eq`). -/
theorem mac_gkey (t : ℕ) (a : Fin k) : gkey (R.lt t a) = R.lab a := by
  unfold gkey; rw [R.label_eq]; rfl

/-- In the global view of agent `i` for any positions `P` at round `t`, the team size `vteam` (the number of other agents plus one) is `k`, since the others are all agents but `i`. -/
theorem mac_vteam (P : Fin k → Fin n) (t : ℕ) (i : Fin k) :
    vteam (gview R.G P (R.lt t) i) = k := by
  unfold vteam
  rw [mac_others_eq, Multiset.card_map, ← Finset.card_def, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have := R.hk
  omega

/-- The rank `vrank` computed from the global view of agent `i` (the number of others with a smaller key) equals `R.rankOf i`, the number of agents with a smaller label, for any positions `P` at round `t`. -/
theorem mac_vrank (P : Fin k → Fin n) (t : ℕ) (i : Fin k) :
    vrank (gview R.G P (R.lt t) i) = R.rankOf i := by
  unfold vrank rankOf
  rw [mac_others_eq, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    ← Finset.card_def, Finset.filter_filter]
  apply congrArg Finset.card
  ext a
  have hown : gkey (gview R.G P (R.lt t) i).own = R.lab i := R.mac_gkey t i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, R.mac_gkey,
    hown]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun hai => ?_, h⟩
    subst hai
    exact lt_irrefl _ h

/-- One-round unfolding of the run: the position, the rotor memory part (`.mem`) and the register `rg` of agent `i` at round `t + 1` are those given by the action, memory and register returned by `gcore D` on its global view at round `t`. -/
theorem mac_step (t : ℕ) (i : Fin k) :
    R.pos (t + 1) i = moveTo R.G (R.pos t i) (gcore D (gview R.G (R.pos t) (R.lt t) i)).2.2 ∧
    (R.lt (t + 1) i).mem = (gcore D (gview R.G (R.pos t) (R.lt t) i)).1 ∧
    rg (R.lt (t + 1) i) = (gcore D (gview R.G (R.pos t) (R.lt t) i)).2.1 :=
  MobilityMatters.Survey.Dispersion.Shared.GRun.step' R t i

/-- Every rank is below the number of agents: `R.rankOf a < k`, since the agents with a smaller label form a proper subset of all agents (it misses `a`). -/
theorem mac_rankOf_lt (a : Fin k) : R.rankOf a < k :=
  MobilityMatters.Survey.Dispersion.Shared.GRun.rankOf_lt R a

/-- Ranks are injective: if `R.rankOf a = R.rankOf b` then `a = b`. A strictly smaller label gives a strictly smaller rank, and labels are injective (`R.hlab`). -/
theorem mac_rankOf_inj {a b : Fin k} (h : R.rankOf a = R.rankOf b) : a = b := by
  exact MobilityMatters.Survey.Dispersion.Shared.rank_inj_of_lab R.lab R.hlab h

/-- Every value `m < k` is the rank of some agent: `rankOf` is an injective map `Fin k → Fin k` (`mac_rankOf_lt`, `mac_rankOf_inj`), hence surjective. -/
theorem mac_exists_rank {m : ℕ} (hm : m < k) : ∃ d, R.rankOf d = m := by
  have hinj : Function.Injective (fun a : Fin k => (⟨R.rankOf a, R.mac_rankOf_lt a⟩ : Fin k)) := by
    intro a b h
    exact R.mac_rankOf_inj (congrArg Fin.val h)
  obtain ⟨d, hd⟩ := Finite.surjective_of_injective hinj ⟨m, hm⟩
  exact ⟨d, congrArg Fin.val hd⟩

/-- Two global memories with equal rotor memory (`.mem`) and equal `label` have the same projection `proj`. -/
theorem mac_proj_eq {x y : GMem D} (h1 : x.mem = y.mem) (h2 : x.label = y.label) :
    proj x = proj y := by
  unfold proj; rw [h1, h2]

/-- Extensionality for `Mem D`: two values with equal `.mem` and equal `.label` fields are equal. -/
theorem mac_mem_ext {x y : Mem D} (h1 : x.mem = y.mem) (h2 : x.label = y.label) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

/-- One macro-step: if `m < k` and the run is `Good` at round `t` for `m`, then three rounds later it is `Good` for `(m + 1) % k`; in rounds `t + 1`, `t + 2`, `t + 3` all agents stay at their round-`t + 3` positions (only the first round moves anyone); the agent of rank `m` has moved as `UniformRotor.rule` dictates on its co-located memories (`Oview`) and its projected memory is the rule's new memory; every other agent keeps its position and projected memory. Proved by following the three sub-steps `mac_gcore_s0`, `mac_gcore_s1`, `mac_gcore_s2` of `gcore`, with no added hypothesis. -/
theorem macroStep {t m : ℕ} (hm : m < k) (hG : R.Good t m) :
    R.Good (t + 3) ((m + 1) % k) ∧
    (∀ i, R.pos (t + 1) i = R.pos (t + 3) i ∧ R.pos (t + 2) i = R.pos (t + 3) i) ∧
    ∀ i, (R.rankOf i = m →
        R.pos (t + 3) i = moveTo R.G (R.pos t i)
          (rule D (R.G.degree (R.pos t i)) (proj (R.lt t i))
            (Oview (gview R.G (R.pos t) (R.lt t) i))).2 ∧
        proj (R.lt (t + 3) i) = (rule D (R.G.degree (R.pos t i)) (proj (R.lt t i))
            (Oview (gview R.G (R.pos t) (R.lt t) i))).1) ∧
      (R.rankOf i ≠ m → R.pos (t + 3) i = R.pos t i ∧ proj (R.lt (t + 3) i) = proj (R.lt t i)) := by
  obtain ⟨d, hd⟩ := R.mac_exists_rank hm
  have hne : ∀ i, i ≠ d → R.rankOf i ≠ m := fun i hi h => hi (R.mac_rankOf_inj (h.trans hd.symm))
  obtain ⟨rl, hrl⟩ : ∃ rl, rl = rule D (R.G.degree (R.pos t d)) (proj (R.lt t d))
      (Oview (gview R.G (R.pos t) (R.lt t) d)) := ⟨_, rfl⟩
  /- Round `t` (sub-step 0). -/
  have hA : ∀ i, (rg (R.lt (t + 1) i)).clock = 2 * k + 3 * m + 1 ∧
      (rg (R.lt (t + 1) i)).cnt = (Finset.univ.filter fun a => R.pos t a = R.pos t i).card ∧
      (rg (R.lt (t + 1) i)).tag = tagOf (R.pos t) R.lab i ∧
      (rg (R.lt (t + 1) i)).joined = false := by
    intro i
    obtain ⟨-, -, h3⟩ := R.mac_step t i
    obtain ⟨c1, c2, c3, c4, -, -⟩ := mac_gcore_s0 (gview R.G (R.pos t) (R.lt t) i) k m
      (R.mac_vteam _ t i) (hG i).1 hm
    rw [h3, c1, c2, c3, c4]
    exact ⟨rfl, rfl, (hG i).2.2.2, (hG i).2.2.1⟩
  have hAd : R.pos (t + 1) d = moveTo R.G (R.pos t d) rl.2 ∧ (R.lt (t + 1) d).mem = rl.1.mem ∧
      (rg (R.lt (t + 1) d)).mv = isLeave rl.2 := by
    obtain ⟨h1, h2, h3⟩ := R.mac_step t d
    obtain ⟨-, -, -, -, c5, -⟩ := mac_gcore_s0 (gview R.G (R.pos t) (R.lt t) d) k m
      (R.mac_vteam _ t d) (hG d).1 hm
    obtain ⟨e1, e2, e3⟩ := c5 (by rw [R.mac_vrank]; exact hd)
    rw [hrl]
    exact ⟨(by rw [h1, e3]; rfl), (by rw [h2, e1]; rfl), (by rw [h3, e2]; rfl)⟩
  have hAo : ∀ i, i ≠ d → R.pos (t + 1) i = R.pos t i ∧ (R.lt (t + 1) i).mem = (R.lt t i).mem ∧
      (rg (R.lt (t + 1) i)).mv = false := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := R.mac_step t i
    obtain ⟨-, -, -, -, -, c6⟩ := mac_gcore_s0 (gview R.G (R.pos t) (R.lt t) i) k m
      (R.mac_vteam _ t i) (hG i).1 hm
    obtain ⟨e1, e2, e3⟩ := c6 (by rw [R.mac_vrank]; exact hne i hi)
    refine ⟨(by rw [h1, e3]; rfl), (by rw [h2, e1]; rfl), ?_⟩
    rw [h3, e2]; exact (hG i).2.1
  have hS : ∀ x, (Finset.univ.filter fun a => R.pos (t + 1) a = x) =
      if R.pos (t + 1) d = x then insert d (Finset.univ.filter fun a => R.pos t a = x)
      else (Finset.univ.filter fun a => R.pos t a = x).erase d :=
    mac_filter_upd _ _ d (fun b hb => (hAo b hb).1)
  have hmvd : R.pos (t + 1) d ≠ R.pos t d → (rg (R.lt (t + 1) d)).mv = true := by
    intro h
    rw [hAd.2.2]
    rw [hAd.1] at h
    exact mac_isLeave_of_ne _ _ _ h
  have hsame : R.pos (t + 1) d = R.pos t d → R.pos (t + 1) = R.pos t := by
    intro h
    funext b
    by_cases hb : b = d
    · rw [hb, h]
    · exact (hAo b hb).1
  /- Round `t + 1` (sub-step 1). -/
  have hB : ∀ i, R.pos (t + 2) i = R.pos (t + 1) i ∧ (R.lt (t + 2) i).mem = (R.lt (t + 1) i).mem ∧
      (rg (R.lt (t + 2) i)).clock = 2 * k + 3 * m + 2 ∧
      (rg (R.lt (t + 2) i)).mv = (rg (R.lt (t + 1) i)).mv := by
    intro i
    obtain ⟨h1, h2, h3⟩ := R.mac_step (t + 1) i
    obtain ⟨c1, c2, c3, -, c5, -⟩ := mac_gcore_s1 (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i) k m
      (R.mac_vteam _ (t + 1) i) (hA i).1 hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · show R.pos (t + 1 + 1) i = _
      rw [h1, c2]; rfl
    · show (R.lt (t + 1 + 1) i).mem = _
      rw [h2, c1]; rfl
    · show (rg (R.lt (t + 1 + 1) i)).clock = _
      rw [h3, c3]
    · show (rg (R.lt (t + 1 + 1) i)).mv = _
      rw [h3, c5]; rfl
  have hBd : (rg (R.lt (t + 2) d)).tag = tagOf (R.pos t) R.lab d ∧
      (rg (R.lt (t + 2) d)).joined = false := by
    obtain ⟨-, -, h3⟩ := R.mac_step (t + 1) d
    obtain ⟨-, -, -, -, -, c6, -⟩ := mac_gcore_s1 (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) d)
      k m (R.mac_vteam _ (t + 1) d) (hA d).1 hm
    obtain ⟨e1, e2⟩ := c6 (by rw [R.mac_vrank]; exact hd)
    refine ⟨?_, ?_⟩
    · show (rg (R.lt (t + 1 + 1) d)).tag = _
      rw [h3, e1]; exact (hA d).2.2.1
    · show (rg (R.lt (t + 1 + 1) d)).joined = _
      rw [h3, e2]; exact (hA d).2.2.2
  have hJ : ∀ i, i ≠ d →
      ((R.pos (t + 1) d ≠ R.pos t d ∧ R.pos t i = R.pos (t + 1) d) →
        (rg (R.lt (t + 2) i)).joined = true ∧
        (rg (R.lt (t + 2) i)).tag = tagOf (R.pos t) R.lab i) ∧
      (¬ (R.pos (t + 1) d ≠ R.pos t d ∧ R.pos t i = R.pos (t + 1) d) →
        (rg (R.lt (t + 2) i)).joined = false ∧
        (rg (R.lt (t + 2) i)).tag = tagOf (R.pos (t + 1)) R.lab i) := by
    intro i hi
    have hpi : R.pos (t + 1) i = R.pos t i := (hAo i hi).1
    obtain ⟨-, -, h3⟩ := R.mac_step (t + 1) i
    have h3' : rg (R.lt (t + 2) i) =
        (gcore D (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i)).2.1 := h3
    obtain ⟨-, -, -, -, -, -, c7, c8, c9⟩ :=
      mac_gcore_s1 (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i) k m
        (R.mac_vteam _ (t + 1) i) (hA i).1 hm
    have hv : vrank (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i) ≠ m := by
      rw [R.mac_vrank]; exact hne i hi
    have hE1 : (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i).extra =
        (Finset.univ.filter fun a => R.pos (t + 1) a = R.pos t i).card := by
      show (Finset.univ.filter fun a => R.pos (t + 1) a = R.pos (t + 1) i).card = _
      rw [hpi]
    have hcnt : (rg (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i).own).cnt =
        (Finset.univ.filter fun a => R.pos t a = R.pos t i).card := (hA i).2.1
    have htg : (rg (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i).own).tag =
        tagOf (R.pos t) R.lab i := (hA i).2.2.1
    have hjn : (rg (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i).own).joined = false :=
      (hA i).2.2.2
    have hown : gkey (gview R.G (R.pos (t + 1)) (R.lt (t + 1)) i).own = R.lab i :=
      R.mac_gkey (t + 1) i
    rw [hE1, hcnt, htg, hjn] at c7 c9
    rw [hE1, hcnt, htg] at c8
    rw [hown] at c7
    have hS' := hS (R.pos t i)
    have hiS : i ∈ (Finset.univ.filter fun a => R.pos t a = R.pos t i) := by simp
    have htag1 : tagOf (R.pos (t + 1)) R.lab i =
        (Finset.univ.filter fun a => R.pos (t + 1) a = R.pos t i).sup R.lab := by
      unfold tagOf; rw [hpi]
    by_cases hmv : R.pos (t + 1) d = R.pos t d
    · -- `d` stayed at its node: nothing changes.
      have hEq : (Finset.univ.filter fun a => R.pos (t + 1) a = R.pos t i) =
          (Finset.univ.filter fun a => R.pos t a = R.pos t i) := by
        rw [hsame hmv]
      have hno : ¬ (R.pos (t + 1) d ≠ R.pos t d ∧ R.pos t i = R.pos (t + 1) d) :=
        fun h => h.1 hmv
      refine ⟨fun h => absurd h hno, fun _ => ?_⟩
      rw [hEq] at c9
      obtain ⟨e1, e2⟩ := c9 hv (lt_irrefl _) (lt_irrefl _)
      rw [h3', e1, e2, htag1, hEq]
      exact ⟨rfl, rfl⟩
    · have hmv1 : ∀ a, (rg (R.lt (t + 1) a)).mv = false ↔ a ≠ d := by
        intro a
        by_cases had : a = d
        · rw [had, hmvd hmv]; simp
        · rw [(hAo a had).2.2]; simp [had]
      by_cases hx : R.pos t i = R.pos (t + 1) d
      · -- `i` is at the new node of `d`: its count rose.
        have hdn : d ∉ (Finset.univ.filter fun a => R.pos t a = R.pos t i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h; exact hmv (hx.symm.trans h.symm)
        have hc : (Finset.univ.filter fun a => R.pos (t + 1) a = R.pos t i).card =
            (Finset.univ.filter fun a => R.pos t a = R.pos t i).card + 1 := by
          rw [hS', ite_eq_left hx.symm, Finset.card_insert_of_notMem hdn]
        rw [hc] at c8
        obtain ⟨e1, e2⟩ := c8 hv (by omega) (by omega)
        refine ⟨fun _ => ?_, fun h => absurd ⟨hmv, hx⟩ h⟩
        rw [h3', e1, e2]
        exact ⟨rfl, rfl⟩
      · have hne1 : R.pos (t + 1) d ≠ R.pos t i := fun h => hx h.symm
        rw [ite_eq_right hne1] at hS'
        by_cases hy : R.pos t i = R.pos t d
        · -- `i` is at the old node of `d`: its count dropped.
          have hdm : d ∈ (Finset.univ.filter fun a => R.pos t a = R.pos t i) := by simp [hy]
          have hlt := Finset.card_erase_lt_of_mem hdm
          rw [← hS'] at hlt
          obtain ⟨e1, e2⟩ := c7 hv hlt
          refine ⟨fun h => absurd h.2 hx, fun _ => ?_⟩
          have hF : insert i ((Finset.univ.filter fun a => a ≠ i).filter fun a =>
              (rg (R.lt (t + 1) a)).tag = tagOf (R.pos t) R.lab i ∧
                (rg (R.lt (t + 1) a)).mv = false) =
              (Finset.univ.filter fun a => R.pos t a = R.pos t i).erase d := by
            ext a
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            rw [(hA a).2.2.1, tagOf_eq_iff R.hlab, hmv1 a]
            by_cases hai : a = i
            · rw [hai]; exact ⟨fun _ => ⟨hi, rfl⟩, fun _ => Or.inl rfl⟩
            · constructor
              · rintro (h | ⟨-, h1, h2⟩)
                · exact absurd h hai
                · exact ⟨h2, h1⟩
              · rintro ⟨h1, h2⟩
                exact Or.inr ⟨hai, h2, h1⟩
          rw [h3', e1, e2, htag1, hS', ← hF, Finset.sup_insert, mac_sup_others]
          simp only [R.mac_gkey]
          exact ⟨trivial, max_comm _ _⟩
        · have hdn : d ∉ (Finset.univ.filter fun a => R.pos t a = R.pos t i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h => hy h.symm
          rw [Finset.erase_eq_of_notMem hdn] at hS'
          rw [hS'] at c9
          obtain ⟨e1, e2⟩ := c9 hv (lt_irrefl _) (lt_irrefl _)
          refine ⟨fun h => absurd h.2 hx, fun _ => ?_⟩
          rw [h3', e1, e2, htag1, hS']
          exact ⟨rfl, rfl⟩
  /- Round `t + 2` (sub-step 2). -/
  have hP2 : R.pos (t + 2) = R.pos (t + 1) := funext fun i => (hB i).1
  have hCgen : ∀ i, R.pos (t + 3) i = R.pos (t + 2) i ∧
      (R.lt (t + 3) i).mem = (R.lt (t + 2) i).mem ∧
      (rg (R.lt (t + 3) i)).clock = nextClock k (2 * k + 3 * m + 2) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := R.mac_step (t + 2) i
    obtain ⟨c1, c2, c3, -, -⟩ := mac_gcore_s2 (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) i) k m
      (R.mac_vteam _ (t + 2) i) (hB i).2.2.1 hm
    refine ⟨?_, ?_, ?_⟩
    · show R.pos (t + 2 + 1) i = _
      rw [h1, c2]; rfl
    · show (R.lt (t + 2 + 1) i).mem = _
      rw [h2, c1]; rfl
    · show (rg (R.lt (t + 2 + 1) i)).clock = _
      rw [h3, c3]
  have hCo : ∀ i, i ≠ d → (rg (R.lt (t + 3) i)).mv = false ∧
      (rg (R.lt (t + 3) i)).joined = false ∧
      (rg (R.lt (t + 3) i)).tag = tagOf (R.pos (t + 1)) R.lab i := by
    intro i hi
    obtain ⟨-, -, h3⟩ := R.mac_step (t + 2) i
    have h3' : rg (R.lt (t + 3) i) =
        (gcore D (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) i)).2.1 := h3
    obtain ⟨-, -, -, -, c5⟩ := mac_gcore_s2 (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) i) k m
      (R.mac_vteam _ (t + 2) i) (hB i).2.2.1 hm
    obtain ⟨f1, f2, f3, f4⟩ := c5 (by rw [R.mac_vrank]; exact hne i hi)
    rw [h3']
    refine ⟨f1.trans ((hB i).2.2.2.trans (hAo i hi).2.2), f2, ?_⟩
    have hJi := hJ i hi
    by_cases hc : R.pos (t + 1) d ≠ R.pos t d ∧ R.pos t i = R.pos (t + 1) d
    · obtain ⟨j1, j2⟩ := hJi.1 hc
      have j2' : (rg (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) i).own).tag =
          tagOf (R.pos t) R.lab i := j2
      rw [f3 j1, j2', mvKey, mac_sup_others]
      simp only [R.mac_gkey]
      have hset : ((Finset.univ.filter fun a => a ≠ i).filter fun a =>
          (rg (R.lt (t + 2) a)).mv = true) = {d} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [(hB a).2.2.2]
        constructor
        · rintro ⟨-, h⟩
          by_contra had
          rw [(hAo a had).2.2] at h
          exact absurd h (by simp)
        · rintro rfl
          exact ⟨fun h => hi h.symm, hmvd hc.1⟩
      rw [hset, Finset.sup_singleton]
      have htg1 : tagOf (R.pos (t + 1)) R.lab i = R.lab d ⊔ tagOf (R.pos t) R.lab i := by
        unfold tagOf
        rw [(hAo i hi).1, hS, ite_eq_left hc.2.symm, Finset.sup_insert]
      rw [htg1]
      exact max_comm _ _
    · obtain ⟨j1, j2⟩ := hJi.2 hc
      rw [f4 j1]
      exact j2
  have hCd : (rg (R.lt (t + 3) d)).mv = false ∧ (rg (R.lt (t + 3) d)).joined = false ∧
      (rg (R.lt (t + 3) d)).tag = tagOf (R.pos (t + 1)) R.lab d := by
    obtain ⟨-, -, h3⟩ := R.mac_step (t + 2) d
    have h3' : rg (R.lt (t + 3) d) =
        (gcore D (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d)).2.1 := h3
    obtain ⟨-, -, -, c4, -⟩ := mac_gcore_s2 (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d) k m
      (R.mac_vteam _ (t + 2) d) (hB d).2.2.1 hm
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c4 (by rw [R.mac_vrank]; exact hd)
    rw [h3']
    refine ⟨f1, f2.trans hBd.2, ?_⟩
    have hmv2 : (rg (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).own).mv =
        (rg (R.lt (t + 1) d)).mv := (hB d).2.2.2
    have htg2 : (rg (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).own).tag =
        tagOf (R.pos t) R.lab d := hBd.1
    have hext : (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).extra =
        (Finset.univ.filter fun a => R.pos (t + 1) a = R.pos (t + 1) d).card := by
      show (Finset.univ.filter fun a => R.pos (t + 2) a = R.pos (t + 2) d).card = _
      rw [hP2]
    have hown : gkey (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).own = R.lab d :=
      R.mac_gkey (t + 2) d
    have hexJ : (∃ l ∈ (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).others,
        (rg l).joined = true) ↔ ∃ a, a ≠ d ∧ (rg (R.lt (t + 2) a)).joined = true := by
      constructor
      · rintro ⟨l, hl, hj⟩
        obtain ⟨a, ha, rfl⟩ := (mem_gview_others _ _ _ _ _).1 hl
        exact ⟨a, ha, hj⟩
      · rintro ⟨a, ha, hj⟩
        exact ⟨_, (mem_gview_others _ _ _ _ _).2 ⟨a, ha, rfl⟩, hj⟩
    by_cases hL : (rg (R.lt (t + 1) d)).mv = true
    · have hm2 := hmv2.trans hL
      by_cases he : (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).extra = 1
      · rw [f4 hm2 he, hown]
        rw [hext] at he
        exact (mac_tagOf_single _ _ _ he).symm
      · by_cases hmv : R.pos (t + 1) d = R.pos t d
        · have hnex : ¬ ∃ l ∈ (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).others,
              (rg l).joined = true := by
            rw [hexJ]
            rintro ⟨a, ha, hj⟩
            rw [((hJ a ha).2 (fun h => h.1 hmv)).1] at hj
            exact absurd hj (by simp)
          rw [f6 hm2 he hnex, htg2, hsame hmv]
        · have hdn : d ∉ (Finset.univ.filter fun a => R.pos t a = R.pos (t + 1) d) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h => hmv h.symm
          have hex : ∃ l ∈ (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).others,
              (rg l).joined = true := by
            rw [hext, hS, ite_eq_left rfl, Finset.card_insert_of_notMem hdn] at he
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega :
              0 < (Finset.univ.filter fun a => R.pos t a = R.pos (t + 1) d).card)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hbd : b ≠ d := fun h => hmv (by rw [h] at hb; exact hb.symm)
            exact hexJ.2 ⟨b, hbd, ((hJ b hbd).1 ⟨hmv, hb⟩).1⟩
          rw [f5 hm2 he hex, hown, mac_sup_others]
          beta_reduce
          have hFc : ((Finset.univ.filter fun a => a ≠ d).filter fun a =>
              (rg (R.lt (t + 2) a)).joined = true).sup (fun a => (rg (R.lt (t + 2) a)).tag) =
              (Finset.univ.filter fun a => R.pos t a = R.pos (t + 1) d).sup R.lab := by
            obtain ⟨a0, ha0, hj0⟩ := hexJ.1 hex
            have hnemp : ((Finset.univ.filter fun a => a ≠ d).filter fun a =>
                (rg (R.lt (t + 2) a)).joined = true).Nonempty := ⟨a0, by simp [ha0, hj0]⟩
            refine (Finset.sup_congr rfl (g := fun _ =>
              (Finset.univ.filter fun a => R.pos t a = R.pos (t + 1) d).sup R.lab) ?_).trans
              (Finset.sup_const hnemp _)
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have hc : R.pos (t + 1) d ≠ R.pos t d ∧ R.pos t a = R.pos (t + 1) d := by
              by_contra hc
              rw [((hJ a ha.1).2 hc).1] at ha
              exact absurd ha.2 (by simp)
            rw [((hJ a ha.1).1 hc).2]
            unfold tagOf
            rw [hc.2]
          rw [hFc]
          unfold tagOf
          rw [hS, ite_eq_left rfl, Finset.sup_insert]
          exact max_comm _ _
    · have hmv : R.pos (t + 1) d = R.pos t d := by
        by_contra h
        exact hL (hmvd h)
      have hm2 : (rg (gview R.G (R.pos (t + 2)) (R.lt (t + 2)) d).own).mv = false := by
        rw [hmv2]; simpa using hL
      rw [f3 hm2, htg2, hsame hmv]
  have hP3 : R.pos (t + 3) = R.pos (t + 1) := funext fun i => (hCgen i).1.trans (hB i).1
  have hclk : nextClock k (2 * k + 3 * m + 2) = 2 * k + 3 * ((m + 1) % k) := by
    unfold nextClock
    by_cases hm1 : m + 1 < k
    · rw [Nat.mod_eq_of_lt hm1]; split_ifs <;> omega
    · have h1 : m + 1 = k := by omega
      rw [h1, Nat.mod_self]; split_ifs <;> omega
  refine ⟨fun i => ?_, fun i => ⟨(congrFun hP3 i).symm, (hCgen i).1.symm⟩,
    fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hT : (rg (R.lt (t + 3) i)).mv = false ∧ (rg (R.lt (t + 3) i)).joined = false ∧
        (rg (R.lt (t + 3) i)).tag = tagOf (R.pos (t + 1)) R.lab i := by
      by_cases hid : i = d
      · rw [hid]; exact hCd
      · exact hCo i hid
    refine ⟨(hCgen i).2.2.trans hclk, hT.1, hT.2.1, ?_⟩
    rw [hP3]; exact hT.2.2
  · have hid : i = d := R.mac_rankOf_inj (hi.trans hd.symm)
    rw [hid, ← hrl]
    refine ⟨by rw [hP3]; exact hAd.1, mac_mem_ext ?_ ?_⟩
    · show (R.lt (t + 3) d).mem = _
      rw [(hCgen d).2.1, (hB d).2.1, hAd.2.1]
    · show (R.lt (t + 3) d).label = _
      rw [hrl, rule_label]
      show _ = (R.lt t d).label
      rw [R.label_eq, R.label_eq]
  · have hid : i ≠ d := fun h => hi (h ▸ hd)
    refine ⟨by rw [hP3]; exact (hAo i hid).1, mac_proj_eq ?_ ?_⟩
    · rw [(hCgen i).2.1, (hB i).2.1, (hAo i hid).2.1]
    · rw [R.label_eq, R.label_eq]

end GRun

end MobilityMatters.Survey.Dispersion.UniformRotorGlobal
