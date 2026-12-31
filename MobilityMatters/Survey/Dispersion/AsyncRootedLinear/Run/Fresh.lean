module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.Shared.DupClampEqSelf

@[expose] public section

/-!
# Runs of `rootedRule`: the fresh phase (hub task 3410 split)

While some agent is still fresh (role `0`), nobody has moved, the only settled agent is the one
of label `0`, and every other non-fresh agent is an unsettled member in stage `ARR` (`0`): a
member leaves `ARR` only when it counts `gsz = k - 1` members, and the owner of label `0` sees no
decision. A fresh agent that settles has label `0` (`stepInit`: it is the minimum of all `k`
labels, which are a permutation of `[0, k)`).

| source | Lean name | status |
|---|---|---|
| (definition) the configuration while some agent is fresh | `FreshPhase` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 5 l. 1-3, for `rootedRule` | `freshPhase`, `fresh_settles_zero` | PROVED |
| (helper) roles never return to `0` | `Fresh.step_role`, `Fresh.role_ne_zero_succ`, `Fresh.fresh_before` | PROVED |
| (helper) the start-phase invariant while some agent is fresh | `Fresh.Inv`, `Fresh.inv_step`, `Fresh.inv_run` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Proof: by induction on `t`,
the invariant `Fresh.Inv` (every agent's view is the initial fresh view or `Fresh.tgtView k lab`:
label `0` settled with `{kk := k}`, others members in stage `0` with `gsz = k - 1`, `head = 0`)
holds while some agent is fresh (`Fresh.inv_run`). A fresh agent at `t` was fresh at every
earlier round, since no step returns role `0` from roles `1, 2, 3` (`Fresh.step_role`). Five helpers are proved once in `Shared/DupClampEqSelf.lean` (`clamp_eq_self`, `stepSettled_wait`, `stepMember_wait`, `rootedRule_of_step`, `exists_lab_zero`); this file and
`Run/Init.lean` keep their names as thin applications, with the `Fresh.` prefix to avoid
name clashes.  All other helpers of this file (`Fresh.fromKey_toKey`, `Fresh.os_coe`, `Fresh.mem_os`, `Fresh.os_filter_length`, `Fresh.foldl_min_le`, `Fresh.stepInit_ok`, `Fresh.finish_tgt`, the role lemmas, …) are proved here.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The configuration while some agent is fresh. -/
def FreshPhase {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ j, R.pos t j = R.pos 0 j) ∧
    ∀ j, (R.lt t j).mem.data.val = 0 ∨
      ((R.lt t j).mem.data.val = 1 ∧ R.lab j = 0) ∨
      ((R.lt t j).mem.data.val = 2 ∧ (decode (R.lt t j).reg).stage = 0)

/-- The view of the agent of label `l` after the start phase (as in `InitState`). -/
def Fresh.tgtView (k l : ℕ) : View :=
  if l = 0 then View.mk l 1 { kk := k } else View.mk l 2 { kk := k, gsz := k - 1, head := 0 }

theorem Fresh.tgtView_lab (k l : ℕ) : (Fresh.tgtView k l).lab = l := by unfold Fresh.tgtView; split <;> rfl
theorem Fresh.tgtView_kk (k l : ℕ) : (Fresh.tgtView k l).r.kk = k := by unfold Fresh.tgtView; split <;> rfl
theorem Fresh.tgtView_stage (k l : ℕ) : (Fresh.tgtView k l).r.stage = 0 := by unfold Fresh.tgtView; split <;> rfl
theorem Fresh.tgtView_role_ne (k l : ℕ) : (Fresh.tgtView k l).role ≠ 0 := by unfold Fresh.tgtView; split <;> simp
theorem Fresh.tgtView_role_lt (k l : ℕ) : (Fresh.tgtView k l).role < rootedDs := by
  unfold Fresh.tgtView; split <;> simp [rootedDs]

theorem Fresh.clamp_eq_self {B : ℕ} {r : Reg} (h : ∀ x ∈ r.toList, x ≤ B) : Reg.clamp B r = r := MobilityMatters.Survey.Dispersion.Shared.clamp_eq_self h
theorem Fresh.finish_tgt (D k l : ℕ) : finish D k (Fresh.tgtView k l).r = (Fresh.tgtView k l).r := by
  unfold finish
  have hkk : { (Fresh.tgtView k l).r with kk := k } = (Fresh.tgtView k l).r := by
    unfold Fresh.tgtView; split <;> rfl
  rw [hkk]
  apply Fresh.clamp_eq_self
  intro x hx
  unfold Fresh.tgtView at hx
  split at hx <;> simp [Reg.toList] at hx <;> omega

theorem Fresh.foldl_min_le : ∀ (l : List ℕ) (a : ℕ), l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x
  | [], a => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := Fresh.foldl_min_le l (min a b)
    refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 x hx

theorem Fresh.fromKey_toKey {D : ℕ} (m : AMem rootedDs D) : fromKey (toKey m) = viewOf m := by
  simp [fromKey, toKey, viewOf]

theorem Fresh.os_coe {D : ℕ} (others : Multiset (AMem rootedDs D)) :
    ((((others.map toKey).sort (· ≤ ·)).map fromKey : List View) : Multiset View) =
      others.map viewOf := by
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  congr 1; funext m; exact Fresh.fromKey_toKey m

theorem Fresh.mem_os {D : ℕ} {others : Multiset (AMem rootedDs D)} {v : View} :
    v ∈ ((others.map toKey).sort (· ≤ ·)).map fromKey ↔ ∃ m ∈ others, viewOf m = v := by
  rw [← Multiset.mem_coe, Fresh.os_coe, Multiset.mem_map]

theorem Fresh.os_filter_length {D : ℕ} (others : Multiset (AMem rootedDs D)) (p : View → Bool) :
    ((((others.map toKey).sort (· ≤ ·)).map fromKey).filter p).length =
      Multiset.card ((others.map viewOf).filter (fun v => p v = true)) := by
  rw [← Fresh.os_coe, Multiset.filter_coe, Multiset.coe_card]; simp

theorem Fresh.stepInit_ok (l k : ℕ) (os : List View) (hk : 1 ≤ k) (hlen : os.length = k - 1)
    (hmn : (os.map (·.lab)).foldl min l = 0) :
    stepInit ⟨l, 0, {}⟩ os = ⟨(Fresh.tgtView k l).role, (Fresh.tgtView k l).r, none⟩ := by
  have hk' : os.length + 1 = k := by omega
  simp only [stepInit, hmn, hk', Fresh.tgtView]
  by_cases hl : l = 0 <;> simp [hl]

theorem Fresh.stepSettled_wait (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0) : stepSettled deg revN me os = ⟨1, me.r, none⟩ := MobilityMatters.Survey.Dispersion.Shared.stepSettled_wait deg revN me os hst
theorem Fresh.stepMember_wait (deg : ℕ) (revN : ℕ → ℕ) (l k : ℕ) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0)
    (hwait : (∀ v ∈ os, v.lab = 0 → v.role ≠ 1 ∧ isMem v = false) ∨
      (os.filter isMem).length + 1 ≠ k - 1) (hl : l ≠ 0) :
    stepMember deg revN ⟨l, 2, { kk := k, gsz := k - 1, head := 0 }⟩ os =
      ⟨2, { kk := k, gsz := k - 1, head := 0 }, none⟩ := MobilityMatters.Survey.Dispersion.Shared.stepMember_wait deg revN l k os hst hwait hl

theorem Fresh.step_tgt (deg : ℕ) (revN : ℕ → ℕ) (k l : ℕ) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0)
    (hwait : l ≠ 0 → (∀ v ∈ os, v.lab = 0 → v.role ≠ 1 ∧ isMem v = false) ∨
      (os.filter isMem).length + 1 ≠ k - 1) :
    step deg revN (Fresh.tgtView k l) os = ⟨(Fresh.tgtView k l).role, (Fresh.tgtView k l).r, none⟩ := by
  unfold Fresh.tgtView
  split
  · exact Fresh.stepSettled_wait deg revN _ os hst
  · rename_i hl
    exact Fresh.stepMember_wait deg revN l k os hst (hwait hl) hl

theorem Fresh.rootedRule_of_step {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (k : ℕ) (V : View)
    (hstep : ∀ revN, step deg revN (viewOf own)
      (((others.map toKey).sort (· ≤ ·)).map fromKey) = ⟨V.role, V.r, none⟩)
    (hteam : teamSize (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey) = k)
    (hfin : finish D k V.r = V.r) (hrole : V.role < rootedDs) (hlab : own.label.getD 0 = V.lab) :
    viewOf { (rootedRule D deg rv own others).1 with label := own.label } = V ∧
      (rootedRule D deg rv own others).2 = .stay := MobilityMatters.Survey.Dispersion.Shared.rootedRule_of_step k V hstep hteam hfin hrole hlab
theorem Fresh.exists_lab_zero {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (hk : 0 < k) :
    ∃ z, R.lab z = 0 := MobilityMatters.Survey.Dispersion.Shared.exists_lab_zero R hk

/-- The run invariant of the start phase: nobody has moved, every agent is fresh or done. -/
def Fresh.Inv {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, R.pos t i = R.pos 0 i) ∧
    ∀ i, viewOf (R.lt t i) = View.mk (R.lab i) 0 {} ∨ viewOf (R.lt t i) = Fresh.tgtView k (R.lab i)

theorem Fresh.inv_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ} (hinv : Fresh.Inv R t) {j : Fin k}
    (hj : (R.lt t j).mem.data.val = 0) (i : Fin k) :
    R.pos (t + 1) i = R.pos t i ∧
      (i ∈ R.act t → viewOf (R.lt (t + 1) i) = Fresh.tgtView k (R.lab i)) ∧
      (i ∉ R.act t → viewOf (R.lt (t + 1) i) = viewOf (R.lt t i)) := by
  by_cases hi : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i hi
    exact ⟨hp, fun h => absurd h hi, fun _ => by rw [hl]⟩
  obtain ⟨hp, hl⟩ := R.hact t i hi
  have hk : 0 < k := Fin.pos j
  obtain ⟨z, hz⟩ := Fresh.exists_lab_zero R hk
  have hsame : ∀ a, R.pos t a = R.pos t i := fun a => by rw [hinv.1 a, hinv.1 i, hroot a i]
  have hoth : coLights (R.pos t) (R.lt t) i = (Finset.univ.erase i).val.map (R.lt t) := by
    have hS : (Finset.univ.filter fun a => a ≠ i ∧ R.pos t a = R.pos t i) = Finset.univ.erase i := by
      ext a; simp [hsame a]
    unfold coLights; rw [hS]
  have hview : ∀ a, (viewOf (R.lt t a)).lab = R.lab a ∧ (viewOf (R.lt t a)).r.stage = 0 := by
    intro a
    rcases hinv.2 a with h | h <;> rw [h]
    · exact ⟨rfl, rfl⟩
    · exact ⟨Fresh.tgtView_lab _ _, Fresh.tgtView_stage _ _⟩
  have hrole : ∀ a, (viewOf (R.lt t a)).role = (R.lt t a).mem.data.val := fun a => rfl
  set os := ((coLights (R.pos t) (R.lt t) i).map toKey).sort (· ≤ ·) |>.map fromKey with hos
  have hmem : ∀ v, v ∈ os ↔ ∃ a, a ≠ i ∧ viewOf (R.lt t a) = v := by
    intro v
    rw [hos, Fresh.mem_os, hoth]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨a, (Finset.mem_erase.mp (Finset.mem_val.mp ha)).1, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨R.lt t a, Multiset.mem_map.mpr
        ⟨a, Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩), rfl⟩, rfl⟩
  have hlen : os.length = k - 1 := by
    rw [hos, ← Multiset.coe_card, Fresh.os_coe, hoth]; simp
  have hst : ∀ v ∈ os, v.r.stage = 0 := by
    intro v hv; obtain ⟨a, -, rfl⟩ := (hmem v).mp hv; exact (hview a).2
  have key : viewOf { (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)).1 with label := (R.lt t i).label } = Fresh.tgtView k (R.lab i) ∧
      (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)).2 = .stay := by
    apply Fresh.rootedRule_of_step k
    rotate_right 3
    · exact Fresh.finish_tgt D k _
    · exact Fresh.tgtView_role_lt k _
    · rw [R.label_eq, Fresh.tgtView_lab]; rfl
    all_goals rcases hinv.2 i with hv | hv
    · intro revN; rw [hv]
      have hmn : (os.map (·.lab)).foldl min (R.lab i) = 0 := by
        by_cases hzi : z = i
        · subst hzi; have := (Fresh.foldl_min_le (os.map (·.lab)) (R.lab z)).1; omega
        · have hz' : viewOf (R.lt t z) ∈ os := (hmem _).mpr ⟨z, hzi, rfl⟩
          have := (Fresh.foldl_min_le (os.map (·.lab)) (R.lab i)).2 _ (List.mem_map.mpr ⟨_, hz', rfl⟩)
          rw [(hview z).1, hz] at this; omega
      exact Fresh.stepInit_ok (R.lab i) k os hk hlen hmn
    · intro revN; rw [hv]
      refine Fresh.step_tgt _ _ k (R.lab i) os hst ?_
      intro hli
      by_cases hzf : (R.lt t z).mem.data.val = 0
      · left
        intro v hv0 hlab0
        obtain ⟨a, -, rfl⟩ := (hmem v).mp hv0
        have haz : a = z := R.hlab (by rw [← (hview a).1, hlab0, hz])
        subst haz
        have hr : (viewOf (R.lt t a)).role = 0 := hzf
        simp [isMem, hr]
      · right
        have hzt : viewOf (R.lt t z) = Fresh.tgtView k 0 := by
          rcases hinv.2 z with h | h
          · exact absurd (congrArg View.role h) hzf
          · rw [h, hz]
        have hjz : j ≠ z := by rintro rfl; exact hzf hj
        have hij : i ≠ j := by
          rintro rfl
          exact Fresh.tgtView_role_ne k (R.lab i) (by rw [← hv]; exact hj)
        have hiz : i ≠ z := by rintro rfl; exact hli hz
        have hcount : (os.filter isMem).length =
            ((Finset.univ.erase i).filter (fun a => isMem (viewOf (R.lt t a)) = true)).card := by
          rw [hos, Fresh.os_filter_length, hoth, Multiset.map_map, Multiset.filter_map,
            Multiset.card_map, ← Finset.filter_val]
          rfl
        have hsub : (Finset.univ.erase i).filter (fun a => isMem (viewOf (R.lt t a)) = true) ⊆
            ((Finset.univ.erase i).erase z).erase j := by
          intro a ha
          rw [Finset.mem_filter] at ha
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ha.1⟩⟩
          · rintro rfl
            have hr : (viewOf (R.lt t a)).role = 0 := hj
            simp [isMem, hr] at ha
          · rintro rfl
            rw [hzt] at ha
            simp [isMem, Fresh.tgtView] at ha
        have hc := Finset.card_le_card hsub
        have hzm : z ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hiz, Finset.mem_univ _⟩
        have hjm : j ∈ (Finset.univ.erase i).erase z :=
          Finset.mem_erase.mpr ⟨hjz, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩⟩
        have h1 : (Finset.univ.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have h2 := Finset.card_erase_of_mem hzm
        have h3 := Finset.card_erase_of_mem hjm
        have h4 : 0 < ((Finset.univ.erase i).erase z).card := Finset.card_pos.mpr ⟨j, hjm⟩
        rw [hcount]; omega
    · rw [hv]; show os.length + 1 = k; omega
    · rw [hv]
      have := Fresh.tgtView_role_ne k (R.lab i)
      simp [teamSize, this, Fresh.tgtView_kk]
  refine ⟨?_, fun _ => ?_, fun h => absurd hi h⟩
  · rw [hp, key.2]; rfl
  · rw [hl]; exact key.1

theorem Fresh.inv_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) : ∀ t, (∀ s < t, ∃ j, (R.lt s j).mem.data.val = 0) →
    Fresh.Inv R t ∧ ∀ i, (∃ u < t, i ∈ R.act u) → viewOf (R.lt t i) = Fresh.tgtView k (R.lab i)
  | 0, _ => ⟨⟨fun _ => rfl, fun i => Or.inl (by rw [R.hlt0 i]; simp [viewOf, rootedInit, decode_encode])⟩,
      fun _ ⟨_, hu, _⟩ => absurd hu (Nat.not_lt_zero _)⟩
  | t + 1, h => by
    obtain ⟨hinv, hdone⟩ := Fresh.inv_run R hroot t (fun s hs => h s (by omega))
    obtain ⟨j, hj⟩ := h t (by omega)
    have hst := Fresh.inv_step R hroot hinv hj
    refine ⟨⟨fun i => (hst i).1.trans (hinv.1 i), fun i => ?_⟩, fun i ⟨u, hu, hui⟩ => ?_⟩
    · by_cases hi : i ∈ R.act t
      · exact Or.inr ((hst i).2.1 hi)
      · rw [(hst i).2.2 hi]; exact hinv.2 i
    · by_cases hi : i ∈ R.act t
      · exact (hst i).2.1 hi
      · rw [(hst i).2.2 hi]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · exact hdone i ⟨u, hu, hui⟩
        · exact absurd hui hi


theorem Fresh.walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  simp only
  repeat' split
  all_goals rfl

theorem Fresh.execute_role (me : View) :
    (execute me).role = me.role ∨ (execute me).role = 1 := by
  unfold execute
  simp only
  split_ifs <;> simp

theorem Fresh.stepMember_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = me.role ∨ (stepMember deg revN me os).role = 1 := by
  unfold stepMember
  simp only
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inl (Fresh.walk_role _ _ _ _) |
    exact Fresh.execute_role _

theorem Fresh.stepSettled_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role = 1 ∨ (stepSettled deg revN me os).role = 3 := by
  unfold stepSettled
  simp only
  repeat' split
  all_goals simp

/-- A step from a non-fresh role never returns role `0`. -/
theorem Fresh.step_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role ≠ 0) :
    (step deg revN me os).role = me.role ∨ (step deg revN me os).role = 1 ∨
      (step deg revN me os).role = 3 := by
  unfold step
  split
  · exact absurd ‹_› h
  · exact Or.inr (Fresh.stepSettled_role _ _ _ _)
  · rcases Fresh.stepMember_role deg revN me os with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases Fresh.stepMember_role deg revN me os with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · exact Or.inl rfl

theorem Fresh.rootedRule_role_ne {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (h : own.mem.data.val ≠ 0) :
    (rootedRule D deg rv own others).1.mem.data.val ≠ 0 := by
  have hlt : own.mem.data.val < 4 := own.mem.data.isLt
  have key := Fresh.step_role deg (fun q => if h : q < D then (rv ⟨q, h⟩).val else 0)
    (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey) h
  simp only [rootedRule]
  generalize step _ _ _ _ = out at key
  have hv : (viewOf own).role = own.mem.data.val := rfl
  rw [hv] at key
  unfold roleFin rootedDs
  rcases key with h1 | h1 | h1 <;> rw [h1] <;> simp <;> omega

theorem Fresh.withLabel_mem {D : ℕ} (m : AMem rootedDs D) (l : Option ℕ) :
    ({ m with label := l } : AMem rootedDs D).mem = m.mem := rfl

/-- Roles never return to `0` along a run. -/
theorem Fresh.role_ne_zero_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (i : Fin k) (h : (R.lt t i).mem.data.val ≠ 0) :
    (R.lt (t + 1) i).mem.data.val ≠ 0 := by
  by_cases hi : i ∈ R.act t
  · obtain ⟨-, hl⟩ := R.hact t i hi
    rw [hl, Fresh.withLabel_mem]
    exact Fresh.rootedRule_role_ne h
  · rw [(R.hidle t i hi).2]; exact h

/-- A fresh agent was fresh at every earlier round. -/
theorem Fresh.fresh_before {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {i : Fin k} (h : (R.lt t i).mem.data.val = 0) {s : ℕ} (hs : s ≤ t) :
    (R.lt s i).mem.data.val = 0 := by
  by_contra hne
  have key : ∀ d, (R.lt (s + d) i).mem.data.val ≠ 0 := by
    intro d
    induction d with
    | zero => exact hne
    | succ d ih => exact Fresh.role_ne_zero_succ R (s + d) i ih
  have := key (t - s)
  rw [Nat.add_sub_cancel' hs] at this
  exact this h

/-- **The fresh phase**: while some agent is fresh, `FreshPhase` holds. -/
theorem freshPhase {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) :
    ∀ t, (∃ i, (R.lt t i).mem.data.val = 0) → FreshPhase R t := by
  rintro t ⟨i, hi⟩
  have hinv := (Fresh.inv_run R hroot t
    (fun s hs => ⟨i, Fresh.fresh_before R hi (Nat.le_of_lt hs)⟩)).1
  refine ⟨hinv.1, fun j => ?_⟩
  rcases hinv.2 j with h | h
  · left; exact congrArg View.role h
  · unfold Fresh.tgtView at h
    split at h
    · right; left; exact ⟨congrArg View.role h, ‹_›⟩
    · right; right
      exact ⟨congrArg View.role h, congrArg (fun v => v.r.stage) h⟩

/-- A fresh agent that settles in one activation has label `0`. -/
theorem fresh_settles_zero {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ} {i : Fin k} (hi : i ∈ R.act t)
    (h0 : (R.lt t i).mem.data.val = 0) (h1 : (R.lt (t + 1) i).mem.data.val = 1) :
    R.lab i = 0 := by
  have hinv := (Fresh.inv_run R hroot t
    (fun s hs => ⟨i, Fresh.fresh_before R h0 (Nat.le_of_lt hs)⟩)).1
  have hv := (Fresh.inv_step R hroot hinv h0 i).2.1 hi
  by_contra hl
  have hr := congrArg View.role hv
  unfold Fresh.tgtView at hr
  simp only [hl, ↓reduceIte] at hr
  have h2 : (R.lt (t + 1) i).mem.data.val = 2 := hr
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
