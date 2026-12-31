module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.Shared.DupClampEqSelf

@[expose] public section

/-!
# Runs of `rootedRule`: the start phase (hub task 3406 split)

All `k` agents start on one node; the labels are a permutation of `[0, k)`, so the minimum
label is `0`. At the first round in which no agent is fresh, nobody has moved, the agent of
label `0` is settled with fields `{kk := k}`, every other agent is an unsettled member in stage
`ARR` with `kk = k`, `gsz = k - 1`, `head = 0` (members wait in stage `ARR` until all `k - 1` are
counted; the owner sees no decision).

| source | Lean name | status |
|---|---|---|
| (definition) the configuration after the counting step | `InitState` | DEFINED |
| (helper) a fresh agent counts the team (`stepInit`) | `stepInit_ok` | PROVED |
| (helper) settled owner with no stage-4 member waits | `stepSettled_wait` | PROVED |
| (helper) member waits in stage `ARR` (owner absent or count `< k - 1`) | `stepMember_wait` | PROVED |
| (helper) one activation during the start phase | `inv_step` | PROVED |
| (helper) start-phase invariant up to the first round with no fresh agent | `inv_run` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 5 l. 1-3, for `rootedRule` | `rootedRule_init` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. `t0` is the first round with
no fresh (role `0`) agent; it exists by fairness. Before `t0` some agent is fresh, so: a fresh
agent counts `k` (all agents are at the root) and the minimum label `0`; the settled agent of
label `0` sees only stage-`0` members; a member counts fewer than `k - 1` members in stage `ARR`
while a non-minimal agent is fresh, and finds no owner while label `0` is fresh. `finish` leaves
the small fields unchanged (`clamp_eq_self`, `decode_encode`). After one epoch every agent was
activated, hence is no longer fresh, so `t0 ≤ r`.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The configuration after every agent has counted the team. -/
def InitState {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, R.pos t i = R.pos 0 i) ∧
    ∀ i, viewOf (R.lt t i) =
      if R.lab i = 0 then View.mk (R.lab i) 1 { kk := k }
      else View.mk (R.lab i) 2 { kk := k, gsz := k - 1, head := 0 }

/-- The view of the agent of label `l` after the start phase (as in `InitState`). -/
def tgtView (k l : ℕ) : View :=
  if l = 0 then View.mk l 1 { kk := k } else View.mk l 2 { kk := k, gsz := k - 1, head := 0 }

theorem tgtView_lab (k l : ℕ) : (tgtView k l).lab = l := by unfold tgtView; split <;> rfl
theorem tgtView_kk (k l : ℕ) : (tgtView k l).r.kk = k := by unfold tgtView; split <;> rfl
theorem tgtView_stage (k l : ℕ) : (tgtView k l).r.stage = 0 := by unfold tgtView; split <;> rfl
theorem tgtView_role_ne (k l : ℕ) : (tgtView k l).role ≠ 0 := by unfold tgtView; split <;> simp
theorem tgtView_role_lt (k l : ℕ) : (tgtView k l).role < rootedDs := by
  unfold tgtView; split <;> simp [rootedDs]

theorem clamp_eq_self {B : ℕ} {r : Reg} (h : ∀ x ∈ r.toList, x ≤ B) : Reg.clamp B r = r := MobilityMatters.Survey.Dispersion.Shared.clamp_eq_self h
theorem finish_tgt (D k l : ℕ) : finish D k (tgtView k l).r = (tgtView k l).r := by
  unfold finish
  have hkk : { (tgtView k l).r with kk := k } = (tgtView k l).r := by
    unfold tgtView; split <;> rfl
  rw [hkk]
  apply clamp_eq_self
  intro x hx
  unfold tgtView at hx
  split at hx <;> simp [Reg.toList] at hx <;> omega

theorem foldl_min_le : ∀ (l : List ℕ) (a : ℕ), l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x
  | [], a => by simp
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le l (min a b)
    refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 x hx

theorem fromKey_toKey {D : ℕ} (m : AMem rootedDs D) : fromKey (toKey m) = viewOf m := by
  simp [fromKey, toKey, viewOf]

theorem os_coe {D : ℕ} (others : Multiset (AMem rootedDs D)) :
    ((((others.map toKey).sort (· ≤ ·)).map fromKey : List View) : Multiset View) =
      others.map viewOf := by
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  congr 1; funext m; exact fromKey_toKey m

theorem mem_os {D : ℕ} {others : Multiset (AMem rootedDs D)} {v : View} :
    v ∈ ((others.map toKey).sort (· ≤ ·)).map fromKey ↔ ∃ m ∈ others, viewOf m = v := by
  rw [← Multiset.mem_coe, os_coe, Multiset.mem_map]

theorem os_filter_length {D : ℕ} (others : Multiset (AMem rootedDs D)) (p : View → Bool) :
    ((((others.map toKey).sort (· ≤ ·)).map fromKey).filter p).length =
      Multiset.card ((others.map viewOf).filter (fun v => p v = true)) := by
  rw [← os_coe, Multiset.filter_coe, Multiset.coe_card]; simp

theorem stepInit_ok (l k : ℕ) (os : List View) (hk : 1 ≤ k) (hlen : os.length = k - 1)
    (hmn : (os.map (·.lab)).foldl min l = 0) :
    stepInit ⟨l, 0, {}⟩ os = ⟨(tgtView k l).role, (tgtView k l).r, none⟩ := by
  have hk' : os.length + 1 = k := by omega
  simp only [stepInit, hmn, hk', tgtView]
  by_cases hl : l = 0 <;> simp [hl]

theorem stepSettled_wait (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0) : stepSettled deg revN me os = ⟨1, me.r, none⟩ := MobilityMatters.Survey.Dispersion.Shared.stepSettled_wait deg revN me os hst
theorem stepMember_wait (deg : ℕ) (revN : ℕ → ℕ) (l k : ℕ) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0)
    (hwait : (∀ v ∈ os, v.lab = 0 → v.role ≠ 1 ∧ isMem v = false) ∨
      (os.filter isMem).length + 1 ≠ k - 1) (hl : l ≠ 0) :
    stepMember deg revN ⟨l, 2, { kk := k, gsz := k - 1, head := 0 }⟩ os =
      ⟨2, { kk := k, gsz := k - 1, head := 0 }, none⟩ := MobilityMatters.Survey.Dispersion.Shared.stepMember_wait deg revN l k os hst hwait hl

theorem step_tgt (deg : ℕ) (revN : ℕ → ℕ) (k l : ℕ) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0)
    (hwait : l ≠ 0 → (∀ v ∈ os, v.lab = 0 → v.role ≠ 1 ∧ isMem v = false) ∨
      (os.filter isMem).length + 1 ≠ k - 1) :
    step deg revN (tgtView k l) os = ⟨(tgtView k l).role, (tgtView k l).r, none⟩ := by
  unfold tgtView
  split
  · exact stepSettled_wait deg revN _ os hst
  · rename_i hl
    exact stepMember_wait deg revN l k os hst (hwait hl) hl

theorem rootedRule_of_step {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (k : ℕ) (V : View)
    (hstep : ∀ revN, step deg revN (viewOf own)
      (((others.map toKey).sort (· ≤ ·)).map fromKey) = ⟨V.role, V.r, none⟩)
    (hteam : teamSize (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey) = k)
    (hfin : finish D k V.r = V.r) (hrole : V.role < rootedDs) (hlab : own.label.getD 0 = V.lab) :
    viewOf { (rootedRule D deg rv own others).1 with label := own.label } = V ∧
      (rootedRule D deg rv own others).2 = .stay := MobilityMatters.Survey.Dispersion.Shared.rootedRule_of_step k V hstep hteam hfin hrole hlab
theorem exists_lab_zero {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (hk : 0 < k) :
    ∃ z, R.lab z = 0 := MobilityMatters.Survey.Dispersion.Shared.exists_lab_zero R hk

/-- The run invariant of the start phase: nobody has moved, every agent is fresh or done. -/
def Inv {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, R.pos t i = R.pos 0 i) ∧
    ∀ i, viewOf (R.lt t i) = View.mk (R.lab i) 0 {} ∨ viewOf (R.lt t i) = tgtView k (R.lab i)

theorem inv_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ} (hinv : Inv R t) {j : Fin k}
    (hj : (R.lt t j).mem.data.val = 0) (i : Fin k) :
    R.pos (t + 1) i = R.pos t i ∧
      (i ∈ R.act t → viewOf (R.lt (t + 1) i) = tgtView k (R.lab i)) ∧
      (i ∉ R.act t → viewOf (R.lt (t + 1) i) = viewOf (R.lt t i)) := by
  by_cases hi : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i hi
    exact ⟨hp, fun h => absurd h hi, fun _ => by rw [hl]⟩
  obtain ⟨hp, hl⟩ := R.hact t i hi
  have hk : 0 < k := Fin.pos j
  obtain ⟨z, hz⟩ := exists_lab_zero R hk
  have hsame : ∀ a, R.pos t a = R.pos t i := fun a => by rw [hinv.1 a, hinv.1 i, hroot a i]
  have hoth : coLights (R.pos t) (R.lt t) i = (Finset.univ.erase i).val.map (R.lt t) := by
    have hS : (Finset.univ.filter fun a => a ≠ i ∧ R.pos t a = R.pos t i) = Finset.univ.erase i := by
      ext a; simp [hsame a]
    unfold coLights; rw [hS]
  have hview : ∀ a, (viewOf (R.lt t a)).lab = R.lab a ∧ (viewOf (R.lt t a)).r.stage = 0 := by
    intro a
    rcases hinv.2 a with h | h <;> rw [h]
    · exact ⟨rfl, rfl⟩
    · exact ⟨tgtView_lab _ _, tgtView_stage _ _⟩
  have hrole : ∀ a, (viewOf (R.lt t a)).role = (R.lt t a).mem.data.val := fun a => rfl
  set os := ((coLights (R.pos t) (R.lt t) i).map toKey).sort (· ≤ ·) |>.map fromKey with hos
  have hmem : ∀ v, v ∈ os ↔ ∃ a, a ≠ i ∧ viewOf (R.lt t a) = v := by
    intro v
    rw [hos, mem_os, hoth]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
      exact ⟨a, (Finset.mem_erase.mp (Finset.mem_val.mp ha)).1, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨R.lt t a, Multiset.mem_map.mpr
        ⟨a, Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩), rfl⟩, rfl⟩
  have hlen : os.length = k - 1 := by
    rw [hos, ← Multiset.coe_card, os_coe, hoth]; simp
  have hst : ∀ v ∈ os, v.r.stage = 0 := by
    intro v hv; obtain ⟨a, -, rfl⟩ := (hmem v).mp hv; exact (hview a).2
  have key : viewOf { (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)).1 with label := (R.lt t i).label } = tgtView k (R.lab i) ∧
      (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)).2 = .stay := by
    apply rootedRule_of_step k
    rotate_right 3
    · exact finish_tgt D k _
    · exact tgtView_role_lt k _
    · rw [R.label_eq, tgtView_lab]; rfl
    all_goals rcases hinv.2 i with hv | hv
    · intro revN; rw [hv]
      have hmn : (os.map (·.lab)).foldl min (R.lab i) = 0 := by
        by_cases hzi : z = i
        · subst hzi; have := (foldl_min_le (os.map (·.lab)) (R.lab z)).1; omega
        · have hz' : viewOf (R.lt t z) ∈ os := (hmem _).mpr ⟨z, hzi, rfl⟩
          have := (foldl_min_le (os.map (·.lab)) (R.lab i)).2 _ (List.mem_map.mpr ⟨_, hz', rfl⟩)
          rw [(hview z).1, hz] at this; omega
      exact stepInit_ok (R.lab i) k os hk hlen hmn
    · intro revN; rw [hv]
      refine step_tgt _ _ k (R.lab i) os hst ?_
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
        have hzt : viewOf (R.lt t z) = tgtView k 0 := by
          rcases hinv.2 z with h | h
          · exact absurd (congrArg View.role h) hzf
          · rw [h, hz]
        have hjz : j ≠ z := by rintro rfl; exact hzf hj
        have hij : i ≠ j := by
          rintro rfl
          exact tgtView_role_ne k (R.lab i) (by rw [← hv]; exact hj)
        have hiz : i ≠ z := by rintro rfl; exact hli hz
        have hcount : (os.filter isMem).length =
            ((Finset.univ.erase i).filter (fun a => isMem (viewOf (R.lt t a)) = true)).card := by
          rw [hos, os_filter_length, hoth, Multiset.map_map, Multiset.filter_map,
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
            simp [isMem, tgtView] at ha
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
      have := tgtView_role_ne k (R.lab i)
      simp [teamSize, this, tgtView_kk]
  refine ⟨?_, fun _ => ?_, fun h => absurd hi h⟩
  · rw [hp, key.2]; rfl
  · rw [hl]; exact key.1

theorem inv_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) : ∀ t, (∀ s < t, ∃ j, (R.lt s j).mem.data.val = 0) →
    Inv R t ∧ ∀ i, (∃ u < t, i ∈ R.act u) → viewOf (R.lt t i) = tgtView k (R.lab i)
  | 0, _ => ⟨⟨fun _ => rfl, fun i => Or.inl (by rw [R.hlt0 i]; simp [viewOf, rootedInit, decode_encode])⟩,
      fun _ ⟨_, hu, _⟩ => absurd hu (Nat.not_lt_zero _)⟩
  | t + 1, h => by
    obtain ⟨hinv, hdone⟩ := inv_run R hroot t (fun s hs => h s (by omega))
    obtain ⟨j, hj⟩ := h t (by omega)
    have hst := inv_step R hroot hinv hj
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

/-- **The start phase** takes at most one epoch. -/
theorem rootedRule_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) :
    ∃ t0, InitState R t0 ∧ ∀ r, EpochsBy R.act 1 r → t0 ≤ r := by
  classical
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := by
    by_contra hne
    push Not at hne
    choose s hs using fun i => R.hfair i 0
    obtain ⟨-, hdone⟩ := inv_run R hroot (Finset.univ.sup (fun i => s i + 1)) (fun u _ => hne u)
    obtain ⟨j, hj⟩ := hne (Finset.univ.sup (fun i => s i + 1))
    have hlt : s j < Finset.univ.sup (fun i => s i + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Finset.le_sup (f := fun i => s i + 1) (Finset.mem_univ j))
    have := hdone j ⟨s j, hlt, (hs j).2⟩
    exact tgtView_role_ne k (R.lab j) (by rw [← this]; exact hj)
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  obtain ⟨hinv, -⟩ := inv_run R hroot (Nat.find hex) hbefore
  refine ⟨Nat.find hex, ⟨hinv.1, fun i => ?_⟩, ?_⟩
  · rcases hinv.2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  · intro r hr
    simp only [EpochsBy] at hr
    obtain ⟨s, -, -, hall⟩ := hr
    by_contra hlt
    push Not at hlt
    obtain ⟨-, hd⟩ := inv_run R hroot r (fun u hu => hbefore u (by omega))
    have hq : ∀ i, (R.lt r i).mem.data.val ≠ 0 := by
      intro i h0
      obtain ⟨u, -, hu, hui⟩ := hall i
      have := hd i ⟨u, hu, hui⟩
      exact tgtView_role_ne k (R.lab i) (by rw [← this]; exact h0)
    exact absurd (Nat.find_min' hex hq) (by omega)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
