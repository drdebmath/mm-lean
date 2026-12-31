module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

@[expose] public section

/-!
# Runs of `rootedRule`: the all-settled configuration is stable (hub task 3406 split)

| source | Lean name | status |
|---|---|---|
| (definition) every agent has role `1` (settled) | `AllSettled` | DEFINED |
| (helper) settled agent among settled agents: role `1`, action `.stay` | `rootedRule_settled` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (stability part), for `rootedRule` | `allSettled_stable` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. The proof is mechanical:
a settled agent runs `stepSettled`; with every co-located light of role `1` no group member is
at the node, so it keeps role `1` and stays; idle agents keep their light and node (`hidle`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Every agent has role `1` (settled at its home) at round `t`. -/
def AllSettled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, (R.lt t i).mem.data.val = 1

/-- The decoded co-located lights of settled agents all have role `1`. -/
theorem os_role_one {D : ℕ} (others : Multiset (AMem rootedDs D))
    (h : ∀ m ∈ others, m.mem.data.val = 1) :
    ∀ v ∈ ((others.map toKey).sort (· ≤ ·)).map fromKey, v.role = 1 := by
  intro v hv
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hv
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hn)
  simp [fromKey, toKey, h m hm]

/-- A settled agent with no group member at its node keeps role `1` and stays. -/
theorem stepSettled_of_all (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : ∀ v ∈ os, v.role = 1) : stepSettled deg revN me os = ⟨1, me.r, none⟩ := by
  have hnil : os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    simp [isMem, h v hv]
  simp only [stepSettled, hnil, List.head?_nil]

/-- **One activation of a settled agent among settled agents**: role `1`, action `.stay`. -/
theorem rootedRule_settled {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (hown : own.mem.data.val = 1)
    (hoth : ∀ m ∈ others, m.mem.data.val = 1) :
    (rootedRule D deg rv own others).1.mem.data.val = 1 ∧
      (rootedRule D deg rv own others).2 = .stay := by
  have hos := os_role_one others hoth
  have hstep : ∀ revN, step deg revN (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey)
      = ⟨1, (viewOf own).r, none⟩ := by
    intro revN
    have hr : (viewOf own).role = 1 := hown
    unfold step
    rw [hr]
    exact stepSettled_of_all _ _ _ _ hos
  simp only [rootedRule, hstep]
  exact ⟨rfl, rfl⟩

/-- **Stability**: once every agent is settled, every agent stays settled and nobody moves
(`stepSettled` with no group member at the node returns `.stay` and keeps role `1`). -/
theorem allSettled_stable {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} (h : AllSettled R t) :
    ∀ t', t ≤ t' → AllSettled R t' ∧ ∀ i, R.pos t' i = R.pos t i := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact ⟨h, fun _ => rfl⟩
  | succ s _ ih =>
    obtain ⟨hs, hpos⟩ := ih
    have key : ∀ i, (R.lt (s + 1) i).mem.data.val = 1 ∧ R.pos (s + 1) i = R.pos s i := by
      intro i
      by_cases hi : i ∈ R.act s
      · obtain ⟨hp, hl⟩ := R.hact s i hi
        have hoth : ∀ m ∈ coLights (R.pos s) (R.lt s) i, m.mem.data.val = 1 := by
          intro m hm
          unfold coLights at hm
          obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hm
          exact hs a
        obtain ⟨h1, h2⟩ := rootedRule_settled (deg := R.G.degree (R.pos s i))
          (rv := R.G.rev (R.pos s i)) (hs i) hoth
        refine ⟨?_, ?_⟩
        · rw [hl]; exact h1
        · rw [hp, h2]; rfl
      · obtain ⟨hp, hl⟩ := R.hidle s i hi
        exact ⟨by rw [hl]; exact hs i, hp⟩
    exact ⟨fun i => (key i).1, fun i => (key i).2.trans (hpos i)⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
