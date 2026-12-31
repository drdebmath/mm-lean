module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Init
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Stable

@[expose] public section

/-!
# Runs of `rootedRule`: barriers of the group (hub task 3412 split)

A *barrier* is a round at which the group (the agents of role `2` or `3`) is non-empty, stands on
one node, and is entirely in stage `ARR` (`0`): the start of a probe batch (mode `0`) or of a
Retrace step (mode `1`/`2`). `entries R a b` counts the rounds of `[a, b)` at whose end a barrier
is entered; it counts the macro-steps (probe batches and Retrace moves) of
[Pattanayak2025OptimalAsync] Alg. 5/6.

| source | Lean name | status |
|---|---|---|
| (definition) group member, barrier, barrier entries | `IsMember`, `Barrier`, `entries` | DEFINED |
| (helper) after the start phase all agents are settled or at a barrier | `barrier_init` | PROVED |
| (helper) epochs: monotone in rounds, split, earlier start, fewer epochs | `epochsBy_mono_r`, `epochsBy_split`, `epochsBy_start`, `epochsBy_le_j` | PROVED |
| (helper) barrier entries add up over intervals; an entry is counted | `entries_add`, `entries_pos` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Agent `i` is a group member at round `t`: role `2` (unsettled) or `3` (helper). -/
def IsMember {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
  (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3

/-- **Barrier**: the group is non-empty, all its members stand on one node, all in stage `ARR`. -/
def Barrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∃ i, IsMember R t i) ∧
    ∀ i j, IsMember R t i → IsMember R t j →
      R.pos t i = R.pos t j ∧ (decode (R.lt t i).reg).stage = 0

open Classical in
/-- The number of rounds `u ∈ [a, b)` at whose end a barrier is entered. -/
noncomputable def entries {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (a b : ℕ) :
    ℕ :=
  ((Finset.Ico a b).filter (fun u => ¬ Barrier R u ∧ Barrier R (u + 1))).card

theorem barrier_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (h : InitState R t0) :
    AllSettled R t0 ∨ Barrier R t0 := by
  obtain ⟨hpos, hv⟩ := h
  have hrole : ∀ i, (R.lt t0 i).mem.data.val = (viewOf (R.lt t0 i)).role := fun _ => rfl
  have hst : ∀ i, (decode (R.lt t0 i).reg).stage = (viewOf (R.lt t0 i)).r.stage := fun _ => rfl
  by_cases hall : ∀ i, R.lab i = 0
  · left
    intro i
    rw [hrole, hv i, ite_eq_left (hall i)]
  · right
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    have hmem : ∀ i, IsMember R t0 i → R.lab i ≠ 0 := by
      intro i hi h0
      unfold IsMember at hi
      rw [hrole, hv i, ite_eq_left h0] at hi
      simp at hi
    refine ⟨⟨i0, Or.inl (by rw [hrole, hv i0, ite_eq_right hi0])⟩, fun i j hi _ => ⟨?_, ?_⟩⟩
    · rw [hpos i, hpos j]; exact hroot i j
    · rw [hst, hv i, ite_eq_right (hmem i hi)]

theorem epochsBy_mono_r {ι : Type*} (σ : MobilityMatters.Schedule.RoundSchedule ι) :
    ∀ (j r r' : ℕ), EpochsBy σ j r → r ≤ r' → EpochsBy σ j r'
  | 0, _, _, _, _ => trivial
  | j + 1, r, r', ⟨s, hs, hj, hall⟩, hr =>
    ⟨s, le_trans hs hr, hj, fun i => by
      obtain ⟨u, h1, h2, h3⟩ := hall i; exact ⟨u, h1, lt_of_lt_of_le h2 hr, h3⟩⟩

theorem epochsBy_split {ι : Type*} (σ : MobilityMatters.Schedule.RoundSchedule ι) (a : ℕ) :
    ∀ (b r : ℕ), EpochsBy σ (a + b) r →
      ∃ s ≤ r, EpochsBy σ a s ∧ EpochsBy (fun u => σ (s + u)) b (r - s)
  | 0, r, h => ⟨r, le_rfl, h, trivial⟩
  | b + 1, r, ⟨s, hs, hj, hall⟩ => by
    obtain ⟨s', hs', ha, hb⟩ := epochsBy_split σ a b s hj
    refine ⟨s', le_trans hs' hs, ha, s - s', by omega, hb, fun i => ?_⟩
    obtain ⟨u, h1, h2, h3⟩ := hall i
    refine ⟨u - s', by omega, by omega, ?_⟩
    show i ∈ σ (s' + (u - s'))
    rwa [show s' + (u - s') = u by omega]

theorem epochsBy_le_j {ι : Type*} (σ : MobilityMatters.Schedule.RoundSchedule ι) {j j' r : ℕ} (h : EpochsBy σ j' r)
    (hj : j ≤ j') : EpochsBy σ j r := by
  obtain ⟨s, hs, ha, -⟩ := epochsBy_split σ j (j' - j) r (by rwa [Nat.add_sub_cancel' hj])
  exact epochsBy_mono_r σ j s r ha hs

theorem epochsBy_start {ι : Type*} (σ : MobilityMatters.Schedule.RoundSchedule ι) {a a' : ℕ} (ha : a' ≤ a) :
    ∀ (j r : ℕ), EpochsBy (fun u => σ (a + u)) j r →
      EpochsBy (fun u => σ (a' + u)) j (r + (a - a'))
  | 0, _, _ => trivial
  | j + 1, r, ⟨s, hs, hj, hall⟩ => by
    refine ⟨s + (a - a'), by omega, epochsBy_start σ ha j s hj, fun i => ?_⟩
    obtain ⟨u, h1, h2, h3⟩ := hall i
    refine ⟨u + (a - a'), by omega, by omega, ?_⟩
    show i ∈ σ (a' + (u + (a - a')))
    rwa [show a' + (u + (a - a')) = a + u by omega]

theorem entries_add {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) : entries R a c = entries R a b + entries R b c := by
  classical
  unfold entries
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

theorem entries_pos {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t t' : ℕ}
    (h : t < t') (h1 : ¬ Barrier R (t' - 1)) (h2 : Barrier R t') : 1 ≤ entries R t t' := by
  classical
  unfold entries
  apply Finset.card_pos.mpr
  refine ⟨t' - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h1, ?_⟩⟩
  rwa [show t' - 1 + 1 = t' by omega]

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
