module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The blacklist of [Dieudonne2014Mischief] allows more than `2 n ^ 2` interruptions (hub task #7079)

Source: [Dieudonne2014Mischief], Sect. 3.1: Algorithm Weak-Byz-Known-Size (p. 1:7, synopsis p. 1:8),
Definition 3.1 and Lemma 3.2 (p. 1:8), Lemma 3.4 (p. 1:9), Theorem 3.6 (p. 1:10).

**The definition** (p. 1:8). `MyGroup_a(t)` is the set of agents at the node of `a` in round `t`.
`BlackList_a(t)` is the set `B ⊂ MyGroup_a(t)` of largest size such that for all `a' ∈ B` there exist
`t' < t'' ≤ t` with (1) `MyGroup_a(t) \ B ⊆ MyGroup_a(t') \ B`, (2) `MyGroup_a(t) \ B ⊆
MyGroup_a(t'') \ B`, (3) `a' ∈ MyGroup_a(t') \ MyGroup_a(t'')`. We write `B ⊆ MyGroup_a(t)`; for an
agent that is in all its own groups the two readings agree (`blackList_ssubset`).

**The lemma** (p. 1:9). "For any good agent `a`, the number of interruptions to the procedure `TZ`
performed by `a` during any execution of Algorithm Weak-Byz-Known-Size in a graph of size `n` is less
than `2n²`." An interruption occurs when the group changes (p. 1:7; synopsis p. 1:8); the printed
proof counts only the changes caused by agents that are not blacklisted. We therefore count the
changes of the nonblacklisted part of the group (`Lemma34`), and also only the changes of its smallest
label, the parameter of `TZ` (`Lemma34Label`), which are the fewest. Both bounds fail.

**What is formalised, and what is not.** A history here is a *play of groups* `G : ℕ → Finset ℕ`: the
groups that one agent meets, round by round from its wake-up. It is not a run in a graph: there is no
graph, no procedure `TZ` and no program in this file. The printed proof of Lemma 3.4 uses nothing but
the groups, so `not_Lemma34` refutes that argument and the bound for plays. That the play below occurs
in an execution (on the complete graph, where a Byzantine agent can be with `a` or away from it in
each round) is argued in the note on #7072 and is NOT proved here. **Theorem 3.6 itself is not
refuted**: it says that gathering is possible within some time, and only its printed proof uses
Lemma 3.4. Lemma 3.2 is correct (`existsUnique_blackList`).

**The play.** `play a 0` is `a` alone. `play a (m + 1)` is `play a m`, then `play a m` with agent
`m + 1` present, then `a` alone. While `m + 1` is present it has never left, so it is not blacklisted,
and conditions (1) and (2) admit only rounds in which it was present: its arrival voids every earlier
blacklisting. So all blacklists are empty, and each of the `2 ^ (m + 1) - 2` steps changes the smallest
nonblacklisted label. The printed proof charges any two interruptions by `b` to a different agent `c`;
here the same `c` is charged many times.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Definition 3.1, p. 1:8 | `Justified`, `IsBlackList`, `blackList` | DEFINED, over a play of groups |
| "largest", Lemma 3.2, p. 1:8 | `existsUnique_blackList` | PROVED; any play, any round, no hypothesis |
| empty group, Def. 3.1, p. 1:8 | `blackList_eq_empty` | PROVED; the group of the round is empty |
| `⊂` in Def. 3.1, p. 1:8 | `blackList_ssubset` | PROVED; the agent is in all its groups up to the round |
| Lemma 3.4, p. 1:9, changes of the nonblacklisted set | `Lemma34` | STATED for plays; FALSE |
| its negation | `not_Lemma34` | PROVED; no hypothesis (`n = 7`: 126 changes, bound 98) |
| Lemma 3.4, p. 1:9, changes of the smallest nonblacklisted label | `Lemma34Label` | STATED for plays; FALSE |
| its negation | `not_Lemma34Label` | PROVED; no hypothesis |
| the count `2 ^ (m + 1) - 2` | `play_changes_kernel`, `play_changes_lead` | PROVED; every `m`, `m < a` |
| at least `2 n ^ 2` changes for every `n ≥ 7` | `exists_play_changes` | PROVED; `7 ≤ n`, a team of `n` agents |
| the case `n = 8` of #7072 | `play_eight` | PROVED; 254 changes, bound 128 |
| the play in a graph; Theorem 3.6, p. 1:10 | none | NOT FORMALISED here; Theorem 3.6 is not refuted |
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.BlacklistCounterexample

/-! ## Definition 3.1 -/

section Definition

variable {α : Type*} [DecidableEq α]

/-- The condition of Definition 3.1 (p. 1:8) on a set `B` of agents of the group of round `t`: each
agent of `B` left, between two rounds `t' < t'' ≤ t` whose groups contain the rest of the group. -/
def Justified (G : ℕ → Finset α) (t : ℕ) (B : Finset α) : Prop :=
  B ⊆ G t ∧ ∀ b ∈ B, ∃ t' t'', t' < t'' ∧ t'' ≤ t ∧
    G t \ B ⊆ G t' \ B ∧ G t \ B ⊆ G t'' \ B ∧ b ∈ G t' \ G t''

/-- `B` is a blacklist of round `t` (Definition 3.1, p. 1:8): a justified set of largest size. -/
def IsBlackList (G : ℕ → Finset α) (t : ℕ) (B : Finset α) : Prop :=
  Justified G t B ∧ ∀ C, Justified G t C → C.card ≤ B.card

/-- The union step of the proof of Lemma 3.2 (p. 1:8). -/
theorem Justified.union {G : ℕ → Finset α} {t : ℕ} {B C : Finset α} (hB : Justified G t B)
    (hC : Justified G t C) : Justified G t (B ∪ C) := by
  refine ⟨Finset.union_subset hB.1 hC.1, fun b hb => ?_⟩
  have key : ∀ (D : Finset α) (s : ℕ), D ⊆ B ∪ C → G t \ D ⊆ G s \ D →
      G t \ (B ∪ C) ⊆ G s \ (B ∪ C) := by
    intro D s hD h x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨(Finset.mem_sdiff.1 (h (Finset.mem_sdiff.2 ⟨hx.1, fun hh => hx.2 (hD hh)⟩))).1, hx.2⟩
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨t', t'', h1, h2, h3, h4, h5⟩ := hB.2 b hb
    exact ⟨t', t'', h1, h2, key B t' Finset.subset_union_left h3,
      key B t'' Finset.subset_union_left h4, h5⟩
  · obtain ⟨t', t'', h1, h2, h3, h4, h5⟩ := hC.2 b hb
    exact ⟨t', t'', h1, h2, key C t' Finset.subset_union_right h3,
      key C t'' Finset.subset_union_right h4, h5⟩

/-- Lemma 3.2 (p. 1:8), with existence: every round has exactly one blacklist. -/
theorem existsUnique_blackList (G : ℕ → Finset α) (t : ℕ) : ∃! B, IsBlackList G t B := by
  classical
  have hne : ((G t).powerset.filter (Justified G t)).Nonempty :=
    ⟨∅, by simp [Justified]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hB' : IsBlackList G t B := ⟨(Finset.mem_filter.1 hB).2, fun C hC =>
    hmax C (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hC.1, hC⟩)⟩
  refine ⟨B, hB', fun C hC => ?_⟩
  have hU := hB'.1.union hC.1
  have h1 : B = B ∪ C := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hB'.2 _ hU)
  have h2 : C = B ∪ C := Finset.eq_of_subset_of_card_le Finset.subset_union_right (hC.2 _ hU)
  exact h2.trans h1.symm

/-- `BlackList_a(t)` of Definition 3.1 (p. 1:8), for the agent that meets the groups `G`. -/
noncomputable def blackList (G : ℕ → Finset α) (t : ℕ) : Finset α :=
  (existsUnique_blackList G t).exists.choose

theorem blackList_spec (G : ℕ → Finset α) (t : ℕ) : IsBlackList G t (blackList G t) :=
  (existsUnique_blackList G t).exists.choose_spec

/-- The first sentence of Definition 3.1 (p. 1:8): an empty group has an empty blacklist. -/
theorem blackList_eq_empty {G : ℕ → Finset α} {t : ℕ} (h : G t = ∅) : blackList G t = ∅ :=
  Finset.subset_empty.1 (h ▸ (blackList_spec G t).1.1)

/-- An agent that is in all its own groups is not on its own blacklist, so the blacklist is a proper
subset of the group: `⊂` and `⊆` give the same Definition 3.1. -/
theorem blackList_ssubset {G : ℕ → Finset α} {t : ℕ} {a : α} (h : ∀ s ≤ t, a ∈ G s) :
    blackList G t ⊂ G t := by
  refine (Finset.ssubset_iff_of_subset (blackList_spec G t).1.1).2 ⟨a, h t le_rfl, fun ha => ?_⟩
  obtain ⟨t', t'', -, h2, -, -, h5⟩ := (blackList_spec G t).1.2 a ha
  exact (Finset.mem_sdiff.1 h5).2 (h t'' h2)

/-- The nonblacklisted agents of the group of round `t`. -/
noncomputable def kernel (G : ℕ → Finset α) (t : ℕ) : Finset α := G t \ blackList G t

end Definition

/-! ## Lemma 3.4 -/

/-- The smallest nonblacklisted label of round `t`: the parameter of the procedure `TZ` (p. 1:7). -/
noncomputable def lead (G : ℕ → Finset ℕ) (t : ℕ) : WithTop ℕ := (kernel G t).min

/-- How many of the first `T` steps change the value of `f`. -/
def stepChanges {β : Type*} [DecidableEq β] (f : ℕ → β) (T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => f t ≠ f (t + 1)).card

/-- Lemma 3.4 (p. 1:9) for plays of groups: an agent `a` of a team of at most `n` agents sees its
nonblacklisted set change less than `2 n ^ 2` times. FALSE: `not_Lemma34`. -/
def Lemma34 : Prop :=
  ∀ (n : ℕ) (team : Finset ℕ) (a : ℕ) (G : ℕ → Finset ℕ), team.card ≤ n →
    (∀ t, a ∈ G t ∧ G t ⊆ team) → ∀ T, stepChanges (kernel G) T < 2 * n ^ 2

/-- Lemma 3.4 (p. 1:9) for plays of groups, counting only the changes of the smallest nonblacklisted
label. FALSE: `not_Lemma34Label`. -/
def Lemma34Label : Prop :=
  ∀ (n : ℕ) (team : Finset ℕ) (a : ℕ) (G : ℕ → Finset ℕ), team.card ≤ n →
    (∀ t, a ∈ G t ∧ G t ⊆ team) → ∀ T, stepChanges (lead G) T < 2 * n ^ 2

/-- A change of the smallest label is a change of the nonblacklisted set. -/
theorem stepChanges_lead_le (G : ℕ → Finset ℕ) (T : ℕ) :
    stepChanges (lead G) T ≤ stepChanges (kernel G) T := by
  refine Finset.card_le_card fun t ht => ?_
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun h => ht.2 (congrArg Finset.min h)⟩

theorem Lemma34.label (h : Lemma34) : Lemma34Label := fun n team a G hn hG T =>
  (stepChanges_lead_le G T).trans_lt (h n team a G hn hG T)

theorem stepChanges_eq {β : Type*} [DecidableEq β] {f : ℕ → β} {T : ℕ}
    (h : ∀ t < T, f t ≠ f (t + 1)) : stepChanges f T = T := by
  rw [stepChanges, Finset.filter_true_of_mem fun t ht => h t (Finset.mem_range.1 ht),
    Finset.card_range]

/-! ## The play -/

/-- The number of rounds of `play a m`. -/
def len (m : ℕ) : ℕ := 2 ^ (m + 1) - 1

theorem len_zero : len 0 = 1 := rfl

theorem len_succ (m : ℕ) : len (m + 1) = 2 * len m + 1 := by
  have := Nat.one_le_two_pow (n := m + 1)
  rw [len, len, pow_succ 2 (m + 1)]
  omega

theorem len_pos (m : ℕ) : 0 < len m := by
  cases m with
  | zero => simp [len_zero]
  | succ m => rw [len_succ]; omega

/-- The groups that agent `a` meets: `play a (m + 1)` is `play a m`, then `play a m` with agent
`m + 1` present, then `a` alone (for ever). -/
def play (a : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => {a}
  | m + 1, t => if t < len m then play a m t
      else if t < 2 * len m then insert (m + 1) (play a m (t - len m)) else {a}

/-- The smallest label of `play a m`. -/
def low (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => a
  | m + 1, t => if t < len m then low a m t
      else if t < 2 * len m then min (m + 1) (low a m (t - len m)) else a

theorem play_first (a m : ℕ) {t : ℕ} (h : t < len m) : play a (m + 1) t = play a m t := by
  simp [play, h]

theorem play_second (a m : ℕ) {t : ℕ} (h : len m ≤ t) (h' : t < 2 * len m) :
    play a (m + 1) t = insert (m + 1) (play a m (t - len m)) := by
  simp [play, h', Nat.not_lt.2 h]

theorem play_last (a m : ℕ) {t : ℕ} (h : 2 * len m ≤ t) : play a (m + 1) t = {a} := by
  have h1 : ¬ t < len m := by omega
  simp [play, h1, Nat.not_lt.2 h]

theorem mem_play (a m t : ℕ) : a ∈ play a m t := by
  induction m generalizing t with
  | zero => simp [play]
  | succ m ih =>
    unfold play
    split_ifs
    · exact ih t
    · exact Finset.mem_insert_of_mem (ih _)
    · simp

/-- The team of the play: `a` and the agents `1, …, m`. -/
theorem play_subset (a m t : ℕ) : play a m t ⊆ insert a (Finset.Icc 1 m) := by
  induction m generalizing t with
  | zero => simp [play]
  | succ m ih =>
    have h : insert a (Finset.Icc 1 m) ⊆ insert a (Finset.Icc 1 (m + 1)) :=
      Finset.insert_subset_insert _ (Finset.Icc_subset_Icc_right (Nat.le_succ m))
    unfold play
    split_ifs
    · exact (ih t).trans h
    · exact Finset.insert_subset (by simp) ((ih _).trans h)
    · simp

theorem succ_notMem_play {a m : ℕ} (h : m + 1 < a) (t : ℕ) : m + 1 ∉ play a m t := fun hh => by
  have := play_subset a m t hh
  simp only [Finset.mem_insert, Finset.mem_Icc] at this
  omega

/-- In the play every justified set is empty: nobody is ever blacklisted. -/
theorem justified_play {a m : ℕ} (hm : m < a) (t : ℕ) (B : Finset ℕ)
    (hB : Justified (play a m) t B) : B = ∅ := by
  induction m generalizing t B with
  | zero =>
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨t', t'', -, -, -, -, h5⟩ := hB.2 b hb
    simp [play] at h5
  | succ m ih =>
    have ih := ih (by omega)
    obtain ⟨hsub, hB⟩ := hB
    rcases lt_or_ge t (len m) with ht | ht
    · refine ih t B ⟨play_first a m ht ▸ hsub, fun b hb => ?_⟩
      obtain ⟨t', t'', h1, h2, h3⟩ := hB b hb
      rw [play_first a m ht, play_first a m (show t' < len m by omega),
        play_first a m (show t'' < len m by omega)] at h3
      exact ⟨t', t'', h1, h2, h3⟩
    rcases lt_or_ge t (2 * len m) with ht' | ht'
    · -- the new agent is present exactly in the rounds of the second part
      have hnew : ∀ s ≤ t, m + 1 ∈ play a (m + 1) s → len m ≤ s := by
        intro s _ hs
        by_contra hlt
        rw [play_first a m (by omega)] at hs
        exact succ_notMem_play hm s hs
      have hpres : ∀ s, len m ≤ s → s ≤ t → m + 1 ∈ play a (m + 1) s := by
        intro s h1 h2
        rw [play_second a m h1 (by omega)]
        exact Finset.mem_insert_self _ _
      have hnot : m + 1 ∉ B := by
        intro hb
        obtain ⟨t', t'', h1, h2, -, -, h5⟩ := hB _ hb
        rw [Finset.mem_sdiff] at h5
        have := hnew t' (by omega) h5.1
        exact h5.2 (hpres t'' (by omega) h2)
      refine ih (t - len m) B ⟨fun b hb => ?_, fun b hb => ?_⟩
      · have := hsub hb
        rw [play_second a m ht ht', Finset.mem_insert] at this
        exact this.resolve_left fun h => hnot (h ▸ hb)
      · obtain ⟨t', t'', h1, h2, h3, h4, h5⟩ := hB b hb
        have hin : m + 1 ∈ play a (m + 1) t \ B := Finset.mem_sdiff.2 ⟨hpres t ht le_rfl, hnot⟩
        have h1' := hnew t' (by omega) (Finset.mem_sdiff.1 (h3 hin)).1
        have cut : ∀ s, len m ≤ s → s ≤ t → play a (m + 1) t \ B ⊆ play a (m + 1) s \ B →
            play a m (t - len m) \ B ⊆ play a m (s - len m) \ B := by
          intro s hs hst h x hx
          rw [Finset.mem_sdiff] at hx
          have hx' := h (Finset.mem_sdiff.2 ⟨by
            rw [play_second a m ht ht']; exact Finset.mem_insert_of_mem hx.1, hx.2⟩)
          rw [play_second a m hs (by omega), Finset.mem_sdiff, Finset.mem_insert] at hx'
          refine Finset.mem_sdiff.2 ⟨hx'.1.resolve_left fun hxm => ?_, hx.2⟩
          exact succ_notMem_play hm _ (hxm ▸ hx.1)
        refine ⟨t' - len m, t'' - len m, by omega, by omega, cut t' h1' (by omega) h3,
          cut t'' (by omega) h2 h4, ?_⟩
        rw [play_second a m h1' (by omega), play_second a m (show len m ≤ t'' by omega) (by omega),
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert] at h5
        exact Finset.mem_sdiff.2 ⟨h5.1.resolve_left fun h => hnot (h ▸ hb), fun h => h5.2 (Or.inr h)⟩
    · refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
      have hba := hsub hb
      rw [play_last a m ht', Finset.mem_singleton] at hba
      obtain ⟨t', t'', -, -, -, -, h5⟩ := hB b hb
      exact (Finset.mem_sdiff.1 h5).2 (hba ▸ mem_play a (m + 1) t'')

/-- All blacklists of the play are empty, so the nonblacklisted set is the whole group. -/
theorem kernel_play {a m : ℕ} (hm : m < a) : kernel (play a m) = play a m := by
  funext t
  rw [kernel, justified_play hm t _ (blackList_spec _ t).1, Finset.sdiff_empty]

/-! ## The count -/

theorem min_play (a m t : ℕ) : (play a m t).min = WithTop.some (low a m t) := by
  induction m generalizing t with
  | zero => simp [play, low]
  | succ m ih =>
    unfold play low
    split_ifs
    · exact ih t
    · rw [Finset.min_insert, ih, WithTop.coe_min]
    · simp

theorem low_cases (a m t : ℕ) : low a m t ≤ m ∨ low a m t = a := by
  induction m generalizing t with
  | zero => exact Or.inr rfl
  | succ m ih =>
    unfold low
    split_ifs
    · have := ih t
      omega
    · exact Or.inl (min_le_left _ _)
    · exact Or.inr rfl

theorem low_start (a m : ℕ) : low a m 0 = a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [low, len_pos m, ih]

theorem low_end (a m : ℕ) : low a m (len m - 1) = a := by
  cases m with
  | zero => rfl
  | succ m =>
    have := len_pos m
    have h1 : ¬ len (m + 1) - 1 < len m := by rw [len_succ]; omega
    have h2 : ¬ len (m + 1) - 1 < 2 * len m := by rw [len_succ]; omega
    simp only [low, ite_eq_right h1, ite_eq_right h2]

/-- Every step of the play changes the smallest label. -/
theorem low_step {a m : ℕ} (hm : m < a) {t : ℕ} (ht : t + 1 < len m) :
    low a m t ≠ low a m (t + 1) := by
  induction m generalizing t with
  | zero => rw [len_zero] at ht; omega
  | succ m ih =>
    have ih := fun {t} => ih (by omega) (t := t)
    rw [len_succ] at ht
    have hpos := len_pos m
    have hs := low_start a m
    have he := low_end a m
    rcases lt_trichotomy (t + 1) (len m) with h | h | h
    · simpa [low, h, show t < len m by omega] using ih h
    · have e1 : low a (m + 1) t = a := by
        rw [low, ite_eq_left (by omega), show t = len m - 1 by omega, he]
      have e2 : low a (m + 1) (t + 1) = m + 1 := by
        rw [low, ite_eq_right (by omega), ite_eq_left (by omega), h, Nat.sub_self, hs]
        omega
      omega
    · have e1 : low a (m + 1) t = min (m + 1) (low a m (t - len m)) := by
        rw [low, ite_eq_right (by omega), ite_eq_left (by omega)]
      rcases lt_or_ge (t + 1) (2 * len m) with h' | h'
      · have e2 : low a (m + 1) (t + 1) = min (m + 1) (low a m (t - len m + 1)) := by
          rw [low, ite_eq_right (by omega), ite_eq_left h', show t + 1 - len m = t - len m + 1 by omega]
        have h3 := ih (t := t - len m) (by omega)
        have h4 := low_cases a m (t - len m)
        have h5 := low_cases a m (t - len m + 1)
        omega
      · have e2 : low a (m + 1) (t + 1) = a := by
          rw [low, ite_eq_right (by omega), ite_eq_right (by omega)]
        omega

/-- The smallest nonblacklisted label changes in each of the `2 ^ (m + 1) - 2` steps of the play. -/
theorem play_changes_lead {a m : ℕ} (hm : m < a) :
    stepChanges (lead (play a m)) (2 ^ (m + 1) - 2) = 2 ^ (m + 1) - 2 := by
  refine stepChanges_eq fun t ht => ?_
  rw [lead, lead, kernel_play hm, min_play, min_play]
  exact fun h => low_step hm (by rw [len]; omega) (WithTop.coe_injective h)

/-- The nonblacklisted set changes in each of the `2 ^ (m + 1) - 2` steps of the play. -/
theorem play_changes_kernel {a m : ℕ} (hm : m < a) :
    stepChanges (kernel (play a m)) (2 ^ (m + 1) - 2) = 2 ^ (m + 1) - 2 := by
  refine le_antisymm ?_ ((play_changes_lead hm).ge.trans (stepChanges_lead_le _ _))
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- The case `n = 8` (seven Byzantine agents): 254 changes, against the claimed bound 128. -/
theorem play_eight : stepChanges (kernel (play 8 7)) 254 = 254 ∧ 2 * 8 ^ 2 = 128 :=
  ⟨play_changes_kernel (a := 8) (m := 7) (by norm_num), by norm_num⟩

theorem two_mul_sq_le {n : ℕ} (hn : 7 ≤ n) : 2 * n ^ 2 ≤ 2 ^ n - 2 := by
  have h : 2 * n ^ 2 + 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  omega

/-- For every `n ≥ 7` a team of `n` agents has a play with `2 ^ n - 2 ≥ 2 n ^ 2` changes of the
smallest nonblacklisted label. -/
theorem exists_play_changes {n : ℕ} (hn : 7 ≤ n) :
    ∃ (team : Finset ℕ) (a : ℕ) (G : ℕ → Finset ℕ), team.card = n ∧
      (∀ t, a ∈ G t ∧ G t ⊆ team) ∧
      stepChanges (lead G) (2 ^ n - 2) = 2 ^ n - 2 ∧ 2 * n ^ 2 ≤ 2 ^ n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨insert (m + 1) (Finset.Icc 1 m), m + 1, play (m + 1) m, ?_,
    fun t => ⟨mem_play _ _ _, play_subset _ _ _⟩, play_changes_lead (Nat.lt_succ_self m),
    two_mul_sq_le hn⟩
  rw [Finset.card_insert_of_notMem (by simp), Nat.card_Icc]
  omega

/-- Lemma 3.4 (p. 1:9) fails for plays, even if only changes of the smallest nonblacklisted label
count. -/
theorem not_Lemma34Label : ¬ Lemma34Label := by
  intro h
  obtain ⟨team, a, G, hc, hG, h1, h2⟩ := exists_play_changes le_rfl
  have := h 7 team a G hc.le hG (2 ^ 7 - 2)
  omega

/-- Lemma 3.4 (p. 1:9) fails for plays: the blacklist of Definition 3.1 does not bound the number of
changes of the nonblacklisted set by `2 n ^ 2`. -/
theorem not_Lemma34 : ¬ Lemma34 := fun h => not_Lemma34Label h.label

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.BlacklistCounterexample
