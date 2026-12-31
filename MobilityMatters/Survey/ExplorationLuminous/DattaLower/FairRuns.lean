module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.ZMod.Defs

@[expose] public section

/-!
# Fair runs from finite schedules (infrastructure for Datta et al. 2013, Theorem 3.1)

Subtask of hub task 13.  [Datta2013Local] proves its negative results through Theorem 2.1 (p. 5):
if the scheduler can bring the robots back to a configuration it cannot distinguish from an
earlier one, the protocol does not terminate.  The paper replays the actions and stops there;
the replayed computation has to be shown fair and never constant
(`proof/datta2013-local-notes.md`).  This file proves the two facts that make the argument
rigorous, for an arbitrary deterministic round function `next`:

* `exists_fair_run`: if a class `C` of position functions is **recurrent** -- from every member,
  for every robot, some finite schedule activates that robot, changes the positions at some
  round and ends in the class again -- then from any position function from which a finite
  schedule reaches `C` there is an infinite schedule that activates every robot infinitely
  often and whose positions change infinitely often.  No symmetry of the ring is transported:
  the symmetry is in the choice of `C` (for example "the robots occupy an interval").
* `exists_frozen_run`: after a finite schedule that ends where every robot can stay, the
  schedule that activates everybody for ever is fair and visits only the positions of the
  finite schedule.

`ringNext` is one round of the abstract robots of `DattaLower/Abstract.lean` written out (that
file must import the files of the cases, so they cannot import its definitions; `Abstract.lean`
proves `ringNext R p s o i = if i ∈ s then dest R p i (o i) else p i` by `rfl`).  `Defeats n k R`
is the conclusion of `Abstract.datta_abstract` in these terms.

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] §2, p. 4 (one round of the semi-synchronous scheduler) | `ringNext`, `exec` | DEFINED |
| Theorem 3.1, p. 12, conclusion for one rule | `Defeats` | DEFINED |
| Theorem 2.1, p. 5 (repaired: recurrent class) | `exists_fair_run` | PROVED |
| deadlock with an unvisited node (proof of Lemma 3.8, p. 10) | `exists_frozen_run` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- **One round on the ring**: the robots of `s` move by the rule `R`, read on the positions `p`
with the orientations `o` (numbers of robots on the node behind, on the own node and on the node
ahead; stay, step back or step ahead), the others stay. -/
def ringNext {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (s : Finset (Fin k)) (o : Fin k → Bool) (i : Fin k) : ZMod n :=
  if i ∈ s then
    match R ((Finset.univ.filter (fun j => p j = p i - (if o i then 1 else -1))).card)
        ((Finset.univ.filter (fun j => p j = p i)).card)
        ((Finset.univ.filter (fun j => p j = p i + (if o i then 1 else -1))).card) with
    | none => p i
    | some false => p i - (if o i then 1 else -1)
    | some true => p i + (if o i then 1 else -1)
  else p i

/-- The positions after a finite schedule (the activated robots and the orientations of every
round). -/
def exec {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α) :
    (ι → α) → List (Finset ι × (ι → Bool)) → ι → α
  | p, [] => p
  | p, s :: l => exec next (next p s.1 s.2) l

/-- **The scheduler defeats the rule `R`** on the ring of `n` nodes with `k` robots: from some
towerless start there is a fair run in which the robots do not both visit every node and
eventually stop. -/
def Defeats (n k : ℕ) (R : ℕ → ℕ → ℕ → Option Bool) : Prop :=
  ∃ pos₀ : Fin k → ZMod n, Function.Injective pos₀ ∧
    ∃ (pos : ℕ → Fin k → ZMod n) (act : ℕ → Finset (Fin k)) (orient : ℕ → Fin k → Bool),
      pos 0 = pos₀ ∧ (∀ t, pos (t + 1) = ringNext R (pos t) (act t) (orient t)) ∧
      (∀ i t, ∃ t' ≥ t, i ∈ act t') ∧
      ¬ ((∀ v : ZMod n, ∃ t i, pos t i = v) ∧ ∃ T, ∀ t ≥ T, pos t = pos T)

/-- A finite schedule in two parts. -/
theorem exec_append {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (p : ι → α) (l l' : List (Finset ι × (ι → Bool))) :
    exec next p (l ++ l') = exec next (exec next p l) l' := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => exact ih _

/-- The state of the scheduler that plays one segment after the other: the positions, the rounds
of the current segment still to play, and the number of segments started. -/
structure SchedState (ι α : Type*) where
  /-- the positions -/
  p : ι → α
  /-- the rounds of the current segment still to play -/
  rem : List (Finset ι × (ι → Bool))
  /-- the number of segments started -/
  m : ℕ

/-- One round of the scheduler: the next round of the current segment, or the first round of the
segment `seg p m` when the current one is finished.  The new state and the round played. -/
def schedStep {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (st : SchedState ι α) :
    SchedState ι α × (Finset ι × (ι → Bool)) :=
  match st.rem with
  | s :: l => (⟨next st.p s.1 s.2, l, st.m⟩, s)
  | [] =>
    match seg st.p st.m with
    | s :: l => (⟨next st.p s.1 s.2, l, st.m + 1⟩, s)
    | [] => (⟨next st.p ∅ (fun _ => false), [], st.m + 1⟩, (∅, fun _ => false))

/-- The state after `j` rounds. -/
def schedIter {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) : ℕ → SchedState ι α → SchedState ι α
  | 0, st => st
  | j + 1, st => schedIter next seg j (schedStep next seg st).1

/-- Playing `a + b` rounds is playing `a` rounds and then `b` more, from the state reached: the
iteration `schedIter` composes additively in the number of rounds, for every state `st`. It is
proved by induction on `a`. Uses: `schedIter_succ`, and in `exists_fair_run` the splitting of a
run at the end of a segment (the boundary step `hbound`, the activation of the robot of the
segment, and the change of positions in the segment). -/
theorem schedIter_add {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (a b : ℕ) (st : SchedState ι α) :
    schedIter next seg (a + b) st = schedIter next seg b (schedIter next seg a st) := by
  induction a generalizing st with
  | zero => simp [schedIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih _

/-- The state after `t + 1` rounds is the state after one more `schedStep` from the state after `t`
rounds (the first component of the pair returned by `schedStep`). It follows from
`schedIter_add` with one round. Use: in `exists_fair_run`, together with `schedStep_p`, it shows
that the positions of the constructed run obey `pos (t + 1) = next (pos t) (act t) (orient t)`. -/
theorem schedIter_succ {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (t : ℕ) (st : SchedState ι α) :
    schedIter next seg (t + 1) st = (schedStep next seg (schedIter next seg t st)).1 := by
  rw [schedIter_add]
  rfl

/-- The positions after a round are those of `next` on the round played. -/
theorem schedStep_p {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (st : SchedState ι α) :
    (schedStep next seg st).1.p =
      next st.p (schedStep next seg st).2.1 (schedStep next seg st).2.2 := by
  unfold schedStep
  split
  · rfl
  · split <;> rfl

/-- Playing the first `j` rounds of the current segment. -/
theorem schedIter_drain {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (j : ℕ) :
    ∀ (l : List (Finset ι × (ι → Bool))) (p : ι → α) (m : ℕ), j ≤ l.length →
      schedIter next seg j ⟨p, l, m⟩ = ⟨exec next p (l.take j), l.drop j, m⟩ := by
  induction j with
  | zero => intro l p m _; simp [schedIter, exec]
  | succ j ih =>
    intro l p m hj
    cases l with
    | nil => simp at hj
    | cons s l =>
      have hj' : j ≤ l.length := by simpa using hj
      show schedIter next seg j ⟨next p s.1 s.2, l, m⟩ = _
      rw [ih l _ m hj']
      simp [exec]

/-- The round played from a state whose current segment has `j` rounds played. -/
theorem schedStep_drop {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool)))
    (l : List (Finset ι × (ι → Bool))) (p : ι → α) (m j : ℕ) (hj : j < l.length) :
    (schedStep next seg ⟨p, l.drop j, m⟩).2 = l[j] := by
  have h : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  unfold schedStep
  simp only [h]

/-- Starting a new segment is playing its first round. -/
theorem schedStep_refill {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (q : ι → α) (m : ℕ)
    (hne : seg q m ≠ []) :
    schedStep next seg ⟨q, [], m⟩ = schedStep next seg ⟨q, seg q m, m + 1⟩ := by
  unfold schedStep
  cases h : seg q m with
  | nil => exact absurd h hne
  | cons s l => simp

/-- The states during the segment started at `⟨q, [], m⟩`. -/
theorem schedIter_segment {ι α : Type*} (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool))) (q : ι → α) (m : ℕ)
    (hne : seg q m ≠ []) (j : ℕ) (hj : j ≤ (seg q m).length) :
    (schedIter next seg j ⟨q, [], m⟩).p = exec next q ((seg q m).take j) ∧
    (1 ≤ j → schedIter next seg j ⟨q, [], m⟩ =
      ⟨exec next q ((seg q m).take j), (seg q m).drop j, m + 1⟩) ∧
    (∀ hlt : j < (seg q m).length,
      (schedStep next seg (schedIter next seg j ⟨q, [], m⟩)).2 = (seg q m)[j]) := by
  cases j with
  | zero =>
    refine ⟨by simp [schedIter, exec], by simp, ?_⟩
    intro hlt
    show (schedStep next seg ⟨q, [], m⟩).2 = _
    rw [schedStep_refill next seg q m hne]
    simpa using schedStep_drop next seg (seg q m) q (m + 1) 0 hlt
  | succ j =>
    have hst : schedIter next seg (j + 1) ⟨q, [], m⟩ =
        ⟨exec next q ((seg q m).take (j + 1)), (seg q m).drop (j + 1), m + 1⟩ := by
      show schedIter next seg j (schedStep next seg ⟨q, [], m⟩).1 = _
      rw [schedStep_refill next seg q m hne]
      show schedIter next seg (j + 1) ⟨q, seg q m, m + 1⟩ = _
      exact schedIter_drain next seg (j + 1) (seg q m) q (m + 1) hj
    refine ⟨by rw [hst], fun _ => hst, ?_⟩
    intro hlt
    rw [hst]
    exact schedStep_drop next seg (seg q m) _ (m + 1) (j + 1) hlt

/-- **A recurrent class gives a fair run that never stops** ([Datta2013Local], Theorem 2.1,
repaired).  `C` is recurrent: from every `p` in `C` and for every robot `i` there is a finite
schedule `l₁ ++ s :: l₂` that ends in `C`, activates `i` in some round and changes the positions
in the round `s`.  Then from `p₀`, after the finite schedule `l₀` that reaches `C`, there is an
infinite schedule that activates every robot infinitely often and changes the positions
infinitely often. -/
theorem exists_fair_run {ι α : Type*} [Fintype ι] [Nonempty ι]
    (next : (ι → α) → Finset ι → (ι → Bool) → ι → α) (C : (ι → α) → Prop)
    (hC : ∀ p, C p → ∀ i : ι, ∃ (l₁ : List (Finset ι × (ι → Bool))) (s : Finset ι × (ι → Bool))
      (l₂ : List (Finset ι × (ι → Bool))),
      C (exec next p (l₁ ++ s :: l₂)) ∧ (∃ a ∈ l₁ ++ s :: l₂, i ∈ a.1) ∧
      next (exec next p l₁) s.1 s.2 ≠ exec next p l₁)
    (p₀ : ι → α) (l₀ : List (Finset ι × (ι → Bool))) (h₀ : C (exec next p₀ l₀)) :
    ∃ (pos : ℕ → ι → α) (act : ℕ → Finset ι) (orient : ℕ → ι → Bool),
      pos 0 = p₀ ∧ (∀ t, pos (t + 1) = next (pos t) (act t) (orient t)) ∧
      (∀ i t, ∃ t' ≥ t, i ∈ act t') ∧ ∀ T, ∃ t ≥ T, pos (t + 1) ≠ pos t := by
  classical
  -- the robot served by the `m`-th segment
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  let rob : ℕ → ι := fun m => (Fintype.equivFin ι).symm ⟨m % Fintype.card ι, Nat.mod_lt _ hcard⟩
  have hrob : ∀ i t, ∃ m ≥ t, rob m = i := by
    intro i t
    refine ⟨(Fintype.equivFin ι i).val + Fintype.card ι * t, ?_, ?_⟩
    · have : t ≤ Fintype.card ι * t := Nat.le_mul_of_pos_left t hcard
      omega
    · have hmod : ((Fintype.equivFin ι i).val + Fintype.card ι * t) % Fintype.card ι
          = (Fintype.equivFin ι i).val := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (Fintype.equivFin ι i).isLt
      show (Fintype.equivFin ι).symm ⟨_, _⟩ = i
      simp [hmod]
  -- the segment chosen at a position function of the class
  let seg : (ι → α) → ℕ → List (Finset ι × (ι → Bool)) := fun p m =>
    if h : C p then
      (hC p h (rob m)).choose ++
        (hC p h (rob m)).choose_spec.choose :: (hC p h (rob m)).choose_spec.choose_spec.choose
    else []
  have hseg : ∀ p m, C p → ∃ l₁ s l₂, seg p m = l₁ ++ s :: l₂ ∧
      C (exec next p (l₁ ++ s :: l₂)) ∧ (∃ a ∈ l₁ ++ s :: l₂, rob m ∈ a.1) ∧
      next (exec next p l₁) s.1 s.2 ≠ exec next p l₁ := by
    intro p m h
    refine ⟨(hC p h (rob m)).choose, (hC p h (rob m)).choose_spec.choose,
      (hC p h (rob m)).choose_spec.choose_spec.choose, ?_,
      (hC p h (rob m)).choose_spec.choose_spec.choose_spec⟩
    simp only [seg, dite_eq_left h]
  let st0 : SchedState ι α := ⟨p₀, l₀, 0⟩
  -- the boundaries of the segments
  have hbound : ∀ m, ∃ T ≥ m, ∃ q, schedIter next seg T st0 = ⟨q, [], m⟩ ∧ C q := by
    intro m
    induction m with
    | zero =>
      refine ⟨l₀.length, Nat.zero_le _, exec next p₀ l₀, ?_, h₀⟩
      have := schedIter_drain next seg l₀.length l₀ p₀ 0 (le_refl _)
      simpa [st0] using this
    | succ m ih =>
      obtain ⟨T, hT, q, hq, hCq⟩ := ih
      obtain ⟨l₁, s, l₂, hl, hCl, -, -⟩ := hseg q m hCq
      have hne : seg q m ≠ [] := by rw [hl]; simp
      have hlen : 1 ≤ (seg q m).length := by rw [hl]; simp; omega
      refine ⟨T + (seg q m).length, by omega, exec next q (seg q m), ?_, by rw [hl]; exact hCl⟩
      rw [schedIter_add, hq]
      have := (schedIter_segment next seg q m hne (seg q m).length (le_refl _)).2.1 hlen
      simpa using this
  refine ⟨fun t => (schedIter next seg t st0).p,
    fun t => (schedStep next seg (schedIter next seg t st0)).2.1,
    fun t => (schedStep next seg (schedIter next seg t st0)).2.2, rfl, ?_, ?_, ?_⟩
  · intro t
    show (schedIter next seg (t + 1) st0).p = _
    rw [schedIter_succ, schedStep_p]
  · intro i t
    obtain ⟨m, hm, hrm⟩ := hrob i t
    obtain ⟨T, hT, q, hq, hCq⟩ := hbound m
    obtain ⟨l₁, s, l₂, hl, -, ⟨a, ha, hia⟩, -⟩ := hseg q m hCq
    have hne : seg q m ≠ [] := by rw [hl]; simp
    rw [← hl] at ha
    obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
    refine ⟨T + j, by omega, ?_⟩
    show i ∈ (schedStep next seg (schedIter next seg (T + j) st0)).2.1
    rw [schedIter_add, hq, (schedIter_segment next seg q m hne j (le_of_lt hj)).2.2 hj, hja, ← hrm]
    exact hia
  · intro T₀
    obtain ⟨T, hT, q, hq, hCq⟩ := hbound T₀
    obtain ⟨l₁, s, l₂, hl, -, -, hmove⟩ := hseg q T₀ hCq
    have hne : seg q T₀ ≠ [] := by rw [hl]; simp
    have hlen : l₁.length + 1 ≤ (seg q T₀).length := by rw [hl]; simp
    refine ⟨T + l₁.length, by omega, ?_⟩
    show (schedIter next seg (T + l₁.length + 1) st0).p ≠ (schedIter next seg (T + l₁.length) st0).p
    have e1 : schedIter next seg (T + (l₁.length + 1)) st0 =
        schedIter next seg (l₁.length + 1) ⟨q, [], T₀⟩ := by rw [schedIter_add, hq]
    have e2 : schedIter next seg (T + l₁.length) st0 =
        schedIter next seg l₁.length ⟨q, [], T₀⟩ := by rw [schedIter_add, hq]
    rw [Nat.add_assoc, e1, e2,
      (schedIter_segment next seg q T₀ hne (l₁.length + 1) hlen).1,
      (schedIter_segment next seg q T₀ hne l₁.length (by omega)).1, hl]
    have h1 : (l₁ ++ s :: l₂).take l₁.length = l₁ := by simp
    have h2 : (l₁ ++ s :: l₂).take (l₁.length + 1) = l₁ ++ [s] := by
      have h3 : l₁ ++ s :: l₂ = (l₁ ++ [s]) ++ l₂ := by simp
      rw [h3, List.take_left' (by simp)]
    rw [h1, h2, exec_append]
    exact hmove

/-- **A finite schedule that ends where everybody can stay**: activating every robot for ever
with the orientations `o` is fair, and the positions are always those of a prefix of the finite
schedule. -/
theorem exists_frozen_run {ι α : Type*} [Fintype ι]
    (next : (ι → α) → Finset ι → (ι → Bool) → ι → α)
    (p₀ : ι → α) (l₀ : List (Finset ι × (ι → Bool))) (o : ι → Bool)
    (ho : next (exec next p₀ l₀) Finset.univ o = exec next p₀ l₀) :
    ∃ (pos : ℕ → ι → α) (act : ℕ → Finset ι) (orient : ℕ → ι → Bool),
      pos 0 = p₀ ∧ (∀ t, pos (t + 1) = next (pos t) (act t) (orient t)) ∧
      (∀ i t, ∃ t' ≥ t, i ∈ act t') ∧ ∀ t, ∃ m, pos t = exec next p₀ (l₀.take m) := by
  refine ⟨fun t => exec next p₀ (l₀.take t), fun t => (l₀.getD t (Finset.univ, o)).1,
    fun t => (l₀.getD t (Finset.univ, o)).2, by simp [exec], ?_, ?_, fun t => ⟨t, rfl⟩⟩
  · intro t
    show exec next p₀ (l₀.take (t + 1)) = next (exec next p₀ (l₀.take t))
      (l₀.getD t (Finset.univ, o)).1 (l₀.getD t (Finset.univ, o)).2
    by_cases ht : t < l₀.length
    · have h : l₀.take (t + 1) = l₀.take t ++ [l₀[t]] := by
        rw [List.take_add_one]
        simp [List.getElem?_eq_getElem ht]
      rw [h, exec_append]
      simp [exec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    · have ht' : l₀.length ≤ t := by omega
      rw [List.take_of_length_le ht', List.take_of_length_le (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht', ho]
  · intro i t
    refine ⟨max t l₀.length, le_max_left _ _, ?_⟩
    show i ∈ (l₀.getD (max t l₀.length) (Finset.univ, o)).1
    simp [List.getD_eq_getElem?_getD]

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
