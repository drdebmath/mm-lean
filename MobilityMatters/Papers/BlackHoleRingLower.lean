module

public import MobilityMatters.Papers.BlackHoleRingTwoAgents

@[expose] public section

/-!
# Black hole search on a ring: `Ω(n log n)` moves, whatever the number of agents

[Dobrev2007Ring], Theorem 1: "At least `(n − 1) log(n − 1) + O(n)` moves are needed to find a
black hole in a ring, regardless of the number of agents."  This file proves the
`Ω(n log n)` form of it in the papers' asynchronous model (`Papers/BlackHoleModel.lean`), on
the oriented ring `ringL n hn (fun _ => 0)` with the home base `0`: for every protocol and
every team that solve black hole search on that ring against every fair schedule, wherever
the black hole is, some position of the black hole and some fair schedule force at least
`⌊n/4⌋ · (⌊log₂ ⌊n/4⌋⌋ − 1)` moves before a solved configuration (`lower_bound`).

## The argument

The adversary keeps an **undecided** arc `U` of `u` nodes (`Good`): up to the current instant
no agent has been delivered to a node of `U`, so the execution is the same wherever in `U` the
black hole is.  The explored arc `E` (the rest, `e = n − u` nodes, with the home base) has a
left end and a right end.  A **stage** (`stage`) turns an undecided arc of `u ≥ 3` nodes into
one of at least `⌊(u+1)/2⌋` nodes, at the price of at least `⌊(e+1)/2⌋` moves:

* Put the black hole at the middle node `b` of `U` and run the protocol (a fair schedule).
  The nodes of `U` on the right of `b` are the **right seeds** `S_R`, those on the left the
  **left seeds** `S_L`.  An agent delivered to a seed is *tainted* (left or right); an agent
  acting at a tainted node is tainted, and a node where a tainted agent acts is tainted
  (`taint`).  Taint is information about the newly explored nodes.
* **Freezing the right taint** (`frz`, `rel_run`): delaying every event of an agent from the
  moment it is right-tainted (and every delivery into `b`) gives an execution in which every
  agent and node that is not right-tainted is exactly as before, and in which no agent is ever
  delivered to a right seed or to `b`.  Its black hole can be put on a right seed instead.
* **Some agent must be tainted from both sides** (`both_tainted`): at the solved instant some
  agent is alive and has reported `b`; if it were not right-tainted, the frozen execution with
  the black hole on a right seed, continued fairly, would contain the same agent with the same
  (now wrong) report, and would never be solved.
* **Taint spreads by moves only** (`pinv_run`): with the potential `φ_L` (`0` on the left
  seeds, `i + 1` on the `i`-th node of `E` from its left end), every left-tainted agent and
  node has potential at most the number of moves made by left-tainted agents since the start
  of the stage.  Hence an agent tainted from both sides costs `≥ a_L` left-tainted moves or
  `≥ a_R` right-tainted moves, with `a_L + a_R = e + 1` (`zone`).
* At the **first** instant `τ` at which one side, say the left, has crossed its threshold,
  the left-tainted moves made so far are moves of the execution with the right taint frozen
  (`moves_transfer`).  That execution, stopped at `τ`, is the next undecided state: the
  right seeds and `b` (`⌈(u+1)/2⌉` nodes) are still undecided, and `≥ a_L` moves were made.

Iterating the stages (`iterate`), and choosing a potential that is constant while `u > n/2`
(`Hf`, `Hf_step`), gives `⌊n/4⌋ · (⌊log₂ ⌊n/4⌋⌋ − 1)` moves before the undecided arc is down
to two nodes; with two undecided nodes no execution is solved (`final_bound`).

The paper's proof compares two "virtual executions", one per side, and combines them; the
combination needs the two sides to be independent, which they are not (an agent captured by
one side changes what the middle of `E` looks like to the other).  The proof here avoids the
combination: both one-sided executions are derived from the **same** two-sided execution, by
freezing the taint of one side.
-/

namespace MobilityMatters.Papers.BlackHoleRingLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleRingTwoAgents
open Classical

/-! ## Generic facts about executions -/

section Generic

variable {V S W : Type*} {D k : ℕ}

/-- A **move** of the agent `i` between two consecutive configurations: it was at a node and
is now in transit (a copy of `Assemble.BlackHole.IsMove`). -/
def IsMove (c c' : Config V S W D k) (i : Fin k) : Prop :=
  c.status i = .here ∧ ∃ p, c'.status i = .transit p

/-- The number of moves made before the instant `T`. -/
noncomputable def mv (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool) :
    ℕ → ℕ
  | 0 => 0
  | t + 1 => mv N b h P σ t +
      if IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1 then 1 else 0

lemma mv_mono (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    {t t' : ℕ} (htt : t ≤ t') : mv N b h P σ t ≤ mv N b h P σ t' := by
  induction htt with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (by simp only [mv]; omega)

/-- Two schedules that agree before `T` give the same execution up to `T`. -/
lemma run_sched_eq (N : Net V D) (b h : V) (P : Protocol S W D) (σ₁ σ₂ : ℕ → Fin k × Bool)
    (T : ℕ) (hσ : ∀ t < T, σ₁ t = σ₂ t) : ∀ t ≤ T, run N b h P σ₁ t = run N b h P σ₂ t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    show step N b P (run N b h P σ₁ t) (σ₁ t) = step N b P (run N b h P σ₂ t) (σ₂ t)
    rw [ih (by omega), hσ t (by omega)]

lemma mv_sched_eq (N : Net V D) (b h : V) (P : Protocol S W D) (σ₁ σ₂ : ℕ → Fin k × Bool)
    (T : ℕ) (hσ : ∀ t < T, σ₁ t = σ₂ t) : ∀ t ≤ T, mv N b h P σ₁ t = mv N b h P σ₂ t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mv]
    rw [ih (by omega), run_sched_eq N b h P σ₁ σ₂ T hσ t (by omega),
      run_sched_eq N b h P σ₁ σ₂ T hσ (t + 1) ht, hσ t (by omega)]

/-- Moving the black hole between two nodes that no agent is delivered to changes nothing. -/
lemma run_bh_eq (N : Net V D) (b₁ b₂ h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    (T : ℕ)
    (hno : ∀ t < T, ∀ p, (σ t).2 = true → (run N b₁ h P σ t).status (σ t).1 = .transit p →
      N.nbr ((run N b₁ h P σ t).pos (σ t).1) p ≠ b₁ ∧
        N.nbr ((run N b₁ h P σ t).pos (σ t).1) p ≠ b₂) :
    ∀ t ≤ T, run N b₁ h P σ t = run N b₂ h P σ t :=
  run_congr N N b₁ b₂ h P σ T fun t ht =>
    step_congr N N b₁ b₂ P _ _ (fun _ _ => rfl) fun p htrue hs =>
      ⟨rfl, rfl, by
        obtain ⟨h1, h2⟩ := hno t ht p htrue hs
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩

lemma mv_bh_eq (N : Net V D) (b₁ b₂ h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    (T : ℕ) (heq : ∀ t ≤ T, run N b₁ h P σ t = run N b₂ h P σ t) :
    ∀ t ≤ T, mv N b₁ h P σ t = mv N b₂ h P σ t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mv]
    rw [ih (by omega), heq t (by omega), heq (t + 1) ht]

/-- A schedule that follows `σ` before `T` and lets the agents act in turn from `T` on. -/
def thenRR (σ : ℕ → Fin k × Bool) (T : ℕ) (hk : 0 < k) : ℕ → Fin k × Bool :=
  fun t => if t < T then σ t else (⟨(t - T) % k, Nat.mod_lt _ hk⟩, true)

lemma thenRR_fair (σ : ℕ → Fin k × Bool) (T : ℕ) (hk : 0 < k) : Fair (thenRR σ T hk) := by
  intro i t
  refine ⟨T + k * t + i.val, by nlinarith [i.isLt], ?_⟩
  unfold thenRR
  rw [if_neg (by omega)]
  have : (T + k * t + i.val - T) % k = i.val := by
    rw [show T + k * t + i.val - T = i.val + k * t by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i.isLt]
  ext <;> simp [this]

lemma thenRR_lt (σ : ℕ → Fin k × Bool) (T : ℕ) (hk : 0 < k) (t : ℕ) (ht : t < T) :
    thenRR σ T hk t = σ t := by simp [thenRR, ht]

/-- An event that changes the status of its agent is an event `(i, true)`. -/
lemma step_true_of_status (N : Net V D) (b : V) (P : Protocol S W D) (c : Config V S W D k)
    (e : Fin k × Bool) (hne : (step N b P c e).status e.1 ≠ c.status e.1) : e.2 = true := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp at hne
  | true => rfl

/-! ## Taint -/

/-- One step of the **taint**: an agent acting at a tainted node, or a tainted agent acting,
taints the agent and the node; an agent delivered to a seed is tainted. -/
noncomputable def tStep (N : Net V D) (Sd : Set V) (c : Config V S W D k) (e : Fin k × Bool)
    (τ : Set (Fin k) × Set V) : Set (Fin k) × Set V :=
  if e.2 = true then
    match c.status e.1 with
    | .here => if e.1 ∈ τ.1 ∨ c.pos e.1 ∈ τ.2 then (insert e.1 τ.1, insert (c.pos e.1) τ.2)
        else τ
    | .transit p => if N.nbr (c.pos e.1) p ∈ Sd then (insert e.1 τ.1, τ.2) else τ
    | .dead => τ
    | .done _ => τ
  else τ

/-- The **taint** of an execution, from the instant `T₀` on. -/
noncomputable def taint (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ) : ℕ → Set (Fin k) × Set V
  | 0 => (∅, ∅)
  | t + 1 => if T₀ ≤ t then tStep N Sd (run N b h P σ t) (σ t) (taint N Sd b h P σ T₀ t)
      else (∅, ∅)

lemma tStep_mono (N : Net V D) (Sd : Set V) (c : Config V S W D k) (e : Fin k × Bool)
    (τ : Set (Fin k) × Set V) :
    τ.1 ⊆ (tStep N Sd c e τ).1 ∧ τ.2 ⊆ (tStep N Sd c e τ).2 := by
  unfold tStep
  by_cases he : e.2 = true
  · simp only [he, if_true]
    cases hs : c.status e.1 <;> simp only <;> (try split_ifs) <;>
      simp [Set.subset_insert]
  · simp [he]

lemma taint_le (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ t : ℕ) (ht : t ≤ T₀) :
    taint N Sd b h P σ T₀ t = (∅, ∅) := by
  cases t with
  | zero => rfl
  | succ t => simp [taint, show ¬ T₀ ≤ t by omega]

lemma taint_succ (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ t : ℕ) (ht : T₀ ≤ t) :
    taint N Sd b h P σ T₀ (t + 1) =
      tStep N Sd (run N b h P σ t) (σ t) (taint N Sd b h P σ T₀ t) := by
  simp [taint, ht]

lemma taint_mono_succ (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ t : ℕ) :
    (taint N Sd b h P σ T₀ t).1 ⊆ (taint N Sd b h P σ T₀ (t + 1)).1 ∧
      (taint N Sd b h P σ T₀ t).2 ⊆ (taint N Sd b h P σ T₀ (t + 1)).2 := by
  by_cases ht : T₀ ≤ t
  · rw [taint_succ N Sd b h P σ T₀ t ht]; exact tStep_mono _ _ _ _ _
  · rw [taint_le N Sd b h P σ T₀ t (by omega)]
    exact ⟨Set.empty_subset _, Set.empty_subset _⟩

/-! ## Freezing the taint -/

/-- The event of the frozen execution: a delay when the agent is tainted after the event, is
dead, or is being delivered to the black hole `b`. -/
noncomputable def frzE (N : Net V D) (Sd : Set V) (b : V) (c : Config V S W D k)
    (e : Fin k × Bool) (τ : Set (Fin k) × Set V) : Fin k × Bool :=
  if e.1 ∈ (tStep N Sd c e τ).1 ∨ c.status e.1 = .dead ∨
      (∃ p, c.status e.1 = .transit p ∧ N.nbr (c.pos e.1) p = b) then (e.1, false) else e

/-- **The frozen schedule**: `σ` before `T₀`; from `T₀` on, the events of the tainted agents,
of the dead agents and the deliveries into `b` are delays. -/
noncomputable def frz (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ) (t : ℕ) : Fin k × Bool :=
  if t < T₀ then σ t
  else frzE N Sd b (run N b h P σ t) (σ t) (taint N Sd b h P σ T₀ t)

lemma frzE_fst (N : Net V D) (Sd : Set V) (b : V) (c : Config V S W D k) (e : Fin k × Bool)
    (τ : Set (Fin k) × Set V) : (frzE N Sd b c e τ).1 = e.1 := by
  unfold frzE; split_ifs <;> rfl

lemma frz_fst (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ t : ℕ) : (frz N Sd b h P σ T₀ t).1 = (σ t).1 := by
  unfold frz; split_ifs
  · rfl
  · exact frzE_fst _ _ _ _ _ _

/-- The frozen execution agrees with the execution on every agent and node that is not
tainted; an agent destroyed at `b` is still travelling towards `b`. -/
def Rel (N : Net V D) (b : V) (τ : Set (Fin k) × Set V) (c c' : Config V S W D k) : Prop :=
  (∀ i, i ∉ τ.1 → c'.pos i = c.pos i ∧ c'.entry i = c.entry i ∧ c'.state i = c.state i ∧
    (c'.status i = c.status i ∨
      (c.status i = .dead ∧ ∃ p, c'.status i = .transit p ∧ N.nbr (c.pos i) p = b))) ∧
  (∀ v, v ∉ τ.2 → c'.board v = c.board v)

lemma rel_refl (N : Net V D) (b : V) (τ : Set (Fin k) × Set V) (c : Config V S W D k) :
    Rel N b τ c c :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, Or.inl rfl⟩, fun _ _ => rfl⟩

/-- **One step of the frozen execution.** -/
lemma rel_step (N : Net V D) (b b' : V) (P : Protocol S W D) (Sd : Set V) (hb' : b' ∈ Sd)
    (c c' : Config V S W D k) (τ : Set (Fin k) × Set V) (e : Fin k × Bool)
    (hR : Rel N b τ c c') :
    Rel N b (tStep N Sd c e τ) (step N b P c e) (step N b' P c' (frzE N Sd b c e τ)) := by
  obtain ⟨hA, hB⟩ := hR
  obtain ⟨i, x⟩ := e
  cases x with
  | false =>
    have h1 : frzE N Sd b c (i, false) τ = (i, false) := by unfold frzE; split_ifs <;> rfl
    have h2 : tStep N Sd c (i, false) τ = τ := by simp [tStep]
    rw [h1, h2, step_false, step_false]
    exact ⟨hA, hB⟩
  | true =>
    cases hs : c.status i with
    | here =>
      by_cases ht : i ∈ τ.1 ∨ c.pos i ∈ τ.2
      · have h2 : tStep N Sd c (i, true) τ = (insert i τ.1, insert (c.pos i) τ.2) := by
          simp [tStep, hs, ht]
        have h1 : frzE N Sd b c (i, true) τ = (i, false) := by
          unfold frzE; rw [if_pos]; left; rw [h2]; exact Set.mem_insert _ _
        rw [h1, h2, step_false, step_here _ _ _ c i hs]
        refine ⟨fun j hj => ?_, fun v hv => ?_⟩
        · have hji : j ≠ i := fun h => hj (h ▸ Set.mem_insert _ _)
          have hjt : j ∉ τ.1 := fun h => hj (Set.mem_insert_of_mem _ h)
          obtain ⟨a1, a2, a3, a4⟩ := hA j hjt
          simp only [actStep, Function.update_of_ne hji]
          exact ⟨a1, a2, a3, a4⟩
        · have hvi : v ≠ c.pos i := fun h => hv (h ▸ Set.mem_insert _ _)
          have hvt : v ∉ τ.2 := fun h => hv (Set.mem_insert_of_mem _ h)
          simp only [actStep, Function.update_of_ne hvi]
          exact hB v hvt
      · have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs, ht]
        push_neg at ht
        have h1 : frzE N Sd b c (i, true) τ = (i, true) := by
          unfold frzE; rw [if_neg]; simp [h2, ht.1, hs]
        obtain ⟨a1, a2, a3, a4⟩ := hA i ht.1
        have hs' : c'.status i = .here := by
          rcases a4 with h | ⟨h, -⟩
          · rw [h, hs]
          · rw [hs] at h; cases h
        rw [h1, h2, step_here _ _ _ c i hs, step_here _ _ _ c' i hs']
        have hview : viewOf N c' i = viewOf N c i := by
          simp only [viewOf, a1, a2, hB _ ht.2]
        refine ⟨fun j hj => ?_, fun v hv => ?_⟩
        · by_cases hji : j = i
          · subst hji
            simp [actStep, hview, a1, a2, a3]
          · obtain ⟨b1, b2, b3, b4⟩ := hA j hj
            simp only [actStep, Function.update_of_ne hji]
            exact ⟨b1, b2, b3, b4⟩
        · by_cases hvi : v = c.pos i
          · subst hvi
            simp only [actStep, a1, Function.update_self, hview, a3]
          · have hvi' : v ≠ c'.pos i := by rwa [a1]
            simp only [actStep, Function.update_of_ne hvi, Function.update_of_ne hvi']
            exact hB v hv
    | transit p =>
      by_cases hk : N.nbr (c.pos i) p = b
      · -- destroyed at `b`; frozen in the other execution
        have h1 : frzE N Sd b c (i, true) τ = (i, false) := by
          unfold frzE; rw [if_pos]; right; right; exact ⟨p, hs, hk⟩
        have h2 : (tStep N Sd c (i, true) τ).2 = τ.2 := by
          simp only [tStep, hs, if_true]; split_ifs <;> rfl
        have h3 : (tStep N Sd c (i, true) τ).1 ⊆ insert i τ.1 := by
          simp only [tStep, hs, if_true]; split_ifs
          · exact le_rfl
          · exact Set.subset_insert _ _
        rw [h1, step_false, step_transit _ _ _ c i p hs]
        unfold arriveStep
        rw [if_pos hk]
        refine ⟨fun j hj => ?_, fun v hv => ?_⟩
        · by_cases hji : j = i
          · subst hji
            have hjt : j ∉ τ.1 := fun h => hj (by
              simp only [tStep, hs, if_true]; split_ifs
              · exact Set.mem_insert_of_mem _ h
              · exact h)
            obtain ⟨a1, a2, a3, a4⟩ := hA j hjt
            have hs' : c'.status j = .transit p := by
              rcases a4 with h | ⟨h, -⟩
              · rw [h, hs]
              · rw [hs] at h; cases h
            refine ⟨a1, a2, a3, Or.inr ⟨by simp, p, hs', hk⟩⟩
          · have hjt : j ∉ τ.1 := fun h => hj ((tStep_mono N Sd c (i, true) τ).1 h)
            obtain ⟨a1, a2, a3, a4⟩ := hA j hjt
            simp only [Function.update_of_ne hji]
            exact ⟨a1, a2, a3, a4⟩
        · rw [h2] at hv; exact hB v hv
      · by_cases hsd : N.nbr (c.pos i) p ∈ Sd
        · have h2 : tStep N Sd c (i, true) τ = (insert i τ.1, τ.2) := by
            simp [tStep, hs, hsd]
          have h1 : frzE N Sd b c (i, true) τ = (i, false) := by
            unfold frzE; rw [if_pos]; left; rw [h2]; exact Set.mem_insert _ _
          rw [h1, h2, step_false, step_transit _ _ _ c i p hs]
          unfold arriveStep
          rw [if_neg hk]
          refine ⟨fun j hj => ?_, fun v hv => hB v hv⟩
          have hji : j ≠ i := fun h => hj (h ▸ Set.mem_insert _ _)
          have hjt : j ∉ τ.1 := fun h => hj (Set.mem_insert_of_mem _ h)
          obtain ⟨a1, a2, a3, a4⟩ := hA j hjt
          simp only [Function.update_of_ne hji]
          exact ⟨a1, a2, a3, a4⟩
        · have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs, hsd]
          by_cases hi : i ∈ τ.1
          · have h1 : frzE N Sd b c (i, true) τ = (i, false) := by
              unfold frzE; rw [if_pos]; left; rw [h2]; exact hi
            rw [h1, h2, step_false, step_transit _ _ _ c i p hs]
            unfold arriveStep
            rw [if_neg hk]
            refine ⟨fun j hj => ?_, fun v hv => hB v hv⟩
            have hji : j ≠ i := fun h => hj (h ▸ hi)
            obtain ⟨a1, a2, a3, a4⟩ := hA j hj
            simp only [Function.update_of_ne hji]
            exact ⟨a1, a2, a3, a4⟩
          · have h1 : frzE N Sd b c (i, true) τ = (i, true) := by
              unfold frzE; rw [if_neg]
              push_neg
              refine ⟨by rw [h2]; exact hi, by rw [hs]; simp, fun q hq => ?_⟩
              rw [hs] at hq; cases hq; exact hk
            obtain ⟨a1, a2, a3, a4⟩ := hA i hi
            have hs' : c'.status i = .transit p := by
              rcases a4 with h | ⟨h, -⟩
              · rw [h, hs]
              · rw [hs] at h; cases h
            have hk' : N.nbr (c'.pos i) p ≠ b' := by
              rw [a1]; intro h; exact hsd (h ▸ hb')
            rw [h1, h2, step_transit _ _ _ c i p hs, step_transit _ _ _ c' i p hs']
            unfold arriveStep
            rw [if_neg hk, if_neg hk']
            refine ⟨fun j hj => ?_, fun v hv => hB v hv⟩
            by_cases hji : j = i
            · subst hji
              simp [a1, a3]
            · obtain ⟨b1, b2, b3, b4⟩ := hA j hj
              simp only [Function.update_of_ne hji]
              exact ⟨b1, b2, b3, b4⟩
    | dead =>
      have h1 : frzE N Sd b c (i, true) τ = (i, false) := by
        unfold frzE; rw [if_pos]; right; left; exact hs
      have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs]
      rw [h1, h2, step_false, step_dead _ _ _ c i hs]
      exact ⟨hA, hB⟩
    | done o =>
      have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs]
      have hc : step N b' P c' (frzE N Sd b c (i, true) τ) = c' := by
        unfold frzE
        split_ifs
        · exact step_false _ _ _ _ _
        · rename_i hcond
          have hi : i ∉ τ.1 := fun h => hcond (Or.inl (by rw [h2]; exact h))
          obtain ⟨-, -, -, a4⟩ := hA i hi
          have hs' : c'.status i = .done o := by
            rcases a4 with h | ⟨h, -⟩
            · rw [h, hs]
            · rw [hs] at h; cases h
          exact step_done _ _ _ c' i o hs'
      rw [hc, h2, step_done _ _ _ c i o hs]
      exact ⟨hA, hB⟩

/-- **The frozen execution** (black hole `b'`, a seed) agrees with the execution (black hole
`b`) on everything that is not tainted, at every instant. -/
theorem rel_run (N : Net V D) (b b' h : V) (P : Protocol S W D) (Sd : Set V) (hb' : b' ∈ Sd)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ)
    (hpre : ∀ t ≤ T₀, run N b h P σ t = run N b' h P σ t) (t : ℕ) :
    Rel N b (taint N Sd b h P σ T₀ t) (run N b h P σ t)
      (run N b' h P (frz N Sd b h P σ T₀) t) := by
  have hsch : ∀ t < T₀, frz N Sd b h P σ T₀ t = σ t := fun t ht => by simp [frz, ht]
  induction t with
  | zero => exact rel_refl _ _ _ _
  | succ t ih =>
    by_cases ht : T₀ ≤ t
    · rw [taint_succ N Sd b h P σ T₀ t ht]
      show Rel N b _ (step N b P (run N b h P σ t) (σ t))
        (step N b' P (run N b' h P (frz N Sd b h P σ T₀) t) (frz N Sd b h P σ T₀ t))
      have hf : frz N Sd b h P σ T₀ t =
          frzE N Sd b (run N b h P σ t) (σ t) (taint N Sd b h P σ T₀ t) := by
        simp [frz, show ¬ t < T₀ by omega]
      rw [hf]
      exact rel_step N b b' P Sd hb' _ _ _ _ ih
    · have h1 : run N b' h P (frz N Sd b h P σ T₀) (t + 1) = run N b' h P σ (t + 1) :=
        run_sched_eq N b' h P _ _ T₀ hsch (t + 1) (by omega)
      have h2 : run N b h P σ (t + 1) = run N b' h P σ (t + 1) := hpre _ (by omega)
      rw [h1, ← h2]
      exact rel_refl _ _ _ _

/-! ## Taint spreads by moves only -/

/-- The number of moves made since `T₀` by agents tainted after the move. -/
noncomputable def tmv (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => tmv N Sd b h P σ T₀ t +
      if T₀ ≤ t ∧ IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1 ∧
        (σ t).1 ∈ (taint N Sd b h P σ T₀ (t + 1)).1 then 1 else 0

/-- **The potential invariant**: every tainted agent that is alive, and every tainted node,
has potential at most `M`; so has the node a tainted agent in transit is heading to. -/
def PInv (N : Net V D) (φ : V → ℕ) (τ : Set (Fin k) × Set V) (c : Config V S W D k) (M : ℕ) :
    Prop :=
  (∀ i ∈ τ.1, c.status i ≠ .dead → φ (c.pos i) ≤ M ∧
    ∀ p, c.status i = .transit p → φ (N.nbr (c.pos i) p) ≤ M) ∧ (∀ v ∈ τ.2, φ v ≤ M)

lemma pinv_mono (N : Net V D) (φ : V → ℕ) (τ : Set (Fin k) × Set V) (c : Config V S W D k)
    {M M' : ℕ} (hM : M ≤ M') (h : PInv N φ τ c M) : PInv N φ τ c M' :=
  ⟨fun i hi hd => ⟨le_trans (h.1 i hi hd).1 hM, fun p hp => le_trans ((h.1 i hi hd).2 p hp) hM⟩,
    fun v hv => le_trans (h.2 v hv) hM⟩

lemma pinv_step (N : Net V D) (b : V) (P : Protocol S W D) (Sd : Set V) (φ : V → ℕ)
    (hadj : ∀ v, v ≠ b → ∀ p : Fin D, p.val < N.degree v → φ (N.nbr v p) ≤ φ v + 1)
    (hseed : ∀ v ∈ Sd, φ v = 0)
    (c : Config V S W D k) (hpos : ∀ i, c.pos i ≠ b) (τ : Set (Fin k) × Set V)
    (e : Fin k × Bool) (M : ℕ) (hI : PInv N φ τ c M) :
    PInv N φ (tStep N Sd c e τ) (step N b P c e)
      (M + if IsMove c (step N b P c e) e.1 ∧ e.1 ∈ (tStep N Sd c e τ).1 then 1 else 0) := by
  obtain ⟨hA, hB⟩ := hI
  obtain ⟨i, x⟩ := e
  cases x with
  | false =>
    have h2 : tStep N Sd c (i, false) τ = τ := by simp [tStep]
    rw [h2, step_false]
    exact pinv_mono N φ τ c (Nat.le_add_right _ _) ⟨hA, hB⟩
  | true =>
    cases hs : c.status i with
    | here =>
      by_cases ht : i ∈ τ.1 ∨ c.pos i ∈ τ.2
      · have h2 : tStep N Sd c (i, true) τ = (insert i τ.1, insert (c.pos i) τ.2) := by
          simp [tStep, hs, ht]
        have hv : φ (c.pos i) ≤ M := by
          rcases ht with h | h
          · exact (hA i h (by rw [hs]; simp)).1
          · exact hB _ h
        rw [h2, step_here _ _ _ c i hs]
        set r := P.act (c.state i) (viewOf N c i)
        by_cases hmove : ∃ p, afterAct N (c.pos i) r.2.2 = .transit p
        · obtain ⟨p, hp⟩ := hmove
          have hmv : IsMove c (actStep N P c i) i ∧ i ∈ insert i τ.1 :=
            ⟨⟨hs, p, by simp [actStep, r, hp]⟩, Set.mem_insert _ _⟩
          rw [if_pos hmv]
          have hpd : p.val < N.degree (c.pos i) := by
            unfold afterAct at hp
            split at hp
            · cases hp
            · split_ifs at hp with hq
              · cases hp; exact hq
            · cases hp
          refine ⟨fun j hj hd => ?_, fun v hv' => ?_⟩
          · by_cases hji : j = i
            · subst hji
              have hst : (actStep N P c j).status j = .transit p := by
                simp only [actStep, Function.update_self]; exact hp
              have hps : (actStep N P c j).pos j = c.pos j := rfl
              rw [hst, hps]
              refine ⟨by omega, fun q hq => ?_⟩
              cases hq
              have := hadj _ (hpos j) p hpd
              omega
            · have hjt : j ∈ τ.1 := by
                rcases hj with h | h
                · exact absurd h hji
                · exact h
              simp only [actStep, Function.update_of_ne hji] at hd ⊢
              obtain ⟨h1, h2⟩ := hA j hjt hd
              exact ⟨by omega, fun q hq => by have := h2 q hq; omega⟩
          · rcases hv' with h | h
            · rw [h]; omega
            · have := hB v h; omega
        · refine pinv_mono N φ _ _ (Nat.le_add_right _ _) ⟨fun j hj hd => ?_, fun v hv' => ?_⟩
          · by_cases hji : j = i
            · subst hji
              simp only [actStep, Function.update_self]
              refine ⟨hv, fun q hq => absurd ⟨q, hq⟩ hmove⟩
            · have hjt : j ∈ τ.1 := by
                rcases hj with h | h
                · exact absurd h hji
                · exact h
              simp only [actStep, Function.update_of_ne hji] at hd ⊢
              exact hA j hjt hd
          · rcases hv' with h | h
            · rw [h]; exact hv
            · exact hB v h
      · have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs, ht]
        push_neg at ht
        rw [h2]
        refine pinv_mono N φ _ _ (Nat.le_add_right _ _) ⟨fun j hj hd => ?_, hB⟩
        have hji : j ≠ i := fun h => ht.1 (h ▸ hj)
        rw [step_here _ _ _ c i hs] at hd ⊢
        simp only [actStep, Function.update_of_ne hji] at hd ⊢
        exact hA j hj hd
    | transit p =>
      have hnm : ¬ IsMove c (step N b P c (i, true)) i := fun h => by rw [h.1] at hs; cases hs
      rw [if_neg (fun h => hnm h.1), Nat.add_zero, step_transit _ _ _ c i p hs]
      unfold arriveStep
      by_cases hk : N.nbr (c.pos i) p = b
      · rw [if_pos hk]
        have h2 : (tStep N Sd c (i, true) τ).2 = τ.2 := by
          simp only [tStep, hs, if_true]; split_ifs <;> rfl
        refine ⟨fun j hj hd => ?_, fun v hv => hB v (h2 ▸ hv)⟩
        by_cases hji : j = i
        · subst hji; simp at hd
        · have hjt : j ∈ τ.1 := by
            simp only [tStep, hs, if_true] at hj; split_ifs at hj
            · rcases hj with h | h
              · exact absurd h hji
              · exact h
            · exact hj
          simp only [Function.update_of_ne hji] at hd ⊢
          exact hA j hjt hd
      · rw [if_neg hk]
        by_cases hsd : N.nbr (c.pos i) p ∈ Sd
        · have h2 : tStep N Sd c (i, true) τ = (insert i τ.1, τ.2) := by
            simp [tStep, hs, hsd]
          rw [h2]
          refine ⟨fun j hj hd => ?_, hB⟩
          by_cases hji : j = i
          · subst hji
            simp [hseed _ hsd]
          · have hjt : j ∈ τ.1 := by
              rcases hj with h | h
              · exact absurd h hji
              · exact h
            simp only [Function.update_of_ne hji] at hd ⊢
            exact hA j hjt hd
        · have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs, hsd]
          rw [h2]
          refine ⟨fun j hj hd => ?_, hB⟩
          by_cases hji : j = i
          · subst hji
            have := (hA j hj (by rw [hs]; simp)).2 p hs
            simp [this]
          · simp only [Function.update_of_ne hji] at hd ⊢
            exact hA j hj hd
    | dead =>
      have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs]
      rw [h2, step_dead _ _ _ c i hs]
      exact pinv_mono N φ τ c (Nat.le_add_right _ _) ⟨hA, hB⟩
    | done o =>
      have h2 : tStep N Sd c (i, true) τ = τ := by simp [tStep, hs]
      rw [h2, step_done _ _ _ c i o hs]
      exact pinv_mono N φ τ c (Nat.le_add_right _ _) ⟨hA, hB⟩

/-- **Taint spreads by moves only**: along the execution, the potential of every tainted agent
and node is at most the number of tainted moves since `T₀`. -/
theorem pinv_run (N : Net V D) (b h : V) (P : Protocol S W D) (Sd : Set V) (φ : V → ℕ)
    (hadj : ∀ v, v ≠ b → ∀ p : Fin D, p.val < N.degree v → φ (N.nbr v p) ≤ φ v + 1)
    (hseed : ∀ v ∈ Sd, φ v = 0) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool) (T₀ t : ℕ) :
    PInv N φ (taint N Sd b h P σ T₀ t) (run N b h P σ t) (tmv N Sd b h P σ T₀ t) := by
  induction t with
  | zero => exact ⟨fun i hi => absurd hi (by simp [taint]), fun v hv => absurd hv (by simp [taint])⟩
  | succ t ih =>
    by_cases ht : T₀ ≤ t
    · have hst := pinv_step N b P Sd φ hadj hseed (run N b h P σ t)
        (pos_ne_black N b h P σ hhb t) _ (σ t) _ ih
      rw [← taint_succ N Sd b h P σ T₀ t ht] at hst
      have heq : tmv N Sd b h P σ T₀ (t + 1) = tmv N Sd b h P σ T₀ t +
          if IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1 ∧
            (σ t).1 ∈ (taint N Sd b h P σ T₀ (t + 1)).1 then 1 else 0 := by
        simp only [tmv, ht, true_and]
      rw [heq]
      exact hst
    · rw [taint_le N Sd b h P σ T₀ (t + 1) (by omega)]
      exact ⟨fun i hi => absurd hi (by simp), fun v hv => absurd hv (by simp)⟩

/-! ## The frozen execution -/

/-- **The frozen execution delivers no agent to a seed nor to `b`** after `T₀`. -/
lemma frz_delivery (N : Net V D) (b b' h : V) (P : Protocol S W D) (Sd : Set V) (hb' : b' ∈ Sd)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ)
    (hpre : ∀ t ≤ T₀, run N b h P σ t = run N b' h P σ t) (t : ℕ) (ht : T₀ ≤ t) (p : Fin D)
    (htrue : (frz N Sd b h P σ T₀ t).2 = true)
    (hs : (run N b' h P (frz N Sd b h P σ T₀) t).status (frz N Sd b h P σ T₀ t).1 =
      .transit p) :
    N.nbr ((run N b' h P (frz N Sd b h P σ T₀) t).pos (frz N Sd b h P σ T₀ t).1) p ∉ Sd ∧
      N.nbr ((run N b' h P (frz N Sd b h P σ T₀) t).pos (frz N Sd b h P σ T₀ t).1) p ≠ b := by
  set c := run N b h P σ t
  have hf : frz N Sd b h P σ T₀ t = frzE N Sd b c (σ t) (taint N Sd b h P σ T₀ t) := by
    simp [frz, show ¬ t < T₀ by omega, c]
  rw [hf] at htrue hs ⊢
  rw [frzE_fst] at hs ⊢
  unfold frzE at htrue
  split_ifs at htrue with hcond
  push_neg at hcond
  obtain ⟨hi, hnd, hnk⟩ := hcond
  have hi0 : (σ t).1 ∉ (taint N Sd b h P σ T₀ t).1 :=
    fun h => hi ((tStep_mono N Sd c (σ t) _).1 h)
  obtain ⟨a1, -, -, a4⟩ := (rel_run N b b' h P Sd hb' σ T₀ hpre t).1 _ hi0
  have hcs : c.status (σ t).1 = .transit p := by
    rcases a4 with h | ⟨h, -⟩
    · rw [← h]; exact hs
    · exact absurd h hnd
  rw [a1]
  refine ⟨fun hsd => hi ?_, hnk p hcs⟩
  have hsd' : N.nbr (c.pos (σ t).1) p ∈ Sd := hsd
  simp [tStep, htrue, hcs, hsd']

/-- **The frozen execution, continued fairly, is never solved when an agent that is not
tainted reports `b`**, with the black hole moved to the seed `b'`. -/
theorem frz_contra (G : PortGraph V D) [DecidableEq V] (b b' h : V) (P : Protocol S W D)
    (Sd : Set V) (hb' : b' ∈ Sd) (hbb' : b ≠ b') (hk : 0 < k)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ)
    (hpre : ∀ t ≤ T₀, run (net G) b h P σ t = run (net G) b' h P σ t) (T : ℕ)
    (hsol : Solved (net G) b (run (net G) b h P σ T)) (i : Fin k)
    (halive : Alive (run (net G) b h P σ T) i)
    (hnt : i ∉ (taint (net G) Sd b h P σ T₀ T).1) :
    ∃ σ' : ℕ → Fin k × Bool, Fair σ' ∧ ∀ t, ¬ Solved (net G) b' (run (net G) b' h P σ' t) := by
  set σf := frz (net G) Sd b h P σ T₀
  refine ⟨thenRR σf T hk, thenRR_fair σf T hk, ?_⟩
  obtain ⟨a1, -, -, a4⟩ := (rel_run (net G) b b' h P Sd hb' σ T₀ hpre T).1 i hnt
  obtain ⟨out, hd, hf⟩ := hsol.2 i halive
  have heq := run_sched_eq (net G) b' h P (thenRR σf T hk) σf T
    (fun t ht => thenRR_lt σf T hk t ht) T le_rfl
  have hd' : (run (net G) b' h P (thenRR σf T hk) T).status i = .done out := by
    rw [heq]
    rcases a4 with h | ⟨h, -⟩
    · rw [h, hd]
    · exact absurd h halive
  apply not_solved_of_wrong_done (net G) b' P h _ T i out hd'
  rw [heq, a1, hf]
  simpa using hbb'

/-! ## Crossing -/

/-- Some tainted alive agent, or some tainted node, has potential at least `a`. -/
def Cross (φ : V → ℕ) (a : ℕ) (τ : Set (Fin k) × Set V) (c : Config V S W D k) : Prop :=
  (∃ i ∈ τ.1, c.status i ≠ .dead ∧ a ≤ φ (c.pos i)) ∨ (∃ v ∈ τ.2, a ≤ φ v)

lemma cross_le (N : Net V D) (φ : V → ℕ) (a : ℕ) (τ : Set (Fin k) × Set V)
    (c : Config V S W D k) (M : ℕ) (hI : PInv N φ τ c M) (hc : Cross φ a τ c) : a ≤ M := by
  rcases hc with ⟨i, hi, hd, ha⟩ | ⟨v, hv, ha⟩
  · exact le_trans ha (hI.1 i hi hd).1
  · exact le_trans ha (hI.2 v hv)

lemma tmv_le (N : Net V D) (Sd : Set V) (b h : V) (P : Protocol S W D)
    (σ : ℕ → Fin k × Bool) (T₀ t : ℕ) (ht : t ≤ T₀) : tmv N Sd b h P σ T₀ t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [tmv, ih (by omega)]
    rw [if_neg (by omega)]

/-- In a step `(i, true)` of an agent at a node, the agent is tainted after the step only if
it or its node was tainted before. -/
lemma tStep_here_mem (N : Net V D) (Sd : Set V) (c : Config V S W D k) (e : Fin k × Bool)
    (τ : Set (Fin k) × Set V) (hs : c.status e.1 = .here) (hi : e.1 ∈ (tStep N Sd c e τ).1) :
    e.1 ∈ τ.1 ∨ c.pos e.1 ∈ τ.2 := by
  by_contra hc
  have h : tStep N Sd c e τ = τ := by
    unfold tStep
    split_ifs with h1
    all_goals simp [hs, hc]
  rw [h] at hi
  exact hc (Or.inl hi)

/-- **The moves of one side are moves of the execution with the other side frozen**, up to
the first instant at which a side crosses its threshold. -/
theorem moves_transfer (N : Net V D) (b b' h : V) (P : Protocol S W D) (SdX SdZ : Set V)
    (hb' : b' ∈ SdZ) (φX φZ : V → ℕ) (aX aZ : ℕ)
    (hz : ∀ v, v ≠ b → aX ≤ φX v ∨ aZ ≤ φZ v) (hhb : h ≠ b)
    (σ : ℕ → Fin k × Bool) (T₀ : ℕ)
    (hpre : ∀ t ≤ T₀, run N b h P σ t = run N b' h P σ t) (τ : ℕ)
    (hno : ∀ t < τ, ¬ Cross φX aX (taint N SdX b h P σ T₀ t) (run N b h P σ t) ∧
      ¬ Cross φZ aZ (taint N SdZ b h P σ T₀ t) (run N b h P σ t)) :
    ∀ t, T₀ ≤ t → t ≤ τ →
      mv N b' h P (frz N SdZ b h P σ T₀) T₀ + tmv N SdX b h P σ T₀ t ≤
        mv N b' h P (frz N SdZ b h P σ T₀) t := by
  intro t ht0 htτ
  induction t, ht0 using Nat.le_induction with
  | base => rw [tmv_le N SdX b h P σ T₀ T₀ le_rfl]; simp
  | succ t ht0 ih =>
    have ih := ih (by omega)
    set Y := run N b' h P (frz N SdZ b h P σ T₀)
    set C := run N b h P σ
    have hgoal : (if T₀ ≤ t ∧ IsMove (C t) (C (t + 1)) (σ t).1 ∧
          (σ t).1 ∈ (taint N SdX b h P σ T₀ (t + 1)).1 then 1 else 0) ≤
        (if IsMove (Y t) (Y (t + 1)) (frz N SdZ b h P σ T₀ t).1 then 1 else 0) := by
      split_ifs with hc hY
      · exact le_rfl
      · exfalso
        apply hY
        obtain ⟨-, ⟨hh, q, hq⟩, hiX⟩ := hc
        set i := (σ t).1
        have htrue : (σ t).2 = true := by
          apply step_true_of_status N b P (C t)
          show (C (t + 1)).status i ≠ (C t).status i
          rw [hq, hh]; simp
        have hpos : (C t).pos i ≠ b := pos_ne_black N b h P σ hhb t i
        obtain ⟨hnX, hnZ⟩ := hno t (by omega)
        rw [taint_succ N SdX b h P σ T₀ t ht0] at hiX
        have hX : φX ((C t).pos i) < aX := by
          rcases tStep_here_mem N SdX (C t) (σ t) _ hh hiX with h1 | h1
          · by_contra h2; push_neg at h2
            exact hnX (Or.inl ⟨i, h1, by rw [hh]; simp, h2⟩)
          · by_contra h2; push_neg at h2
            exact hnX (Or.inr ⟨_, h1, h2⟩)
        have hiZ : i ∉ (taint N SdZ b h P σ T₀ (t + 1)).1 := by
          intro hiZ
          rw [taint_succ N SdZ b h P σ T₀ t ht0] at hiZ
          have hZ : φZ ((C t).pos i) < aZ := by
            rcases tStep_here_mem N SdZ (C t) (σ t) _ hh hiZ with h1 | h1
            · by_contra h2; push_neg at h2
              exact hnZ (Or.inl ⟨i, h1, by rw [hh]; simp, h2⟩)
            · by_contra h2; push_neg at h2
              exact hnZ (Or.inr ⟨_, h1, h2⟩)
          rcases hz _ hpos with h | h <;> omega
        have hf : (frz N SdZ b h P σ T₀ t).1 = i := frz_fst _ _ _ _ _ _ _ _
        rw [hf]
        have hiZ0 : i ∉ (taint N SdZ b h P σ T₀ t).1 :=
          fun hh => hiZ ((taint_mono_succ N SdZ b h P σ T₀ t).1 hh)
        obtain ⟨-, -, -, a4⟩ := (rel_run N b b' h P SdZ hb' σ T₀ hpre t).1 i hiZ0
        obtain ⟨-, -, -, b4⟩ := (rel_run N b b' h P SdZ hb' σ T₀ hpre (t + 1)).1 i hiZ
        refine ⟨?_, q, ?_⟩
        · rcases a4 with h | ⟨h, -⟩
          · exact h.trans hh
          · rw [hh] at h; cases h
        · rcases b4 with h | ⟨h, -⟩
          · exact h.trans hq
          · rw [hq] at h; cases h
      · exact Nat.zero_le _
      · exact le_rfl
    have e1 : tmv N SdX b h P σ T₀ (t + 1) = tmv N SdX b h P σ T₀ t +
        (if T₀ ≤ t ∧ IsMove (C t) (C (t + 1)) (σ t).1 ∧
          (σ t).1 ∈ (taint N SdX b h P σ T₀ (t + 1)).1 then 1 else 0) := rfl
    have e2 : mv N b' h P (frz N SdZ b h P σ T₀) (t + 1) = mv N b' h P (frz N SdZ b h P σ T₀) t +
        (if IsMove (Y t) (Y (t + 1)) (frz N SdZ b h P σ T₀ t).1 then 1 else 0) := rfl
    rw [e1, e2]
    omega

/-- **At the solved instant some alive agent is tainted from both sides**, so some side has
crossed its threshold. -/
theorem cross_of_solved (G : PortGraph V D) [DecidableEq V] (b bL bR h : V)
    (P : Protocol S W D) (SdL SdR : Set V) (hbL : bL ∈ SdL) (hbR : bR ∈ SdR)
    (hbbL : b ≠ bL) (hbbR : b ≠ bR) (hk : 0 < k) (σ : ℕ → Fin k × Bool) (T₀ : ℕ)
    (hpreL : ∀ t ≤ T₀, run (net G) b h P σ t = run (net G) bL h P σ t)
    (hpreR : ∀ t ≤ T₀, run (net G) b h P σ t = run (net G) bR h P σ t)
    (hsolveL : ∀ σ' : ℕ → Fin k × Bool, Fair σ' →
      ∃ t, Solved (net G) bL (run (net G) bL h P σ' t))
    (hsolveR : ∀ σ' : ℕ → Fin k × Bool, Fair σ' →
      ∃ t, Solved (net G) bR (run (net G) bR h P σ' t))
    (φL φR : V → ℕ) (aL aR : ℕ) (hz : ∀ v, v ≠ b → aL ≤ φL v ∨ aR ≤ φR v) (hhb : h ≠ b)
    (T : ℕ) (hsol : Solved (net G) b (run (net G) b h P σ T)) :
    Cross φL aL (taint (net G) SdL b h P σ T₀ T) (run (net G) b h P σ T) ∨
      Cross φR aR (taint (net G) SdR b h P σ T₀ T) (run (net G) b h P σ T) := by
  obtain ⟨i, hi⟩ := hsol.1
  have hR : i ∈ (taint (net G) SdR b h P σ T₀ T).1 := by
    by_contra hn
    obtain ⟨σ', hf, hns⟩ := frz_contra G b bR h P SdR hbR hbbR hk σ T₀ hpreR T hsol i hi hn
    obtain ⟨t, ht⟩ := hsolveR σ' hf
    exact hns t ht
  have hL : i ∈ (taint (net G) SdL b h P σ T₀ T).1 := by
    by_contra hn
    obtain ⟨σ', hf, hns⟩ := frz_contra G b bL h P SdL hbL hbbL hk σ T₀ hpreL T hsol i hi hn
    obtain ⟨t, ht⟩ := hsolveL σ' hf
    exact hns t ht
  rcases hz _ (pos_ne_black (net G) b h P σ hhb T i) with h | h
  · exact Or.inl (Or.inl ⟨i, hL, hi, h⟩)
  · exact Or.inr (Or.inl ⟨i, hR, hi, h⟩)

end Generic


/-! ## The oriented ring -/

section Ring

variable {n : ℕ} [NeZero n]

/-- The **offset** of `v` from `c`, going in the direction of port `0` (`x ↦ x + 1`). -/
def off (c v : ZMod n) : ℕ := (v - c).val

lemma off_lt (c v : ZMod n) : off c v < n := ZMod.val_lt _

lemma off_self (c : ZMod n) : off c c = 0 := by simp [off]

lemma off_inj {c v w : ZMod n} (h : off c v = off c w) : v = w := by
  have := ZMod.val_injective n h
  linear_combination this

lemma off_add_nat (c : ZMod n) (d : ℕ) : off c (c + (d : ZMod n)) = d % n := by
  simp [off, ZMod.val_natCast]

lemma eq_add_off (c v : ZMod n) : v = c + ((off c v : ℕ) : ZMod n) := by
  simp [off, ZMod.natCast_zmod_val]

lemma off_succ (c v : ZMod n) :
    off c (v + 1) = if off c v + 1 = n then 0 else off c v + 1 := by
  have hv := eq_add_off c v
  have hlt := off_lt c v
  have : v + 1 = c + ((off c v + 1 : ℕ) : ZMod n) := by
    conv_lhs => rw [hv]
    push_cast; ring
  rw [this, off_add_nat]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma off_pred (c v : ZMod n) :
    off c (v - 1) = if off c v = 0 then n - 1 else off c v - 1 := by
  have hv := eq_add_off c v
  have hlt := off_lt c v
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  split_ifs with h
  · have : v - 1 = c + ((n - 1 : ℕ) : ZMod n) := by
      conv_lhs => rw [hv]
      rw [h, Nat.cast_sub hn, ZMod.natCast_self]
      push_cast; ring
    rw [this, off_add_nat, Nat.mod_eq_of_lt (by omega)]
  · have : v - 1 = c + ((off c v - 1 : ℕ) : ZMod n) := by
      conv_lhs => rw [hv]
      rw [Nat.cast_sub (by omega : 1 ≤ off c v)]
      push_cast; ring
    rw [this, off_add_nat, Nat.mod_eq_of_lt (by omega)]

lemma off_shift (c v : ZMod n) (j : ℕ) (hj : j < n) :
    off (c + (j : ZMod n)) v = if j ≤ off c v then off c v - j else off c v + n - j := by
  have hv := eq_add_off c v
  have hlt := off_lt c v
  generalize off c v = d at hv hlt ⊢
  subst hv
  split_ifs with h
  · have : c + (d : ZMod n) = (c + (j : ZMod n)) + ((d - j : ℕ) : ZMod n) := by
      rw [Nat.cast_sub h]; ring
    rw [this, off_add_nat, Nat.mod_eq_of_lt (by omega)]
  · have : c + (d : ZMod n) = (c + (j : ZMod n)) + ((d + n - j : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega : j ≤ d + n)]
      push_cast; rw [ZMod.natCast_self]; ring
    rw [this, off_add_nat, Nat.mod_eq_of_lt (by omega)]

/-- The labelling of the oriented ring: port `0` everywhere leads to `x + 1`. -/
def lab0 : ZMod n → Fin 2 := fun _ => 0

/-- The network of the oriented ring. -/
abbrev RN (hn : 3 ≤ n) : Net (ZMod n) 2 := net (ringL n hn lab0)

lemma rn_nbr (hn : 3 ≤ n) (x : ZMod n) (p : Fin 2) :
    (RN hn).nbr x p = if p = 0 then x + 1 else x - 1 := rfl

lemma rn_degree (hn : 3 ≤ n) (x : ZMod n) : (RN hn).degree x = 2 := rfl

lemma off_nbr (hn : 3 ≤ n) (c x : ZMod n) (p : Fin 2) :
    off c ((RN hn).nbr x p) = (if off c x + 1 = n then 0 else off c x + 1) ∨
      off c ((RN hn).nbr x p) = (if off c x = 0 then n - 1 else off c x - 1) := by
  rw [rn_nbr]
  by_cases hp : p = 0
  · left; rw [if_pos hp, off_succ]
  · right; rw [if_neg hp, off_pred]

/-! ### The potentials of a stage

The undecided arc is the offsets `[0, u)` from `c`; the black hole is at the offset `j - 1`;
the right seeds are the offsets `[0, j - 1)` (next to the right end of the explored arc, at
offset `n - 1`), the left seeds the offsets `[j, u)` (next to its left end, at offset `u`). -/

/-- The left potential, as a function of the offset. -/
def phiLo (n u j d : ℕ) : ℕ := if d + 1 < j then n - u + 1 else if d < u then 0 else d - u + 1

/-- The right potential, as a function of the offset. -/
def phiRo (n u j d : ℕ) : ℕ := if d < j then 0 else if d < u then n - u + 1 else n - d

lemma phiLo_adj (u j d d' : ℕ) (hj : 1 ≤ j) (hju : j ≤ u) (hun : u < n) (hd : d < n)
    (hdb : d ≠ j - 1)
    (hd' : d' = (if d + 1 = n then 0 else d + 1) ∨ d' = (if d = 0 then n - 1 else d - 1)) :
    phiLo n u j d' ≤ phiLo n u j d + 1 := by
  unfold phiLo
  rcases hd' with h | h <;> subst h <;> split_ifs <;> omega

lemma phiRo_adj (u j d d' : ℕ) (hj : 1 ≤ j) (hju : j ≤ u) (hun : u < n) (hd : d < n)
    (hdb : d ≠ j - 1)
    (hd' : d' = (if d + 1 = n then 0 else d + 1) ∨ d' = (if d = 0 then n - 1 else d - 1)) :
    phiRo n u j d' ≤ phiRo n u j d + 1 := by
  unfold phiRo
  rcases hd' with h | h <;> subst h <;> split_ifs <;> omega

lemma phi_zone (u j d : ℕ) (hj : 1 ≤ j) (hju : j ≤ u) (hun : u < n) (hd : d < n)
    (hdb : d ≠ j - 1) :
    (n - u + 2) / 2 ≤ phiLo n u j d ∨ (n - u + 1) / 2 ≤ phiRo n u j d := by
  unfold phiLo phiRo
  split_ifs <;> omega

/-- The left seeds. -/
def SdLs (c : ZMod n) (u j : ℕ) : Set (ZMod n) := {v | j ≤ off c v ∧ off c v < u}

/-- The right seeds. -/
def SdRs (c : ZMod n) (j : ℕ) : Set (ZMod n) := {v | off c v + 1 < j}

lemma mem_SdLs (c v : ZMod n) (u j : ℕ) : v ∈ SdLs c u j ↔ j ≤ off c v ∧ off c v < u := Iff.rfl

lemma mem_SdRs (c v : ZMod n) (j : ℕ) : v ∈ SdRs c j ↔ off c v + 1 < j := Iff.rfl

/-- The left potential. -/
def phiL (c : ZMod n) (u j : ℕ) (v : ZMod n) : ℕ := phiLo n u j (off c v)

/-- The right potential. -/
def phiR (c : ZMod n) (u j : ℕ) (v : ZMod n) : ℕ := phiRo n u j (off c v)

variable (hn : 3 ≤ n) {S W : Type*} {k : ℕ} (P : Protocol S W 2)

/-- **An undecided state**: up to `T`, no agent has been delivered to a node at offset `< u`
from `c`; the home base `0` is not among them.  The execution is the one with the black hole
at `c` (the same as with the black hole at any undecided node, `good_congr`). -/
def Good (σ : ℕ → Fin k × Bool) (T : ℕ) (c : ZMod n) (u : ℕ) : Prop :=
  1 ≤ u ∧ u < n ∧ u ≤ off c 0 ∧
    ∀ t < T, ∀ p, (σ t).2 = true → (run (RN hn) c 0 P σ t).status (σ t).1 = .transit p →
      u ≤ off c ((RN hn).nbr ((run (RN hn) c 0 P σ t).pos (σ t).1) p)

lemma good_congr {σ : ℕ → Fin k × Bool} {T : ℕ} {c : ZMod n} {u : ℕ} (hG : Good hn P σ T c u)
    (b₁ : ZMod n) (hb₁ : off c b₁ < u) :
    ∀ t ≤ T, run (RN hn) c 0 P σ t = run (RN hn) b₁ 0 P σ t := by
  obtain ⟨hu1, -, -, hdel⟩ := hG
  refine run_bh_eq _ _ _ _ _ _ T fun t ht p htrue hs => ⟨fun h => ?_, fun h => ?_⟩
  · have := hdel t ht p htrue hs
    rw [h, off_self] at this; omega
  · have := hdel t ht p htrue hs
    rw [h] at this; omega

/-- **A stage**: from an undecided arc of `u ≥ 3` nodes, an undecided arc of at least
`⌊(u+1)/2⌋` nodes, after at least `⌊(n - u + 1)/2⌋` more moves. -/
theorem stage (hsolve : ∀ b : ZMod n, b ≠ 0 → Solves (ringL n hn lab0) 0 b P k)
    (σ : ℕ → Fin k × Bool) (T : ℕ) (c : ZMod n) (u : ℕ) (hG : Good hn P σ T c u)
    (hu : 3 ≤ u) :
    ∃ (σ' : ℕ → Fin k × Bool) (T' : ℕ) (c' : ZMod n) (u' : ℕ), Good hn P σ' T' c' u' ∧
      (u + 1) / 2 ≤ u' ∧ u' ≤ u ∧
      mv (RN hn) c 0 P σ T + (n - u + 1) / 2 ≤ mv (RN hn) c' 0 P σ' T' := by
  have hG0 := hG
  obtain ⟨hu1, hun, hu0, hdel⟩ := hG
  have hneq : ∀ x y : ZMod n, off c x ≠ off c y → x ≠ y := fun x y h e => h (e ▸ rfl)
  have hc0 : c ≠ 0 := hneq _ _ (by rw [off_self]; omega)
  have hk : 0 < k := (hsolve c hc0).1
  obtain ⟨j, hj⟩ : ∃ j, j = (u + 2) / 2 := ⟨_, rfl⟩
  have hj2 : 2 ≤ j := by omega
  have hju : j + 1 ≤ u := by omega
  set b : ZMod n := c + ((j - 1 : ℕ) : ZMod n) with hbdef
  set bL : ZMod n := c + ((u - 1 : ℕ) : ZMod n) with hbLdef
  have hob : off c b = j - 1 := by rw [hbdef, off_add_nat, Nat.mod_eq_of_lt (by omega)]
  have hobL : off c bL = u - 1 := by rw [hbLdef, off_add_nat, Nat.mod_eq_of_lt (by omega)]
  have hb0 : b ≠ 0 := hneq _ _ (by omega)
  have hbL0 : bL ≠ 0 := hneq _ _ (by omega)
  have hbbL : b ≠ bL := hneq _ _ (by omega)
  have hbc : b ≠ c := hneq _ _ (by rw [off_self]; omega)
  set β := thenRR σ T hk with hβdef
  have hβ : Fair β := thenRR_fair σ T hk
  have hβσ : ∀ t < T, β t = σ t := fun t ht => thenRR_lt σ T hk t ht
  have hpreX : ∀ x : ZMod n, off c x < u → ∀ t ≤ T,
      run (RN hn) x 0 P β t = run (RN hn) c 0 P σ t := by
    intro x hx t ht
    rw [run_sched_eq (RN hn) x 0 P β σ T hβσ t ht]
    exact (good_congr hn P hG0 x hx t ht).symm
  have hpreL : ∀ t ≤ T, run (RN hn) b 0 P β t = run (RN hn) bL 0 P β t := fun t ht => by
    rw [hpreX b (by omega) t ht, hpreX bL (by omega) t ht]
  have hpreR : ∀ t ≤ T, run (RN hn) b 0 P β t = run (RN hn) c 0 P β t := fun t ht => by
    rw [hpreX b (by omega) t ht, hpreX c (by rw [off_self]; omega) t ht]
  obtain ⟨Tsol, hsol⟩ := (hsolve b hb0).2 β hβ
  -- the seeds and the potentials
  have hvb : ∀ v, v ≠ b → off c v ≠ j - 1 := fun v hv h => hv (off_inj (h.trans hob.symm))
  have hz : ∀ v, v ≠ b → (n - u + 2) / 2 ≤ phiL c u j v ∨ (n - u + 1) / 2 ≤ phiR c u j v :=
    fun v hv => phi_zone u j _ (by omega) (by omega) hun (off_lt c v) (hvb v hv)
  have hadjL : ∀ v, v ≠ b → ∀ p : Fin 2, p.val < (RN hn).degree v →
      phiL c u j ((RN hn).nbr v p) ≤ phiL c u j v + 1 := fun v hv p _ =>
    phiLo_adj u j _ _ (by omega) (by omega) hun (off_lt c v) (hvb v hv) (off_nbr hn c v p)
  have hadjR : ∀ v, v ≠ b → ∀ p : Fin 2, p.val < (RN hn).degree v →
      phiR c u j ((RN hn).nbr v p) ≤ phiR c u j v + 1 := fun v hv p _ =>
    phiRo_adj u j _ _ (by omega) (by omega) hun (off_lt c v) (hvb v hv) (off_nbr hn c v p)
  have hseedL : ∀ v ∈ SdLs c u j, phiL c u j v = 0 := by
    intro v hv
    rw [mem_SdLs] at hv
    simp only [phiL, phiLo]; split_ifs <;> omega
  have hseedR : ∀ v ∈ SdRs c j, phiR c u j v = 0 := by
    intro v hv
    rw [mem_SdRs] at hv
    simp only [phiR, phiRo]; split_ifs <;> omega
  have hbLmem : bL ∈ SdLs c u j := by
    rw [mem_SdLs, hobL]; omega
  have hcmem : c ∈ SdRs c j := by
    rw [mem_SdRs, off_self]; omega
  have h0b : (0 : ZMod n) ≠ b := hb0.symm
  have hcross := cross_of_solved (ringL n hn lab0) b bL c 0 P (SdLs c u j) (SdRs c j) hbLmem
    hcmem hbbL hbc hk β T hpreL hpreR (fun σ' hf => (hsolve bL hbL0).2 σ' hf)
    (fun σ' hf => (hsolve c hc0).2 σ' hf) (phiL c u j) (phiR c u j) _ _ hz h0b Tsol hsol
  -- the first crossing
  have hex : ∃ t, Cross (phiL c u j) ((n - u + 2) / 2)
        (taint (RN hn) (SdLs c u j) b 0 P β T t) (run (RN hn) b 0 P β t) ∨
      Cross (phiR c u j) ((n - u + 1) / 2)
        (taint (RN hn) (SdRs c j) b 0 P β T t) (run (RN hn) b 0 P β t) := ⟨Tsol, hcross⟩
  have hτ := Nat.find_spec hex
  have hno := fun t (ht : t < Nat.find hex) => not_or.mp (Nat.find_min hex ht)
  set τ := Nat.find hex with hτdef
  have hTτ : T ≤ τ := by
    by_contra hlt
    push_neg at hlt
    rw [taint_le (RN hn) (SdLs c u j) b 0 P β T τ hlt.le,
      taint_le (RN hn) (SdRs c j) b 0 P β T τ hlt.le] at hτ
    rcases hτ with (⟨_, hi, -⟩ | ⟨_, hi, -⟩) | (⟨_, hi, -⟩ | ⟨_, hi, -⟩) <;> simp at hi
  have hfrzσ : ∀ (Sd : Set (ZMod n)) (t : ℕ), t < T → frz (RN hn) Sd b 0 P β T t = σ t :=
    fun Sd t ht => by simp [frz, ht, hβσ t ht]
  rcases hτ with hL | hR
  · -- the left side crossed first: freeze the right taint
    have hI := pinv_run (RN hn) b 0 P (SdLs c u j) (phiL c u j) hadjL hseedL h0b β T τ
    have haL := cross_le (RN hn) (phiL c u j) _ _ _ _ hI hL
    have htr := moves_transfer (RN hn) b c 0 P (SdLs c u j) (SdRs c j) hcmem (phiL c u j)
      (phiR c u j) _ _ hz h0b β T hpreR τ hno τ hTτ le_rfl
    refine ⟨frz (RN hn) (SdRs c j) b 0 P β T, τ, c, j, ⟨by omega, by omega, by omega, ?_⟩,
      by omega, by omega, ?_⟩
    · intro t ht p htrue hs
      by_cases htT : t < T
      · have hr := run_sched_eq (RN hn) c 0 P (frz (RN hn) (SdRs c j) b 0 P β T) σ T
          (hfrzσ (SdRs c j)) t htT.le
        rw [hfrzσ _ t htT] at htrue hs ⊢
        rw [hr] at hs ⊢
        exact le_trans (by omega) (hdel t htT p htrue hs)
      · obtain ⟨h1, h2⟩ := frz_delivery (RN hn) b c 0 P (SdRs c j) hcmem β T hpreR t
          (by omega) p htrue hs
        rw [mem_SdRs] at h1
        have h3 := hvb _ h2
        omega
    · have heq := mv_sched_eq (RN hn) c 0 P (frz (RN hn) (SdRs c j) b 0 P β T) σ T
        (hfrzσ (SdRs c j)) T le_rfl
      omega
  · -- the right side crossed first: freeze the left taint
    have hI := pinv_run (RN hn) b 0 P (SdRs c j) (phiR c u j) hadjR hseedR h0b β T τ
    have haR := cross_le (RN hn) (phiR c u j) _ _ _ _ hI hR
    have hzs : ∀ v, v ≠ b → (n - u + 1) / 2 ≤ phiR c u j v ∨ (n - u + 2) / 2 ≤ phiL c u j v :=
      fun v hv => (hz v hv).symm
    have hno' := fun t (ht : t < τ) => And.symm (hno t ht)
    have htr := moves_transfer (RN hn) b bL 0 P (SdRs c j) (SdLs c u j) hbLmem (phiR c u j)
      (phiL c u j) _ _ hzs h0b β T hpreL τ hno' τ hTτ le_rfl
    set σL := frz (RN hn) (SdLs c u j) b 0 P β T with hσL
    have hdelY : ∀ t < τ, ∀ p, (σL t).2 = true →
        (run (RN hn) bL 0 P σL t).status (σL t).1 = .transit p →
        ¬ (j - 1 ≤ off c ((RN hn).nbr ((run (RN hn) bL 0 P σL t).pos (σL t).1) p) ∧
          off c ((RN hn).nbr ((run (RN hn) bL 0 P σL t).pos (σL t).1) p) < u) := by
      intro t ht p htrue hs
      by_cases htT : t < T
      · have hr := run_sched_eq (RN hn) bL 0 P σL σ T (hfrzσ (SdLs c u j)) t htT.le
        rw [← good_congr hn P hG0 bL (by omega) t htT.le] at hr
        have hσLt : σL t = σ t := hfrzσ _ t htT
        rw [hσLt] at htrue hs ⊢
        rw [hr] at hs ⊢
        have := hdel t htT p htrue hs
        omega
      · obtain ⟨h1, h2⟩ := frz_delivery (RN hn) b bL 0 P (SdLs c u j) hbLmem β T hpreL t
          (by omega) p htrue hs
        rw [← hσL] at h1 h2
        rw [mem_SdLs] at h1
        have h3 := hvb _ h2
        omega
    have hYb : ∀ t ≤ τ, run (RN hn) bL 0 P σL t = run (RN hn) b 0 P σL t :=
      run_bh_eq _ _ _ _ _ _ τ fun t ht p htrue hs => by
        have := hdelY t ht p htrue hs
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h, hobL] at this; omega
        · rw [h, hob] at this; omega
    refine ⟨σL, τ, b, u - j + 1, ⟨by omega, by omega, ?_, ?_⟩, by omega, by omega, ?_⟩
    · rw [hbdef, off_shift c 0 (j - 1) (by omega), if_pos (by omega)]; omega
    · intro t ht p htrue hs
      rw [← hYb t ht.le] at hs ⊢
      have h1 := hdelY t ht p htrue hs
      have h2 := off_lt c ((RN hn).nbr ((run (RN hn) bL 0 P σL t).pos (σL t).1) p)
      rw [hbdef, off_shift c _ (j - 1) (by omega)]
      split_ifs <;> omega
    · have e1 := mv_bh_eq (RN hn) bL b 0 P σL τ hYb τ le_rfl
      have e2 := mv_sched_eq (RN hn) bL 0 P σL σ T (hfrzσ (SdLs c u j)) T le_rfl
      have e3 := mv_bh_eq (RN hn) c bL 0 P σ T (good_congr hn P hG0 bL (by omega)) T le_rfl
      omega

/-! ## Iterating the stages -/

/-- The number of moves the stages guarantee from an undecided arc of `u` nodes: constant
while `u > n/4`, and `⌊n/4⌋` per halving below. -/
def Hf (n u : ℕ) : ℕ := (n / 4) * (Nat.log 2 (min u (n / 4)) - 1)

lemma log_two_mul_add_one (x : ℕ) : Nat.log 2 (2 * x + 1) ≤ Nat.log 2 x + 1 := by
  have h := Nat.log_div_base 2 (2 * x + 1)
  rw [show (2 * x + 1) / 2 = x by omega] at h
  omega

lemma Hf_small (n u : ℕ) (hu : u ≤ 2) : Hf n u = 0 := by
  unfold Hf
  have : Nat.log 2 (min u (n / 4)) < 2 := by
    rcases Nat.eq_zero_or_pos (min u (n / 4)) with h | h
    · rw [h]; simp
    · exact Nat.log_lt_of_lt_pow (by omega) (by
        have := min_le_left u (n / 4); norm_num; omega)
  have : Nat.log 2 (min u (n / 4)) - 1 = 0 := by omega
  rw [this, Nat.mul_zero]

lemma Hf_step (n u u' : ℕ) (hu : 3 ≤ u) (hun : u < n) (h1 : (u + 1) / 2 ≤ u') (h2 : u' ≤ u) :
    Hf n u ≤ (n - u + 1) / 2 + Hf n u' := by
  unfold Hf
  by_cases hM : n / 4 ≤ u'
  · rw [min_eq_right hM, min_eq_right (le_trans hM h2)]
    omega
  · push_neg at hM
    rw [min_eq_left hM.le]
    have hlog : Nat.log 2 (min u (n / 4)) ≤ Nat.log 2 u' + 1 :=
      le_trans (Nat.log_mono_right (min_le_left _ _))
        (le_trans (Nat.log_mono_right (by omega : u ≤ 2 * u' + 1)) (log_two_mul_add_one u'))
    have hpos : 0 < Nat.log 2 u' := Nat.log_pos (by norm_num) (by omega)
    have hcost : n / 4 ≤ (n - u + 1) / 2 := by omega
    obtain ⟨x, hx⟩ : ∃ x, Nat.log 2 u' = x + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hx] at hlog ⊢
    have h3 : Nat.log 2 (min u (n / 4)) - 1 ≤ x + 1 := by omega
    calc n / 4 * (Nat.log 2 (min u (n / 4)) - 1) ≤ n / 4 * (x + 1) :=
          Nat.mul_le_mul_left _ h3
      _ = n / 4 + n / 4 * (x + 1 - 1) := by rw [Nat.add_sub_cancel, Nat.mul_succ]; ring
      _ ≤ (n - u + 1) / 2 + n / 4 * (x + 1 - 1) := by omega

/-- **Iterating the stages.** -/
theorem iterate (hsolve : ∀ b : ZMod n, b ≠ 0 → Solves (ringL n hn lab0) 0 b P k) (D : ℕ) :
    ∀ (σ : ℕ → Fin k × Bool) (T : ℕ) (c : ZMod n) (u : ℕ), Good hn P σ T c u → 2 ≤ u →
      D ≤ Hf n u → ∃ (σ' : ℕ → Fin k × Bool) (T' : ℕ) (c' : ZMod n) (u' : ℕ),
        Good hn P σ' T' c' u' ∧ 2 ≤ u' ∧
          mv (RN hn) c 0 P σ T + D ≤ mv (RN hn) c' 0 P σ' T' := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro σ T c u hG hu hD
    by_cases hD0 : D = 0
    · exact ⟨σ, T, c, u, hG, hu, by omega⟩
    have hu3 : 3 ≤ u := by
      by_contra h
      rw [Hf_small n u (by omega)] at hD
      omega
    obtain ⟨σ₁, T₁, c₁, u₁, hG₁, h1, h2, hmv⟩ := stage hn P hsolve σ T c u hG hu3
    have hun := hG.2.1
    have hstep := Hf_step n u u₁ hu3 hun h1 h2
    have hcost : 1 ≤ (n - u + 1) / 2 := by omega
    by_cases hDc : D ≤ (n - u + 1) / 2
    · exact ⟨σ₁, T₁, c₁, u₁, hG₁, by omega, by omega⟩
    · obtain ⟨σ', T', c', u', hG', hu', hmv'⟩ :=
        ih (D - (n - u + 1) / 2) (by omega) σ₁ T₁ c₁ u₁ hG₁ (by omega) (by omega)
      exact ⟨σ', T', c', u', hG', hu', by omega⟩

/-- **With two undecided nodes nothing is solved**: every uniform bound `m` on the moves
before a solved configuration is at least the moves made up to an undecided state. -/
theorem final_bound (hsolve : ∀ b : ZMod n, b ≠ 0 → Solves (ringL n hn lab0) 0 b P k)
    (σ : ℕ → Fin k × Bool) (T : ℕ) (c : ZMod n) (u : ℕ) (hG : Good hn P σ T c u)
    (hu : 2 ≤ u) (m : ℕ)
    (hm : ∀ b : ZMod n, b ≠ 0 → ∀ σ' : ℕ → Fin k × Bool, Fair σ' →
      ∃ T', Solved (RN hn) b (run (RN hn) b 0 P σ' T') ∧ mv (RN hn) b 0 P σ' T' ≤ m) :
    mv (RN hn) c 0 P σ T ≤ m := by
  have hneq : ∀ x y : ZMod n, off c x ≠ off c y → x ≠ y := fun x y h e => h (e ▸ rfl)
  have hG0 := hG
  obtain ⟨hu1, hun, hu0, -⟩ := hG
  have hc0 : c ≠ 0 := hneq _ _ (by rw [off_self]; omega)
  have hk : 0 < k := (hsolve c hc0).1
  set σf := thenRR σ T hk
  have hσf : ∀ t < T, σf t = σ t := fun t ht => thenRR_lt σ T hk t ht
  obtain ⟨T', hsol, hmT⟩ := hm c hc0 σf (thenRR_fair σ T hk)
  by_contra hlt
  push_neg at hlt
  have hmvT : mv (RN hn) c 0 P σf T = mv (RN hn) c 0 P σ T :=
    mv_sched_eq (RN hn) c 0 P σf σ T hσf T le_rfl
  have hT' : T' < T := by
    by_contra h
    push_neg at h
    have := mv_mono (RN hn) c 0 P σf h
    omega
  set c2 : ZMod n := c + ((1 : ℕ) : ZMod n)
  have hoc2 : off c c2 = 1 := by rw [off_add_nat, Nat.mod_eq_of_lt (by omega)]
  have hc20 : c2 ≠ 0 := hneq _ _ (by omega)
  have hcc2 : c ≠ c2 := hneq _ _ (by rw [off_self]; omega)
  have heq : run (RN hn) c 0 P σf T' = run (RN hn) c2 0 P σf T' := by
    rw [run_sched_eq (RN hn) c 0 P σf σ T hσf T' hT'.le,
      run_sched_eq (RN hn) c2 0 P σf σ T hσf T' hT'.le]
    exact good_congr hn P hG0 c2 (by omega) T' hT'.le
  obtain ⟨i, hi⟩ := hsol.1
  obtain ⟨out, hd, hf⟩ := hsol.2 i hi
  rw [heq] at hd hf
  have hns := not_solved_of_wrong_done (RN hn) c2 P 0 σf T' i out hd
    (by rw [hf]; simpa using hcc2)
  obtain ⟨t, ht⟩ := (hsolve c2 hc20).2 σf (thenRR_fair σ T hk)
  exact hns t ht

/-- **[Dobrev2007Ring], Theorem 1, `Ω(n log n)` form**: on the oriented ring of `n` nodes,
whatever the protocol and the number of agents, if the team solves black hole search from the
home base `0` wherever the black hole is, against every fair schedule, then every uniform
bound `m` on the number of moves made before a solved configuration is at least
`⌊n/4⌋ · (⌊log₂ ⌊n/4⌋⌋ − 1)`. -/
theorem lower_bound (hsolve : ∀ b : ZMod n, b ≠ 0 → Solves (ringL n hn lab0) 0 b P k)
    (m : ℕ)
    (hm : ∀ b : ZMod n, b ≠ 0 → ∀ σ' : ℕ → Fin k × Bool, Fair σ' →
      ∃ T', Solved (RN hn) b (run (RN hn) b 0 P σ' T') ∧ mv (RN hn) b 0 P σ' T' ≤ m) :
    (n / 4) * (Nat.log 2 (n / 4) - 1) ≤ m := by
  have hneq : ∀ x y : ZMod n, off 1 x ≠ off 1 y → x ≠ y := fun x y h e => h (e ▸ rfl)
  have ho0 : off (1 : ZMod n) 0 = n - 1 := by
    have := off_pred (1 : ZMod n) 1
    rw [off_self, if_pos rfl, sub_self] at this
    exact this
  have h10 : (1 : ZMod n) ≠ 0 := hneq _ _ (by rw [off_self, ho0]; omega)
  have hk : 0 < k := (hsolve 1 h10).1
  let σ0 : ℕ → Fin k × Bool := fun _ => (⟨0, hk⟩, false)
  have hG : Good hn P σ0 0 1 (n - 1) :=
    ⟨by omega, by omega, by rw [ho0], fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  have hHf : Hf n (n - 1) = (n / 4) * (Nat.log 2 (n / 4) - 1) := by
    unfold Hf; rw [min_eq_right (by omega)]
  obtain ⟨σ', T', c', u', hG', hu', hmv⟩ :=
    iterate hn P hsolve (Hf n (n - 1)) σ0 0 1 (n - 1) hG (by omega) le_rfl
  have := final_bound hn P hsolve σ' T' c' u' hG' hu' m hm
  simp only [mv] at hmv
  omega

end Ring

#print axioms rel_run
#print axioms stage
#print axioms lower_bound

end MobilityMatters.Papers.BlackHoleRingLower
