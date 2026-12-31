module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Schedulers

The timing assumptions shared by the models: fully synchronous, semi-synchronous,
sequential and asynchronous activation of Look–Compute–Move (or
Communicate–Compute–Move) cycles, and the *epoch* used to measure asynchronous time.
-/

namespace MobilityMatters.Schedule

variable {A : Type*}

/-! ## Round-based schedulers -/

/-- A round-based scheduler: in round `t` the robots of `active t` each execute one
atomic cycle. -/
def RoundSchedule (A : Type*) := ℕ → Set A

/-- Fairness: every robot is activated in infinitely many rounds. -/
def RoundSchedule.Fair (σ : RoundSchedule A) : Prop :=
  ∀ a t, ∃ t' ≥ t, a ∈ σ t'

-- atlas: mobile-robots-in-the-plane/scheduler/ssync
-- atlas: exploration-luminous/scheduler/ssync
/-- **SSYNC**: in each round a non-empty subset of robots, chosen by a fair
adversary, executes one atomic Look–Compute–Move cycle. -/
def IsSSync (σ : RoundSchedule A) : Prop :=
  (∀ t, (σ t).Nonempty) ∧ σ.Fair

-- atlas: mobile-robots-in-the-plane/scheduler/fsync
-- atlas: exploration-luminous/scheduler/fsync
/-- **FSYNC**: every robot executes one atomic cycle in every round. -/
def IsFSync (σ : RoundSchedule A) : Prop :=
  ∀ t, σ t = Set.univ

-- atlas: mobile-robots-in-the-plane/scheduler/sequential
/-- **Sequential**: an SSYNC scheduler that activates exactly one robot per round,
fairly. -/
def IsSequential (σ : RoundSchedule A) : Prop :=
  (∀ t, ∃ a, σ t = {a}) ∧ σ.Fair

theorem IsFSync.isSSync [Nonempty A] {σ : RoundSchedule A} (h : IsFSync σ) : IsSSync σ :=
  ⟨fun t => by rw [h t]; exact Set.univ_nonempty,
   fun a t => ⟨t, le_rfl, by rw [h t]; trivial⟩⟩

theorem IsSequential.isSSync {σ : RoundSchedule A} (h : IsSequential σ) : IsSSync σ :=
  ⟨fun t => by obtain ⟨a, ha⟩ := h.1 t; rw [ha]; exact Set.singleton_nonempty a, h.2⟩

/-- With two or more robots, a sequential schedule is never fully synchronous: the
two level-2 schedulers of the atlas are genuine alternatives. -/
theorem not_isSequential_and_isFSync {a b : A} (hab : a ≠ b) (σ : RoundSchedule A) :
    ¬ (IsSequential σ ∧ IsFSync σ) := by
  rintro ⟨⟨h1, -⟩, h2⟩
  obtain ⟨c, hc⟩ := h1 0
  have ha : a ∈ σ 0 := by rw [h2 0]; trivial
  have hb : b ∈ σ 0 := by rw [h2 0]; trivial
  rw [hc] at ha hb
  exact hab (ha.trans hb.symm)

/-! ## Asynchronous schedules -/

/-- An asynchronous schedule. Robot `a`'s `k`-th cycle takes its snapshot at
`look a k`, finishes computing at `compute a k` and finishes moving at `move a k`.
Each phase takes finite but arbitrary time, cycles of one robot do not overlap, and
every robot performs infinitely many cycles (no robot is starved and time diverges). -/
structure AsyncSchedule (A : Type*) where
  look : A → ℕ → ℝ
  compute : A → ℕ → ℝ
  move : A → ℕ → ℝ
  look_nonneg : ∀ a, 0 ≤ look a 0
  look_le_compute : ∀ a k, look a k ≤ compute a k
  compute_le_move : ∀ a k, compute a k ≤ move a k
  move_lt_look : ∀ a k, move a k < look a (k + 1)
  unbounded : ∀ a (T : ℝ), ∃ k, T ≤ look a k

-- atlas: mobile-robots-in-the-plane/scheduler/async
-- atlas: exploration-luminous/scheduler/async
/-- **ASYNC** places no constraint beyond being an asynchronous schedule. -/
def IsAsync (_ : AsyncSchedule A) : Prop := True

/-- An interval `[s, e]` is an **epoch** if every robot completes at least one full
cycle inside it. It need not be the shortest such interval. -/
def AsyncSchedule.IsEpoch (σ : AsyncSchedule A) (s e : ℝ) : Prop :=
  ∀ a, ∃ k, s ≤ σ.look a k ∧ σ.move a k ≤ e

/-- A division of the execution into consecutive epochs `[b i, b (i+1)]`, starting at
time `0`. A bound of `X` epochs must hold for every such division. -/
def AsyncSchedule.IsEpochDivision (σ : AsyncSchedule A) (b : ℕ → ℝ) : Prop :=
  b 0 = 0 ∧ StrictMono b ∧ ∀ i, σ.IsEpoch (b i) (b (i + 1))

/-- Any interval containing an epoch is an epoch (an epoch is not required to be the
shortest such interval). -/
theorem AsyncSchedule.IsEpoch.mono {σ : AsyncSchedule A} {s e s' e' : ℝ}
    (h : σ.IsEpoch s e) (hs : s' ≤ s) (he : e ≤ e') : σ.IsEpoch s' e' := by
  intro a
  obtain ⟨k, h1, h2⟩ := h a
  exact ⟨k, hs.trans h1, h2.trans he⟩

/-- LC-atomic ASYNC: no robot takes a snapshot strictly between another robot's Look
and the end of its Compute. -/
def AsyncSchedule.LCAtomic (σ : AsyncSchedule A) : Prop :=
  ∀ a b k j, a ≠ b → ¬ (σ.look a k < σ.look b j ∧ σ.look b j < σ.compute a k)

/-- Move-atomic ASYNC: no robot takes a snapshot while another robot is moving. -/
def AsyncSchedule.MoveAtomic (σ : AsyncSchedule A) : Prop :=
  ∀ a b k j, a ≠ b → ¬ (σ.compute a k < σ.look b j ∧ σ.look b j < σ.move a k)

/-- CM-atomic ASYNC: Compute and Move form one atomic block, so no robot takes a
snapshot between another robot's Look and the end of its Move. -/
def AsyncSchedule.CMAtomic (σ : AsyncSchedule A) : Prop :=
  ∀ a b k j, a ≠ b → ¬ (σ.look a k < σ.look b j ∧ σ.look b j < σ.move a k)

theorem AsyncSchedule.CMAtomic.lcAtomic {σ : AsyncSchedule A} (h : σ.CMAtomic) :
    σ.LCAtomic := fun a b k j hab ⟨h1, h2⟩ =>
  h a b k j hab ⟨h1, h2.trans_le (σ.compute_le_move a k)⟩

theorem AsyncSchedule.CMAtomic.moveAtomic {σ : AsyncSchedule A} (h : σ.CMAtomic) :
    σ.MoveAtomic := fun a b k j hab ⟨h1, h2⟩ =>
  h a b k j hab ⟨(σ.look_le_compute a k).trans_lt h1, h2⟩

/-- `k`-ASYNC (bounded asynchrony): while robot `a` performs one cycle, no other robot
starts more than `K` Looks. -/
-- result: 1-ASYNC
-- result: k-ASYNC for any fixed bound on the asynchrony
def AsyncSchedule.KBounded (σ : AsyncSchedule A) (K : ℕ) : Prop :=
  ∀ a b k (S : Finset ℕ), (∀ j ∈ S, σ.look a k ≤ σ.look b j ∧ σ.look b j ≤ σ.move a k) →
    S.card ≤ K

/-! ## Synchronous rounds as an asynchronous schedule

Atomic rounds are a special case of the asynchronous scheduler: a cycle executed in
round `t` is placed inside `[t, t + 2/3]`. -/

/-- The fully synchronous scheduler as an asynchronous schedule. -/
noncomputable def fsyncAsAsync (A : Type*) : AsyncSchedule A where
  look _ k := k
  compute _ k := k + 1 / 3
  move _ k := k + 2 / 3
  look_nonneg _ := by simp
  look_le_compute _ _ := by linarith
  compute_le_move _ _ := by linarith
  move_lt_look _ k := by push_cast; linarith
  unbounded _ T := by
    obtain ⟨k, hk⟩ := exists_nat_ge T
    exact ⟨k, hk⟩

/-- In the fully synchronous schedule every round `[t, t+1]` is an epoch. -/
theorem fsyncAsAsync_isEpoch (t : ℕ) :
    (fsyncAsAsync A).IsEpoch t (t + 1) := fun _ =>
  ⟨t, le_rfl, by simp only [fsyncAsAsync]; linarith⟩

/-- Fully synchronous rounds are CM-atomic, hence LC- and Move-atomic. -/
theorem fsyncAsAsync_cmAtomic : (fsyncAsAsync A).CMAtomic := by
  intro a b k j _ ⟨h1, h2⟩
  simp only [fsyncAsAsync] at h1 h2
  have h1' : (k : ℝ) < j := h1
  have : k < j := by exact_mod_cast h1'
  have : (k : ℝ) + 1 ≤ j := by exact_mod_cast this
  linarith

/-! ## Synchronous agents on graphs

For mobile agents the atlas uses the same two values (Communicate–Compute–Move
instead of Look–Compute–Move). -/

-- atlas: mobile-agents-on-graphs/timing/async
/-- Asynchronous agents: an asynchronous schedule of Communicate–Compute–Move steps. -/
def AgentAsync (_ : AsyncSchedule A) : Prop := True

-- result: synchronous setting
-- atlas: mobile-agents-on-graphs/timing/sync
/-- Synchronous agents: every agent communicates, computes and moves in every round. -/
def AgentSync (σ : RoundSchedule A) : Prop := IsFSync σ

end MobilityMatters.Schedule
