module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal

@[expose] public section

/-!
# The ASYNC_IC scheduler and a size-dependent crash budget for the plane event runs

Hub task #787 (plane engine finding 17, `PL-sched-budget`; audited and ruled in hub task #255,
ruling 22 Nov 2026; contract approved 8 Dec 2026).  The plane engine had no *instantaneous
Compute* asynchronous scheduler (ASYNC_IC: *Look*, *Compute* and the start of *Move* at one
instant, [Pattanayak2019Crash] §5, PDF p. 6) and its crash budget was either the fixed field
`faultBudget` or `k - 1` (`Assumptions/Model/Faults.lean`, `crashBudget`), so the budget
`⌊k/2⌋ - 2` of [Pattanayak2019Crash] Theorem 3 (Algorithm 5, PDF pp. 8–9) could not be stated.

This leaf adds both, without changing `Compose.lean`, `EventCore.lean`, `Faults.lean` or
`Faults/Crash.lean`.

* **Blocks** (`Block`): a finite interval of event times `[s, u)` with a nonempty set `B` of
  participants, split at `m`: in `[s, m)` only idle slots and one effective *Look* of each
  participant (from its idle phase), in `[m, u)` only idle slots and one effective *Compute* of each
  participant (which already starts its *Move*, `PlaneEventModel.lean`, `EState.run`).  A block is
  one logical instant; the event indices inside it only serialise its operations and the idle slots
  are encoding padding.  Every *Look* of a block sees the configuration at the block's start
  (`Block.look_sees_start`).  Progress and arrival events lie between blocks, so the *Moves* of
  different robots may overlap and be seen part way through.
* **The ASYNC_IC policy** (`InstantCompute`): every effective *Look* and every effective *Compute*
  lies in a block.  A crash can only fall before a robot's block or after its *Compute*: a crashed
  robot has no event from its crash time on (`PlaneEventCrash.frozen`), and a block asks for the
  *Compute* of every participant.
* **The budget as a function of the team** (`crashWith b`): a copy of the crash meaning
  (`Faults/Crash.lean`) with the budget `b` in place of `crashBudget`, used both for the admission
  and for the correct robots (`correctly`).  The source budget is `sourceBudget = fun _ k => k/2 - 2`;
  the truncated subtraction is harmless because the readings guard the world by `7 ≤ k`
  (`icReadings`).
* **The readings** (`eventsWith`, `readingsWith`, `icReadings`, `composeIC`, `composeICT`): the
  parts with `faults := crashWith b`, the event admission `eventAdmitted ∧ policy`, applied
  uniformly in `meets`, `solves` and `timeBound`, and the team guard `minTeam ≤ k`.  The event
  guard is the parts' one, `eventGuard ∧ atomicAsync = false` (`icReadings_events`), so the
  `atomicAsync` route to the rounds is not used.

## Results (source → Lean name → status)

| item | Lean name | status |
|---|---|---|
| looks of a block see its start | `Block.look_sees_start` | PROVED |
| legacy budget = fixed field / `k-1` on its branches | `crashBudget_of_allButOne`, `crashBudget_of_not_allButOne` | PROVED |
| legacy crash meaning recovered | `crashWith_crashBudget` | PROVED (`rfl`) |
| no block constraint: event readings unchanged | `eventsWith_any` | PROVED |
| legacy budget, no block constraint, no team guard: readings unchanged | `readingsWith_legacy` | PROVED |
| event readings never reach the hard-coded `crashBudget` goals | `gathering_holdsEv_budget_free`, `gathering_holdsEvFrom_budget_free` (+ docstring) | PROVED |
| `⌊k/2⌋-2` at 7 and 8 is 1 and 2 | `sourceBudget_seven`, `sourceBudget_eight` | PROVED |
| differs from every fixed budget, and from `k-1` at 7 | `sourceBudget_not_fixed`, `sourceBudget_ne_allButOne`, `crashBudget_ne_sourceBudget` | PROVED |
| separating execution (*Look*(0), *Look*(1), *Compute*(1), *Arrive*(1), *Compute*(0), …) | `not_instantCompute_of_prefix`, `sepRun_admitted`, `sepRun_not_instantCompute` | PROVED |
| fair ASYNC_IC run admitted with the source budget | `rrRun_admitted` | PROVED |
| simultaneous activation | `simRun_block`, `simRun_instantCompute` | PROVED |
| overlapping *Move* | `overlapRun_instantCompute`, `overlapRun_moving_at_look` | PROVED |
| [Pattanayak2019Crash] Thm 3, zero-colour optimality | — | WITHHELD / NOT STATED (no complete source model: the movement reading, segments in `planePaths` against the circular paths of Algorithm 5, PDF p. 8, is an open deviation) |

**The goals' event readings.**  `eventsWith` reads the goal only through `holdsEv` and
`holdsEvFrom`; the hard-coded `crashBudget` appears only in the round readings `holdsRun` and
`holdsRunFrom` of the `reachesCrashed` gathering goal (`Family/Gathering/Goal.lean`), and the
gathering goal's event readings read the faults meaning only through `ifNone` and `isCrash`, which
`crashWith b` shares with `Crash.meaning` for every `b` (`gathering_holdsEv_budget_free`).

**The separating execution** (contract #787, part 2/2): `sepRun` starts with
*Look*(0), *Look*(1), *Compute*(1), *Arrive*(1), *Compute*(0), *Arrive*(0) and continues with
fair round-robin cycles; it is admitted by the ordinary event reading (with no crash, for every
parts, frames-admissible adversary and non-terminating program) and is not ASYNC_IC: robot 1
arrives between robot 0's *Look* and *Compute*.  With the contract's seven robots
`(0,0),(3,0),…,(15,0),(0,1)` and a unit right move, that arrival moves robot 1 to `(4,0)`; the
separation itself does not depend on the program (`not_instantCompute_of_prefix`).  The concrete
positions are not formalised.

The scheduler leaf supplies no survey-result credit; no generated model imports it yet.
-/

namespace MobilityMatters.Assemble.Plane.InstantComputeSchedule

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

/-! ## The phases under one event (any system) -/

section Generic

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

theorem state_succ (r : ERun sys alg paths) (t : ℕ) :
    r.state (t + 1) = (r.state t).run alg paths (r.adv t) (r.ev t) := rfl

/-- An event of another robot leaves the phase of `j` unchanged. -/
theorem phase_run_ne (st : EState sys S) (a : sys.Adv) (e : Ev n sys.Pos) {j : Fin n}
    (h : e.robot ≠ some j) : (st.run alg paths a e).phase j = st.phase j := by
  cases e with
  | idle => rfl
  | look i =>
    have hij : j ≠ i := fun h' => h (by rw [h']; rfl)
    simp only [EState.run]
    split <;> simp [Function.update_of_ne hij]
  | compute i =>
    have hij : j ≠ i := fun h' => h (by rw [h']; rfl)
    simp only [EState.run]
    split <;> simp [Function.update_of_ne hij]
  | progress i q =>
    simp only [EState.run]
    split
    · split <;> rfl
    · rfl
  | arrive i =>
    have hij : j ≠ i := fun h' => h (by rw [h']; rfl)
    simp only [EState.run]
    split <;> simp [Function.update_of_ne hij]

/-- A *Look* and a progress event leave the configuration of a *Look* unchanged: the *Look*
changes only the phase. -/
theorem conf_run_look (st : EState sys S) (a : sys.Adv) (i : Fin n) :
    (st.run alg paths a (.look i)).conf = st.conf := by
  simp only [EState.run]
  split <;> rfl

theorem phase_succ_ne (r : ERun sys alg paths) (t : ℕ) {i j : Fin n}
    (he : (r.ev t).robot = some i) (hj : j ≠ i) :
    (r.state (t + 1)).phase j = (r.state t).phase j := by
  rw [state_succ]
  exact phase_run_ne _ _ _ (by rw [he]; exact fun h => hj (Option.some_inj.mp h).symm)

theorem phase_succ_look (r : ERun sys alg paths) (t : ℕ) {i : Fin n} (he : r.ev t = .look i)
    (h : (r.state t).phase i = .idle) :
    (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
  rw [state_succ, he]
  simp only [EState.run, h, Function.update_self]

theorem phase_succ_compute (r : ERun sys alg paths) (t : ℕ) {i : Fin n}
    (he : r.ev t = .compute i) {a : sys.Adv} {cf : Fin n → sys.Pos × sys.Light}
    (h : (r.state t).phase i = .looked a cf) : ∃ y, (r.state (t + 1)).phase i = .moving y := by
  rw [state_succ, he]
  simp only [EState.run, h, Function.update_self]
  exact ⟨_, rfl⟩

theorem phase_succ_arrive (r : ERun sys alg paths) (t : ℕ) {i : Fin n}
    (he : r.ev t = .arrive i) {y : sys.Pos} (h : (r.state t).phase i = .moving y) :
    (r.state (t + 1)).phase i = .idle := by
  rw [state_succ, he]
  simp only [EState.run, h, Function.update_self]

theorem phase_succ_progress (r : ERun sys alg paths) (t : ℕ) {i : Fin n} {q : sys.Pos}
    (he : r.ev t = .progress i q) : (r.state (t + 1)).phase = (r.state t).phase := by
  rw [state_succ, he]
  simp only [EState.run]
  split
  · split <;> rfl
  · rfl

/-! ## Blocks and the ASYNC_IC policy -/

/-- Robot `i` **computes** at time `t`: the event is its *Compute* and it holds a snapshot (the
*Compute* is effective and starts its *Move*). -/
def Computes (r : ERun sys alg paths) (t : ℕ) (i : Fin n) : Prop :=
  r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf

/-- An **instantaneous activation block** on the times `[s, u)` with the participants `B`. -/
def Block (r : ERun sys alg paths) (s u : ℕ) (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ ∃ m, s ≤ m ∧ m ≤ u ∧
    (∀ t, s ≤ t → t < m → r.ev t = .idle ∨ ∃ i ∈ B, r.Looks t i) ∧
    (∀ t, m ≤ t → t < u → r.ev t = .idle ∨ ∃ i ∈ B, Computes r t i) ∧
    (∀ i ∈ B, ∃ t, s ≤ t ∧ t < m ∧ r.Looks t i) ∧
    (∀ i ∈ B, ∃ t, m ≤ t ∧ t < u ∧ Computes r t i)

/-- The **ASYNC_IC policy**: every effective *Look* and every effective *Compute* lies in an
instantaneous activation block. -/
def InstantCompute (r : ERun sys alg paths) : Prop :=
  ∀ t i, (r.Looks t i ∨ Computes r t i) → ∃ s u B, s ≤ t ∧ t < u ∧ Block r s u B

/-- Idle slots and *Looks* leave the configuration unchanged. -/
theorem conf_const (r : ERun sys alg paths) {s m : ℕ}
    (hl : ∀ t, s ≤ t → t < m → r.ev t = .idle ∨ ∃ i, r.ev t = .look i) :
    ∀ t, s ≤ t → t ≤ m → (r.state t).conf = (r.state s).conf := by
  intro t hst htm
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [← ih (by omega), state_succ]
    rcases hl t hst (by omega) with h | ⟨i, h⟩
    · rw [h]; rfl
    · rw [h]; exact conf_run_look _ _ _

/-- **Every *Look* of a block sees the configuration at the start of the block.** -/
theorem Block.look_sees_start {r : ERun sys alg paths} {s u : ℕ} {B : Finset (Fin n)}
    (hB : Block r s u B) {t : ℕ} {i : Fin n} (hs : s ≤ t) (hu : t < u) (hl : r.Looks t i) :
    (r.state t).conf = (r.state s).conf := by
  obtain ⟨-, m, hsm, -, hL, hC, -, -⟩ := hB
  have htm : t < m := by
    by_contra hc
    rcases hC t (by omega) hu with h | ⟨j, -, h, -⟩
    · rw [hl.1] at h; cases h
    · rw [hl.1] at h; cases h
  refine conf_const r (fun t' h1 h2 => ?_) t hs htm.le
  rcases hL t' h1 h2 with h | ⟨j, -, h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, h⟩

/-! ## The separating execution: an arrival between a *Look* and its *Compute* -/

/-- **No ASYNC_IC run starts with** *Look*(i), *Look*(j), *Compute*(j), *Arrive*(j),
*Compute*(i): the block of *Look*(i) would contain the arrival of `j`. -/
theorem not_instantCompute_of_prefix (r : ERun sys alg paths) {i j : Fin n} (hij : i ≠ j)
    (h0 : r.ev 0 = .look i) (h1 : r.ev 1 = .look j) (h2 : r.ev 2 = .compute j)
    (h3 : r.ev 3 = .arrive j) : ¬ InstantCompute r := by
  intro hic
  obtain ⟨s, u, B, hs, hu, -, m, hsm, hmu, hL, hC, -, hCB⟩ := hic 0 i (Or.inl ⟨h0, rfl⟩)
  have hs0 : s = 0 := by omega
  subst hs0
  have hm : 0 < m := by
    by_contra hc
    rcases hC 0 (by omega) hu with h | ⟨k, -, h, -⟩
    · rw [h0] at h; cases h
    · rw [h0] at h; cases h
  have hiB : i ∈ B := by
    rcases hL 0 le_rfl hm with h | ⟨k, hk, h, -⟩
    · rw [h0] at h; cases h
    · rw [h0] at h; cases h; exact hk
  obtain ⟨t', ht1, ht2, he, -⟩ := hCB i hiB
  have ht' : 4 ≤ t' := by
    by_contra hc
    interval_cases t'
    · rw [h0] at he; cases he
    · rw [h1] at he; cases he
    · rw [h2] at he; cases he; exact hij rfl
    · rw [h3] at he; cases he
  by_cases h3m : 3 < m
  · rcases hL 3 (by omega) h3m with h | ⟨k, -, h, -⟩
    · rw [h3] at h; cases h
    · rw [h3] at h; cases h
  · rcases hC 3 (by omega) (by omega) with h | ⟨k, -, h, -⟩
    · rw [h3] at h; cases h
    · rw [h3] at h; cases h

/-! ## Round-robin cycles -/

/-- Robot `q mod n` of the round-robin cycles. -/
def rrIdx (hn : 0 < n) (q : ℕ) : Fin n := ⟨q % n, Nat.mod_lt _ hn⟩

/-- The **round-robin cycles**: robot `q mod n` looks at `3q`, computes at `3q + 1` and arrives at
`3q + 2`; every block has one participant. -/
def rrEv {Q : Type*} (hn : 0 < n) (t : ℕ) : Ev n Q :=
  if t % 3 = 0 then .look (rrIdx hn (t / 3))
  else if t % 3 = 1 then .compute (rrIdx hn (t / 3)) else .arrive (rrIdx hn (t / 3))

theorem rrEv_look {Q : Type*} (hn : 0 < n) (q : ℕ) :
    (rrEv hn (3 * q) : Ev n Q) = .look (rrIdx hn q) := by
  have h : 3 * q / 3 = q := by omega
  unfold rrEv; rw [h]; split_ifs <;> first | rfl | omega

theorem rrEv_compute {Q : Type*} (hn : 0 < n) (q : ℕ) :
    (rrEv hn (3 * q + 1) : Ev n Q) = .compute (rrIdx hn q) := by
  have h : (3 * q + 1) / 3 = q := by omega
  unfold rrEv; rw [h]; split_ifs <;> first | rfl | omega

theorem rrEv_arrive {Q : Type*} (hn : 0 < n) (q : ℕ) :
    (rrEv hn (3 * q + 2) : Ev n Q) = .arrive (rrIdx hn q) := by
  have h : (3 * q + 2) / 3 = q := by omega
  unfold rrEv; rw [h]; split_ifs <;> first | rfl | omega

/-- From an all-idle time `o` on, round-robin cycles: every robot is idle at `o + 3q`, robot
`q mod n` looks at `o + 3q`, computes at `o + 3q + 1` and completes a cycle at `o + 3q + 2`. -/
theorem rr_facts (r : ERun sys alg paths) (hn : 0 < n) (o : ℕ)
    (h0 : ∀ j, (r.state o).phase j = .idle) (hev : ∀ t, r.ev (o + t) = rrEv hn t) :
    ∀ q, (∀ j, (r.state (o + 3 * q)).phase j = .idle) ∧ r.Looks (o + 3 * q) (rrIdx hn q) ∧
      Computes r (o + 3 * q + 1) (rrIdx hn q) ∧ r.Completes (o + 3 * q + 2) (rrIdx hn q) := by
  have step : ∀ q, (∀ j, (r.state (o + 3 * q)).phase j = .idle) →
      r.Looks (o + 3 * q) (rrIdx hn q) ∧ Computes r (o + 3 * q + 1) (rrIdx hn q) ∧
      r.Completes (o + 3 * q + 2) (rrIdx hn q) ∧
      ∀ j, (r.state (o + 3 * q + 2 + 1)).phase j = .idle := by
    intro q ih
    set i := rrIdx hn q
    have e0 : r.ev (o + 3 * q) = .look i := (hev _).trans (rrEv_look hn q)
    have e1 : r.ev (o + 3 * q + 1) = .compute i := by
      rw [add_assoc]; exact (hev _).trans (rrEv_compute hn q)
    have e2 : r.ev (o + 3 * q + 2) = .arrive i := by
      rw [add_assoc]; exact (hev _).trans (rrEv_arrive hn q)
    have p1 := phase_succ_look r _ e0 (ih i)
    obtain ⟨y, p2⟩ := phase_succ_compute r _ e1 p1
    have p3 := phase_succ_arrive r _ e2 p2
    refine ⟨⟨e0, ih i⟩, ⟨e1, _, _, p1⟩, ⟨e2, y, p2⟩, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; exact p3
    · rw [phase_succ_ne r _ (by rw [e2]; rfl) hj, phase_succ_ne r _ (by rw [e1]; rfl) hj,
        phase_succ_ne r _ (by rw [e0]; rfl) hj]
      exact ih j
  have idle : ∀ q j, (r.state (o + 3 * q)).phase j = .idle := by
    intro q
    induction q with
    | zero => simpa using h0
    | succ q ih =>
      have h : o + 3 * (q + 1) = o + 3 * q + 2 + 1 := by ring
      rw [h]; exact (step q ih).2.2.2
  intro q
  obtain ⟨a, b, c, -⟩ := step q (idle q)
  exact ⟨idle q, a, b, c⟩

/-- The round-robin cycles from an all-idle time `o` on are ASYNC_IC on the times `≥ o`, and
fair. -/
theorem rr_blocks (r : ERun sys alg paths) (hn : 0 < n) (o : ℕ)
    (h0 : ∀ j, (r.state o).phase j = .idle) (hev : ∀ t, r.ev (o + t) = rrEv hn t) :
    (∀ t i, o ≤ t → (r.Looks t i ∨ Computes r t i) → ∃ s u B, s ≤ t ∧ t < u ∧ Block r s u B) ∧
      ∀ i T, ∃ t ≥ T, r.Completes t i := by
  have F := rr_facts r hn o h0 hev
  constructor
  · intro t i ht hlc
    set q := (t - o) / 3
    have hq : t = o + 3 * q + (t - o) % 3 := by omega
    have hblock : Block r (o + 3 * q) (o + 3 * q + 2) {rrIdx hn q} := by
      obtain ⟨-, hl, hc, -⟩ := F q
      refine ⟨Finset.singleton_nonempty _, o + 3 * q + 1, by omega, by omega,
        fun t' h1 h2 => ?_, fun t' h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · obtain rfl : t' = o + 3 * q := by omega
        exact Or.inr ⟨_, Finset.mem_singleton_self _, hl⟩
      · obtain rfl : t' = o + 3 * q + 1 := by omega
        exact Or.inr ⟨_, Finset.mem_singleton_self _, hc⟩
      · rw [Finset.mem_singleton.mp hj]; exact ⟨_, le_rfl, by omega, hl⟩
      · rw [Finset.mem_singleton.mp hj]; exact ⟨_, le_rfl, by omega, hc⟩
    have hr : (t - o) % 3 < 2 := by
      by_contra hc
      have h2 : t = o + 3 * q + 2 := by omega
      have e2 : r.ev t = .arrive (rrIdx hn q) := by
        rw [h2, add_assoc]; exact (hev _).trans (rrEv_arrive hn q)
      rcases hlc with ⟨h, -⟩ | ⟨h, -⟩
      · rw [e2] at h; cases h
      · rw [e2] at h; cases h
    exact ⟨_, _, _, by omega, by omega, hblock⟩
  · intro i T
    have hmod : (n * T + i.val) % n = i.val := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt
    have hidx : rrIdx hn (n * T + i.val) = i := Fin.ext hmod
    have hT : T ≤ n * T := Nat.le_mul_of_pos_left T hn
    refine ⟨o + 3 * (n * T + i.val) + 2, by omega, ?_⟩
    have hc := (F (n * T + i.val)).2.2.2
    rw [hidx] at hc; exact hc

/-- The **round-robin run** from `c₀`: ASYNC_IC with one participant per block. -/
def rrRun (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) (hn : 0 < n) :
    ERun sys alg paths where
  c₀ := c₀
  ev := rrEv hn
  adv := adv

theorem rrRun_props (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) (hn : 0 < n) :
    InstantCompute (rrRun (alg := alg) (paths := paths) c₀ adv hn) ∧
      ∀ i T, ∃ t ≥ T, (rrRun (alg := alg) (paths := paths) c₀ adv hn).Completes t i := by
  obtain ⟨h1, h2⟩ := rr_blocks (rrRun (alg := alg) (paths := paths) c₀ adv hn) hn 0
    (fun _ => rfl) (fun t => by rw [Nat.zero_add]; rfl)
  exact ⟨fun t i h => h1 t i (Nat.zero_le t) h, h2⟩

/-- The events of the **separating run**: *Look*(i), *Look*(j), *Compute*(j), *Arrive*(j),
*Compute*(i), *Arrive*(i), then round-robin cycles. -/
def sepEv {Q : Type*} (i j : Fin n) (hn : 0 < n) : ℕ → Ev n Q
  | 0 => .look i
  | 1 => .look j
  | 2 => .compute j
  | 3 => .arrive j
  | 4 => .compute i
  | 5 => .arrive i
  | t + 6 => rrEv hn t

/-- The **separating run** from `c₀`. -/
def sepRun (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) (i j : Fin n) (hn : 0 < n) :
    ERun sys alg paths where
  c₀ := c₀
  ev := sepEv i j hn
  adv := adv

/-- The separating run is fair (every robot completes infinitely many cycles) and not ASYNC_IC. -/
theorem sepRun_props (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) {i j : Fin n}
    (hij : i ≠ j) (hn : 0 < n) :
    (∀ l T, ∃ t ≥ T, (sepRun (alg := alg) (paths := paths) c₀ adv i j hn).Completes t l) ∧
      ¬ InstantCompute (sepRun (alg := alg) (paths := paths) c₀ adv i j hn) := by
  set r := sepRun (alg := alg) (paths := paths) c₀ adv i j hn
  refine ⟨?_, not_instantCompute_of_prefix r hij rfl rfl rfl rfl⟩
  have hji : j ≠ i := Ne.symm hij
  -- robot `i`
  have i1 := phase_succ_look r 0 (i := i) rfl rfl
  have i2 : (r.state 2).phase i = _ := (phase_succ_ne r 1 (i := j) rfl hij).trans i1
  have i3 : (r.state 3).phase i = _ := (phase_succ_ne r 2 (i := j) rfl hij).trans i2
  have i4 : (r.state 4).phase i = _ := (phase_succ_ne r 3 (i := j) rfl hij).trans i3
  obtain ⟨yi, i5⟩ := phase_succ_compute r 4 (i := i) rfl i4
  have i6 := phase_succ_arrive r 5 (i := i) rfl i5
  -- robot `j`
  have j1 : (r.state 1).phase j = .idle := phase_succ_ne r 0 (i := i) rfl hji
  have j2 := phase_succ_look r 1 (i := j) rfl j1
  obtain ⟨yj, j3⟩ := phase_succ_compute r 2 (i := j) rfl j2
  have j4 := phase_succ_arrive r 3 (i := j) rfl j3
  have j5 : (r.state 5).phase j = .idle := (phase_succ_ne r 4 (i := i) rfl hji).trans j4
  have j6 : (r.state 6).phase j = .idle := (phase_succ_ne r 5 (i := i) rfl hji).trans j5
  have h6 : ∀ l, (r.state 6).phase l = .idle := by
    intro l
    by_cases hli : l = i
    · subst hli; exact i6
    by_cases hlj : l = j
    · subst hlj; exact j6
    have e : ∀ t, t < 6 → (r.ev t).robot = some i ∨ (r.ev t).robot = some j := by
      intro t ht
      interval_cases t <;> simp [r, sepRun, sepEv, Ev.robot]
    have key : ∀ t, t ≤ 6 → (r.state t).phase l = .idle := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        rcases e t (by omega) with h | h
        · rw [phase_succ_ne r t h hli]; exact ih (by omega)
        · rw [phase_succ_ne r t h hlj]; exact ih (by omega)
    exact key 6 le_rfl
  exact (rr_blocks r hn 6 h6 (fun t => by
    show sepEv i j hn (6 + t) = _
    rw [Nat.add_comm]; rfl)).2

/-! ## The simultaneous-activation and overlapping-*Move* tests -/

/-- **Simultaneous activation**: *Look*(i), *Look*(j), *Compute*(i), *Compute*(j), *Arrive*(i),
*Arrive*(j), then idle. -/
def simEv {Q : Type*} (i j : Fin n) : ℕ → Ev n Q
  | 0 => .look i
  | 1 => .look j
  | 2 => .compute i
  | 3 => .compute j
  | 4 => .arrive i
  | 5 => .arrive j
  | _ + 6 => .idle

def simRun (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) (i j : Fin n) : ERun sys alg paths where
  c₀ := c₀
  ev := simEv i j
  adv := adv

/-- The two robots are activated in **one block**. -/
theorem simRun_block (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) {i j : Fin n}
    (hij : i ≠ j) : Block (simRun (alg := alg) (paths := paths) c₀ adv i j) 0 4 {i, j} := by
  set r := simRun (alg := alg) (paths := paths) c₀ adv i j
  have hji : j ≠ i := Ne.symm hij
  have l0 : r.Looks 0 i := ⟨rfl, rfl⟩
  have j1 : (r.state 1).phase j = .idle := phase_succ_ne r 0 (i := i) rfl hji
  have l1 : r.Looks 1 j := ⟨rfl, j1⟩
  have i1 := phase_succ_look r 0 (i := i) rfl rfl
  have i2 : (r.state 2).phase i = _ := (phase_succ_ne r 1 (i := j) rfl hij).trans i1
  have c2 : Computes r 2 i := ⟨rfl, _, _, i2⟩
  have j2 := phase_succ_look r 1 (i := j) rfl j1
  have j3 : (r.state 3).phase j = _ := (phase_succ_ne r 2 (i := i) rfl hji).trans j2
  have c3 : Computes r 3 j := ⟨rfl, _, _, j3⟩
  refine ⟨⟨i, by simp⟩, 2, by omega, by omega, fun t h1 h2 => ?_, fun t h1 h2 => ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · interval_cases t
    · exact Or.inr ⟨i, by simp, l0⟩
    · exact Or.inr ⟨j, by simp, l1⟩
  · interval_cases t
    · exact Or.inr ⟨i, by simp, c2⟩
    · exact Or.inr ⟨j, by simp, c3⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨0, le_rfl, by omega, l0⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨1, by omega, by omega, l1⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨2, le_rfl, by omega, c2⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨3, by omega, by omega, c3⟩

theorem simRun_instantCompute (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) {i j : Fin n}
    (hij : i ≠ j) : InstantCompute (simRun (alg := alg) (paths := paths) c₀ adv i j) := by
  intro t k h
  have hx := h.imp (fun h => h.1) (fun h => h.1)
  have ht : t < 4 := by
    match t, hx with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ => omega
    | 4, hx => rcases hx with hx | hx <;> cases hx
    | 5, hx => rcases hx with hx | hx <;> cases hx
    | _ + 6, hx => rcases hx with hx | hx <;> cases hx
  exact ⟨0, 4, {i, j}, by omega, ht, simRun_block c₀ adv hij⟩

/-- **Overlapping *Move***: *Look*(i), *Compute*(i), a progress of `i`, *Look*(j), *Compute*(j),
*Arrive*(i), *Arrive*(j), then idle: robot `j` looks while robot `i` is moving, part way. -/
def overlapEv {Q : Type*} (i j : Fin n) (q : Q) : ℕ → Ev n Q
  | 0 => .look i
  | 1 => .compute i
  | 2 => .progress i q
  | 3 => .look j
  | 4 => .compute j
  | 5 => .arrive i
  | 6 => .arrive j
  | _ + 7 => .idle

def overlapRun (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) (i j : Fin n) (q : sys.Pos) :
    ERun sys alg paths where
  c₀ := c₀
  ev := overlapEv i j q
  adv := adv

theorem overlapRun_facts (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) {i j : Fin n}
    (hij : i ≠ j) (q : sys.Pos) :
    let r := overlapRun (alg := alg) (paths := paths) c₀ adv i j q
    r.Looks 0 i ∧ Computes r 1 i ∧ r.Looks 3 j ∧ Computes r 4 j ∧
      ∃ y, (r.state 3).phase i = .moving y := by
  intro r
  have hji : j ≠ i := Ne.symm hij
  have i1 := phase_succ_look r 0 (i := i) rfl rfl
  obtain ⟨y, i2⟩ := phase_succ_compute r 1 (i := i) rfl i1
  have i3 : (r.state 3).phase i = .moving y := by
    rw [phase_succ_progress r 2 (i := i) (q := q) rfl]; exact i2
  have j3 : (r.state 3).phase j = .idle := by
    rw [phase_succ_ne r 2 (i := i) rfl hji, phase_succ_ne r 1 (i := i) rfl hji,
      phase_succ_ne r 0 (i := i) rfl hji]
    rfl
  have j4 := phase_succ_look r 3 (i := j) rfl j3
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, _, _, i1⟩, ⟨rfl, j3⟩, ⟨rfl, _, _, j4⟩, y, i3⟩

/-- In the overlapping-*Move* run robot `j` looks while robot `i` is moving. -/
theorem overlapRun_moving_at_look (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) {i j : Fin n}
    (hij : i ≠ j) (q : sys.Pos) :
    (overlapRun (alg := alg) (paths := paths) c₀ adv i j q).Looks 3 j ∧
      ∃ y, ((overlapRun (alg := alg) (paths := paths) c₀ adv i j q).state 3).phase i
        = .moving y :=
  ⟨(overlapRun_facts c₀ adv hij q).2.2.1, (overlapRun_facts c₀ adv hij q).2.2.2.2⟩

/-- The overlapping-*Move* run is ASYNC_IC (blocks `[0, 2)` of `i` and `[3, 5)` of `j`). -/
theorem overlapRun_instantCompute (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) {i j : Fin n}
    (hij : i ≠ j) (q : sys.Pos) :
    InstantCompute (overlapRun (alg := alg) (paths := paths) c₀ adv i j q) := by
  set r := overlapRun (alg := alg) (paths := paths) c₀ adv i j q
  obtain ⟨l0, c1, l3, c4, -⟩ := overlapRun_facts (alg := alg) (paths := paths) c₀ adv hij q
  have b1 : Block r 0 2 {i} := by
    refine ⟨Finset.singleton_nonempty _, 1, by omega, by omega, fun t h1 h2 => ?_,
      fun t h1 h2 => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : t = 0 := by omega
      exact Or.inr ⟨i, by simp, l0⟩
    · obtain rfl : t = 1 := by omega
      exact Or.inr ⟨i, by simp, c1⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨0, le_rfl, by omega, l0⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨1, le_rfl, by omega, c1⟩
  have b2 : Block r 3 5 {j} := by
    refine ⟨Finset.singleton_nonempty _, 4, by omega, by omega, fun t h1 h2 => ?_,
      fun t h1 h2 => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : t = 3 := by omega
      exact Or.inr ⟨j, by simp, l3⟩
    · obtain rfl : t = 4 := by omega
      exact Or.inr ⟨j, by simp, c4⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨3, le_rfl, by omega, l3⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨4, le_rfl, by omega, c4⟩
  intro t k h
  have e : ∀ x, (r.ev t = .look x ∨ r.ev t = .compute x) → t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 := by
    intro x hx
    match t, hx with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, hx => rcases hx with hx | hx <;> cases hx
    | 3, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 4, _ => exact Or.inr (Or.inr (Or.inr rfl))
    | 5, hx => rcases hx with hx | hx <;> cases hx
    | 6, hx => rcases hx with hx | hx <;> cases hx
    | _ + 7, hx => rcases hx with hx | hx <;> cases hx
  have ht := e k (h.imp (fun h => h.1) (fun h => h.1))
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨0, 2, {i}, le_rfl, by omega, b1⟩
  · exact ⟨0, 2, {i}, by omega, by omega, b1⟩
  · exact ⟨3, 5, {j}, le_rfl, by omega, b2⟩
  · exact ⟨3, 5, {j}, by omega, by omega, b2⟩

end Generic

/-! ## The crash budget as a function of the team -/

/-- The **crash meaning with the budget `b`**: a copy of `Faults/Crash.lean`'s meaning with `b`
in place of `crashBudget`, in the admission (`budget`) and in the correct robots (`correctly`). -/
def crashWith (b : PlaneAxes → ℕ → ℕ) : Model.Faults.Meaning where
  budget := b
  holds := fun bud e => CrashFaults bud e
  ifNone := fun _ c => c
  correctly := @fun axes k _ e Q _ => ∀ d : CrashData e,
    AtMostFaulty (b axes k) d.crashed → Q (correctRobots d.crashed)
  isCrash := (PlaneFaults.crash = .crash)

/-- The **source budget** of [Pattanayak2019Crash] Theorem 3 (PDF p. 8): `⌊k/2⌋ - 2` crashes. -/
def sourceBudget : PlaneAxes → ℕ → ℕ := fun _ k => k / 2 - 2

/-- With the legacy budget the copy **is** the crash meaning. -/
theorem crashWith_crashBudget :
    crashWith Model.Faults.crashBudget = Model.Faults.Crash.meaning := rfl

theorem crashBudget_of_allButOne {axes : PlaneAxes} (h : axes.crashAllButOne = true) (k : ℕ) :
    Model.Faults.crashBudget axes k = k - 1 := by
  simp [Model.Faults.crashBudget, h]

theorem crashBudget_of_not_allButOne {axes : PlaneAxes} (h : axes.crashAllButOne = false)
    (k : ℕ) : Model.Faults.crashBudget axes k = axes.faultBudget := by
  simp [Model.Faults.crashBudget, h]

theorem sourceBudget_seven (axes : PlaneAxes) : sourceBudget axes 7 = 1 := rfl

theorem sourceBudget_eight (axes : PlaneAxes) : sourceBudget axes 8 = 2 := rfl

/-- The source budget is **no fixed budget** on the teams of at least seven robots. -/
theorem sourceBudget_not_fixed (axes : PlaneAxes) (c : ℕ) :
    ¬ ∀ k, 7 ≤ k → sourceBudget axes k = c := by
  intro h
  have h7 := h 7 le_rfl
  have h8 := h 8 (by norm_num)
  rw [sourceBudget_seven] at h7
  rw [sourceBudget_eight] at h8
  omega

/-- At seven robots the source budget is not the wait-free `k - 1`. -/
theorem sourceBudget_ne_allButOne (axes : PlaneAxes) : sourceBudget axes 7 ≠ 7 - 1 := by
  rw [sourceBudget_seven]; norm_num

/-- **The legacy budget is never the source budget**: for every axes record it differs from
`⌊k/2⌋ - 2` at seven or at eight robots. -/
theorem crashBudget_ne_sourceBudget (axes : PlaneAxes) :
    ∃ k, 7 ≤ k ∧ k ≤ 8 ∧ Model.Faults.crashBudget axes k ≠ sourceBudget axes k := by
  cases hc : axes.crashAllButOne
  · by_cases hf : axes.faultBudget = 1
    · refine ⟨8, by norm_num, le_rfl, ?_⟩
      rw [crashBudget_of_not_allButOne hc, sourceBudget_eight, hf]; norm_num
    · refine ⟨7, le_rfl, by norm_num, ?_⟩
      rw [crashBudget_of_not_allButOne hc, sourceBudget_seven]; exact hf
  · refine ⟨7, le_rfl, by norm_num, ?_⟩
    rw [crashBudget_of_allButOne hc, sourceBudget_seven]; norm_num

/-- The gathering goal's event reading does not read the budget: it is the same with `crashWith b`
for every `b` as with the crash meaning (it reads only `ifNone` and `isCrash`). -/
theorem gathering_holdsEv_budget_free (goal : PlaneGoal) (b : PlaneAxes → ℕ → ℕ) {k : ℕ}
    (pos : ℕ → Config k) (Fs : Set (Fin k)) (crashAt : Fin k → ℕ) (p : Multiset P) :
    (Family.Gathering.Goal.meaning goal).holdsEv (crashWith b) pos Fs crashAt p =
      (Family.Gathering.Goal.meaning goal).holdsEv Model.Faults.Crash.meaning pos Fs crashAt p :=
  rfl

theorem gathering_holdsEvFrom_budget_free (goal : PlaneGoal) (b : PlaneAxes → ℕ → ℕ) {k : ℕ}
    (pos : ℕ → Config k) (Fs : Set (Fin k)) (crashAt : Fin k → ℕ) (p : Multiset P) (T : ℕ) :
    (Family.Gathering.Goal.meaning goal).holdsEvFrom (crashWith b) pos Fs crashAt p T =
      (Family.Gathering.Goal.meaning goal).holdsEvFrom Model.Faults.Crash.meaning pos Fs crashAt
        p T :=
  rfl

/-! ## The readings -/

/-- The parts with the crash budget `b`. -/
def withCrashBudget (X : Parts) (b : PlaneAxes → ℕ → ℕ) : Parts :=
  { X with faults := crashWith b }

theorem withCrashBudget_legacy (X : Parts) (hX : X.faults = Model.Faults.Crash.meaning) :
    withCrashBudget X Model.Faults.crashBudget = X := by
  cases X; cases hX; rfl

/-- A **policy** on the event runs (a scheduler constraint). -/
abbrev RunPolicy (axes : PlaneAxes) : Type :=
  ∀ (k : ℕ) (alg : PlaneAlgo axes k), PlaneEventRun axes alg → Prop

/-- No constraint: the ordinary ASYNC event runs. -/
def anyPolicy (axes : PlaneAxes) : RunPolicy axes := fun _ _ _ => True

/-- The **ASYNC_IC policy**. -/
def icPolicy (axes : PlaneAxes) : RunPolicy axes := fun _ _ r => InstantCompute r

/-- The **event branch with a policy**: `Parts.events`, with the admission `eventAdmitted ∧ pol`
in `meets`, `solves` and `timeBound` alike. -/
def eventsWith (X : Parts) (axes : PlaneAxes) (pol : RunPolicy axes)
    (contact : Option ContactRule := none) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneEventRun axes (prog.at w.2.pattern), ∃ d : PlaneEventCrash r,
      (X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
        pol k _ r) ∧
      withContact contact r.posAt (X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern)
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      (X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
        pol k _ r) →
      withContact contact r.posAt (X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern)
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      (X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
        pol k _ r) →
      ∀ T, r.EpochsOn d.crashedᶜ m 0 T →
        withContact contact r.posAt
          (X.goal.holdsEvFrom X.faults r.posAt d.crashed d.crashAt w.2.pattern T)

/-- **Without a constraint the event branch is the parts' one.** -/
theorem eventsWith_any (X : Parts) (axes : PlaneAxes) (contact : Option ContactRule) :
    eventsWith X axes (anyPolicy axes) contact = X.events axes contact := by
  simp only [eventsWith, Parts.events, anyPolicy, and_true]

/-- The **readings with the budget `b`, the policy `pol` and the team guard `minTeam ≤ k`**: the
readings of the parts with `faults := crashWith b`, with the guarded world and the event branch
`eventsWith`. -/
def readingsWith (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) (b : PlaneAxes → ℕ → ℕ)
    (pol : RunPolicy axes) (minTeam : ℕ) (contact : Option ContactRule := none) :
    Readings axes :=
  { (withCrashBudget X b).readings axes goal contact with
    wellFormed := fun w => minTeam ≤ w.1 ∧
      ((withCrashBudget X b).readings axes goal contact).wellFormed w
    ev := eventsWith (withCrashBudget X b) axes pol contact }

/-- **Recovery**: with the legacy budget, no constraint and no team guard, the readings are the
parts' readings (for crash parts). -/
theorem readingsWith_legacy (X : Parts) (hX : X.faults = Model.Faults.Crash.meaning)
    (axes : PlaneAxes) (goal : PlaneGoal) (contact : Option ContactRule) :
    readingsWith X axes goal Model.Faults.crashBudget (anyPolicy axes) 0 contact =
      X.readings axes goal contact := by
  unfold readingsWith
  rw [withCrashBudget_legacy X hX, eventsWith_any]
  simp only [Nat.zero_le, true_and]
  rfl

/-- The **source readings**: budget `⌊k/2⌋ - 2`, ASYNC_IC, at least seven robots. -/
def icReadings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule := none) : Readings axes :=
  readingsWith X axes goal sourceBudget (icPolicy axes) 7 contact

/-- The source readings keep the parts' event guard, with `atomicAsync = false`. -/
theorem icReadings_events (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) :
    (icReadings X axes goal contact).events ↔
      X.scheduler.eventGuard ∧ axes.atomicAsync = false := Iff.rfl

/-- The source readings guard the world by `7 ≤ k`. -/
theorem icReadings_wellFormed (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) (w : PlaneWorld) :
    (icReadings X axes goal contact).wellFormed w ↔
      7 ≤ w.1 ∧ ((withCrashBudget X sourceBudget).readings axes goal contact).wellFormed w :=
  Iff.rfl

/-- The admission of the source readings: at most `⌊k/2⌋ - 2` crashes, ASYNC_IC. -/
theorem icReadings_admitted_iff (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hev : X.scheduler.eventRun = none := by rfl) :
    ((withCrashBudget X sourceBudget).eventAdmitted axes c₀ r d ∧ icPolicy axes k alg r) ↔
      (r.c₀ = c₀ ∧ X.framesOkRun axes alg r.adv ∧ AtMostFaulty (k / 2 - 2) d.crashed ∧
        (∀ i, i ∉ d.crashed → ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) ∧
        (∀ i t, r.HaltsAt t i → ∀ t' > t, (r.ev t').robot ≠ some i)) ∧ InstantCompute r := by
  rw [Parts.eventAdmitted_of_none (withCrashBudget X sourceBudget) hev]
  rfl

/-- The **source model** of the readings. -/
def composeIC (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule := none) : Model :=
  modelOf axes goal (icReadings X axes goal contact)

/-- The **source model with the team in the instance** (as `composeT`). -/
noncomputable def composeICT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) (contact : Option ContactRule := none) : Model :=
  modelOfT axes goal (icReadings X axes goal contact)
    (fun k hk => Parts.admitsIdle (withCrashBudget X sourceBudget) axes goal h k hk)

/-! ## Admitted runs of the plane -/

/-- No robot crashes. -/
def noCrash {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k} (r : PlaneEventRun axes alg) :
    PlaneEventCrash r where
  crashed := ∅
  crashAt := fun _ => 0
  frozen := fun i hi => absurd hi (Set.notMem_empty i)

/-- **A fair ASYNC_IC run admitted by the source readings**: for every parts, every non-terminating
program, every start and every frames-admissible adversary, the round-robin run without crashes is
admitted with the budget `b` (in particular `sourceBudget`) and is ASYNC_IC. -/
theorem rrRun_admitted (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (hk : 0 < k) (hhalt : alg.NoHalt axes)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (adv : ℕ → (PlaneAlgo.system axes alg).Adv) (hadv : X.framesOkRun axes alg adv)
    (b : PlaneAxes → ℕ → ℕ) (hev : X.scheduler.eventRun = none := by rfl) :
    let r : PlaneEventRun axes alg := rrRun c₀ adv hk
    (withCrashBudget X b).eventAdmitted axes c₀ r (noCrash r) ∧ icPolicy axes k alg r := by
  intro r
  rw [Parts.eventAdmitted_of_none (withCrashBudget X b) hev]
  obtain ⟨hic, hfair⟩ := rrRun_props (alg := PlaneAlgo.algorithm axes alg)
    (paths := PlaneEvents.planePaths axes alg) c₀ adv hk
  exact ⟨⟨rfl, hadv, AtMostFaulty.empty _, fun i _ _ T => hfair i T,
    fun i t ht => absurd ⟨t, ht⟩ (r.not_halts hhalt i)⟩, hic⟩

/-- **The separating execution**: admitted by the ordinary event reading (no crash), and not
ASYNC_IC; so it is admitted by `eventsWith _ _ (anyPolicy _)` and not by
`eventsWith _ _ (icPolicy _)`. -/
theorem sepRun_admitted (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (hk : 2 ≤ k) (hhalt : alg.NoHalt axes)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (adv : ℕ → (PlaneAlgo.system axes alg).Adv) (hadv : X.framesOkRun axes alg adv)
    (hev : X.scheduler.eventRun = none := by rfl) :
    let r : PlaneEventRun axes alg :=
      sepRun c₀ adv ⟨0, by omega⟩ ⟨1, by omega⟩ (by omega : 0 < k)
    X.eventAdmitted axes c₀ r (noCrash r) ∧ anyPolicy axes k alg r ∧ ¬ icPolicy axes k alg r := by
  intro r
  rw [Parts.eventAdmitted_of_none X hev]
  obtain ⟨hfair, hnot⟩ := sepRun_props (alg := PlaneAlgo.algorithm axes alg)
    (paths := PlaneEvents.planePaths axes alg) c₀ adv
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (by omega : 0 < k)
  exact ⟨⟨rfl, hadv, AtMostFaulty.empty _, fun i _ _ T => hfair i T,
    fun i t ht => absurd ⟨t, ht⟩ (r.not_halts hhalt i)⟩, trivial, hnot⟩

theorem sepRun_not_instantCompute {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {alg : Algorithm sys S} {paths : Paths sys} (c₀ : Configuration sys S) (adv : ℕ → sys.Adv)
    {i j : Fin n} (hij : i ≠ j) (hn : 0 < n) :
    ¬ InstantCompute (sepRun (alg := alg) (paths := paths) c₀ adv i j hn) :=
  (sepRun_props c₀ adv hij hn).2

end

end MobilityMatters.Assemble.Plane.InstantComputeSchedule
