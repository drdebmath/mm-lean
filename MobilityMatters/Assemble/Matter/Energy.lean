module

public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Programmable matter: an opt-in energy layer (battery capacity `κ`, transfer cap `α`)

An **opt-in** layer on the amoebot engine for the energy-distribution family, after
Daymude, Richa and Weber, *Bio-inspired energy distribution for programmable matter*
(ICDCN 2021) [Daymude2021Energy].  The engine's `MatterProgram.battery` and
`MatterProgram.harvest` (`Assemble/Matter/Amoebot/Base.lean`) are readings of a particle's state
with no capacity and no cap; this file adds the missing physics and changes nothing in the engine:
neither `MatterProgram` nor `ExecGoal` is altered (contract #1179, coordinator ruling of
8 Dec 2026).

## The model, with the source's definitions

* **Battery and capacity** ([Daymude2021Energy], p. 4, "Particle Anatomy for Energy
  Distribution"): every particle `P` has a battery `P.ebat` of capacity `κ > 0`; a configuration is
  `Bounded` when every battery lies in `[0, κ]`.  Energy is real-valued (Table 1), `EnergyParams`.
* **Transfer cap** (p. 4): a particle transfers at most `α > 0` units of energy per activation, to
  its neighbours (`Legal.out_le_alpha`, `Legal.out_adj`).
* **Sources (roots)** (p. 4, §1.3): only a source harvests energy from the environment; following
  Algorithm 1 (ShareEnergy: harvest, then share, in one activation) and the coordinator's ruling,
  harvest is a separate cap `h ≤ α`, and the source's battery after harvest is at most `κ`.
* **Instance and validity** (§1.3, pp. 4–5): an instance `(P, κ, δ)` is valid if it has at least
  one source and `δ ≤ κ` (`EnergyInstance.sources_nonempty`, `EnergyInstance.demand_le`); the
  demand `δ i a` is the energy particle `i` spends on action `a`; the constant cost of the engine's
  world (`MatterInstance.cost`) is the special case `EnergyInstance.ofMatter`.
* **Activation gated by energy** (p. 5): a particle `P` is *stressed* if `P.ebat < δ(P)`; it
  performs an action only when not stressed, spending the demand (`Legal.use_gate`, `Stressed`).
* **Sequential setting with fairness** (p. 4): one particle is active at a time (a run is a
  sequence of activations, `conf`), and every particle is activated infinitely often (`Fair`).
  An asynchronous round ends when every particle has been activated (`CoversRound`, `RoundsIn`).
* **Time** (p. 5): "no particle is stressed for more than `t` asynchronous rounds" (`SolvesIn`),
  defined here and not linked to `ExecGoal` (the paper's second clause, an enabled action every
  `t` rounds, is not formalised).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| p. 4: battery in `[0, κ]`, cap `α` | `EnergyParams`, `Bounded`, `Legal` | DEFINITION (model) |
| §1.3, pp. 4–5: valid instance | `EnergyInstance` | DEFINITION (model) |
| p. 5: stressed, gate | `Stressed`, `Legal.use_gate` | DEFINITION (model) |
| p. 4: sequential, fair; rounds | `conf`, `LegalRun`, `Fair`, `CoversRound`, `RoundsIn` | DEFINITION |
| p. 5: solves in time `t` (stress clause) | `SolvesIn` | DEFINITION |
| no particle exceeds `κ` | `step_bounded`, `bounded_forever` | PROVED (engine fact) |
| energy balance of an activation | `step_sum` | PROVED (engine fact) |
| counting bridge for Thm 9 (p. 12) | `total_energy_le` | PROVED (engine fact) |
| line, one source, empty batteries | `line_one_source_charges` | PROVED (engine fact) |
| the same, in the time measure | `line_one_source_solves` | PROVED (engine fact) |

`line_one_source_charges`: for every `n ≥ 1`, `κ, α > 0`, on the line `0 – 1 – … – (n-1)` with the
single source `0` and empty batteries, an explicit legal fair run fills every battery to exactly
`κ` within `⌈κ/α⌉ · n · n` activations (packets of size `κ / ⌈κ/α⌉ ≤ α` are pushed along the line,
the farthest particle first) and keeps it full forever.  Theorem 9 of the paper (the `Ω(n/s)`
bound) is NOT STATED here: it belongs to #69; `total_energy_le` is its counting step
(`n κ ≤ Σ batteries ≤ α · #source activations` from empty batteries).
-/

namespace MobilityMatters.Matter.Energy

open Finset

/-- The energy parameters ([Daymude2021Energy], p. 4): the battery capacity `κ > 0` and the
transfer cap `α > 0` per activation, real-valued as in Table 1. -/
structure EnergyParams where
  /-- the battery capacity `κ` -/
  kappa : ℝ
  /-- the transfer cap `α` per activation -/
  alpha : ℝ
  kappa_pos : 0 < kappa
  alpha_pos : 0 < alpha

/-- The integer reading of the parameters (`κ, α ∈ ℕ`) as a special case. -/
def EnergyParams.ofNat (k a : ℕ) (hk : 0 < k) (ha : 0 < a) : EnergyParams where
  kappa := k
  alpha := a
  kappa_pos := by exact_mod_cast hk
  alpha_pos := by exact_mod_cast ha

/-- A **valid instance** of energy distribution on `n` particles ([Daymude2021Energy], §1.3,
pp. 4–5): the parameters, the (symmetric, irreflexive) neighbour relation of the particle system,
a nonempty set of sources (roots), and the demand `δ i a ∈ [0, κ]` of action `a` of particle
`i`. -/
structure EnergyInstance (n : ℕ) where
  params : EnergyParams
  /-- the neighbour relation of the particles (from the lattice adjacency of the configuration) -/
  adj : Fin n → Fin n → Prop
  adj_symm : ∀ i j, adj i j → adj j i
  adj_irrefl : ∀ i, ¬ adj i i
  /-- the sources (roots), which harvest energy from the environment -/
  sources : Finset (Fin n)
  /-- validity (1): at least one source -/
  sources_nonempty : sources.Nonempty
  /-- the demand `δ` of action `a` of particle `i` -/
  demand : Fin n → ℕ → ℝ
  demand_nonneg : ∀ i a, 0 ≤ demand i a
  /-- validity (2): `δ ≤ κ` -/
  demand_le : ∀ i a, demand i a ≤ params.kappa

open MobilityMatters.Assemble.Matter in
/-- The engine's world as an energy instance: its sources and its constant cost
(`MatterInstance.sources`, `MatterInstance.cost`) as the constant demand. -/
def EnergyInstance.ofMatter (w : MatterInstance) (P : EnergyParams)
    (adj : Fin w.n → Fin w.n → Prop) (hs : ∀ i j, adj i j → adj j i) (hi : ∀ i, ¬ adj i i)
    (hsrc : w.sources.Nonempty) (hcost : (w.cost : ℝ) ≤ P.kappa) : EnergyInstance w.n where
  params := P
  adj := adj
  adj_symm := hs
  adj_irrefl := hi
  sources := w.sources
  sources_nonempty := hsrc
  demand := fun _ _ => w.cost
  demand_nonneg := fun _ _ => Nat.cast_nonneg _
  demand_le := fun _ _ => hcost

variable {n : ℕ}

/-- The batteries of the particles. -/
abbrev EnergyConf (n : ℕ) := Fin n → ℝ

/-- No battery is negative or exceeds the capacity `κ`. -/
def Bounded (I : EnergyInstance n) (c : EnergyConf n) : Prop :=
  ∀ i, 0 ≤ c i ∧ c i ≤ I.params.kappa

/-- A particle is **stressed** for action `a` when its battery is below the demand
([Daymude2021Energy], p. 5). -/
def Stressed (I : EnergyInstance n) (c : EnergyConf n) (i : Fin n) (a : ℕ) : Prop :=
  c i < I.demand i a

/-- One **activation** (Algorithm 1): the active particle, the energy it harvests, the energy it
transfers to each particle, and the action it performs, if any. -/
structure Activation (n : ℕ) where
  active : Fin n
  harvest : ℝ
  out : Fin n → ℝ
  use : Option ℕ

/-- The energy the activation spends on its action. -/
def spent (I : EnergyInstance n) (m : Activation n) : ℝ :=
  m.use.elim 0 (I.demand m.active)

/-- A **legal** activation in configuration `c`: harvest in `[0, α]`, only at a source, without
overfilling; transfers nonnegative, to neighbours, at most `α` in total and at most the energy the
particle holds, without overfilling a receiver; an action only when not stressed after sharing. -/
structure Legal (I : EnergyInstance n) (c : EnergyConf n) (m : Activation n) : Prop where
  harvest_nonneg : 0 ≤ m.harvest
  harvest_le : m.harvest ≤ I.params.alpha
  harvest_source : m.active ∉ I.sources → m.harvest = 0
  harvest_room : c m.active + m.harvest ≤ I.params.kappa
  out_nonneg : ∀ j, 0 ≤ m.out j
  out_adj : ∀ j, m.out j ≠ 0 → I.adj m.active j
  out_le_alpha : ∑ j, m.out j ≤ I.params.alpha
  out_le_bat : ∑ j, m.out j ≤ c m.active + m.harvest
  out_room : ∀ j, j ≠ m.active → c j + m.out j ≤ I.params.kappa
  use_gate : ∀ a, m.use = some a → I.demand m.active a ≤ c m.active + m.harvest - ∑ j, m.out j

/-- The configuration after an activation. -/
def step (I : EnergyInstance n) (c : EnergyConf n) (m : Activation n) : EnergyConf n := fun j =>
  c j + m.out j + if j = m.active then m.harvest - ∑ k, m.out k - spent I m else 0

theorem spent_nonneg (I : EnergyInstance n) (m : Activation n) : 0 ≤ spent I m := by
  unfold spent
  cases h : m.use with
  | none => simp
  | some a => simpa using I.demand_nonneg m.active a

theorem Legal.spent_le {I : EnergyInstance n} {c : EnergyConf n} {m : Activation n}
    (L : Legal I c m) : spent I m ≤ c m.active + m.harvest - ∑ j, m.out j := by
  unfold spent
  cases h : m.use with
  | none => simpa using L.out_le_bat
  | some a => simpa using L.use_gate a h

theorem Legal.out_active {I : EnergyInstance n} {c : EnergyConf n} {m : Activation n}
    (L : Legal I c m) : m.out m.active = 0 := by
  by_contra h
  exact I.adj_irrefl _ (L.out_adj _ h)

theorem Legal.sum_out_nonneg {I : EnergyInstance n} {c : EnergyConf n} {m : Activation n}
    (L : Legal I c m) : 0 ≤ ∑ j, m.out j :=
  Finset.sum_nonneg fun j _ => L.out_nonneg j

/-- **No particle exceeds `κ`** (nor goes negative) in one legal activation. -/
theorem step_bounded {I : EnergyInstance n} {c : EnergyConf n} {m : Activation n}
    (hc : Bounded I c) (L : Legal I c m) : Bounded I (step I c m) := by
  intro j
  by_cases hj : j = m.active
  · have h0 := L.out_active
    have hs0 := spent_nonneg I m
    have hs1 := L.spent_le
    have hS := L.sum_out_nonneg
    have hc' := hc m.active
    have hr := L.harvest_room
    have hh := L.harvest_nonneg
    rw [hj] at *
    simp only [step, ite_true, h0]
    constructor <;> linarith
  · simp only [step, hj, ite_false, add_zero]
    exact ⟨add_nonneg (hc j).1 (L.out_nonneg j), L.out_room j hj⟩

/-- The energy balance of an activation: the total grows by the harvest and drops by the
energy spent; transfers conserve it. -/
theorem step_sum (I : EnergyInstance n) (c : EnergyConf n) (m : Activation n) :
    ∑ j, step I c m j = ∑ j, c j + m.harvest - spent I m := by
  simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-! ## Runs -/

/-- The configurations of a run (a sequence of activations) from `c0`. -/
def conf (I : EnergyInstance n) (c0 : EnergyConf n) (r : ℕ → Activation n) : ℕ → EnergyConf n
  | 0 => c0
  | t + 1 => step I (conf I c0 r t) (r t)

/-- Every activation of the run is legal. -/
def LegalRun (I : EnergyInstance n) (c0 : EnergyConf n) (r : ℕ → Activation n) : Prop :=
  ∀ t, Legal I (conf I c0 r t) (r t)

/-- Fairness ([Daymude2021Energy], p. 4): every particle is activated infinitely often. -/
def Fair (r : ℕ → Activation n) : Prop :=
  ∀ i t, ∃ u, t ≤ u ∧ (r u).active = i

/-- Every particle is activated in `[t₁, t₂)`: an asynchronous round fits in the interval. -/
def CoversRound (r : ℕ → Activation n) (t₁ t₂ : ℕ) : Prop :=
  ∀ i, ∃ s, t₁ ≤ s ∧ s < t₂ ∧ (r s).active = i

/-- At least `k` consecutive asynchronous rounds fit in `[t₁, t₂]`. -/
def RoundsIn (r : ℕ → Activation n) : ℕ → ℕ → ℕ → Prop
  | 0, t₁, t₂ => t₁ ≤ t₂
  | k + 1, t₁, t₂ => ∃ m, CoversRound r t₁ m ∧ RoundsIn r k m t₂

/-- The stress clause of "solves in time `T`" ([Daymude2021Energy], p. 5): no particle is
stressed (for the action `next s i` its program asks for at time `s`) throughout an interval that
holds more than `T` asynchronous rounds. -/
def SolvesIn (I : EnergyInstance n) (c0 : EnergyConf n) (r : ℕ → Activation n)
    (next : ℕ → Fin n → ℕ) (T : ℕ) : Prop :=
  ∀ i t₁ t₂, RoundsIn r (T + 1) t₁ t₂ →
    ∃ s, t₁ ≤ s ∧ s ≤ t₂ ∧ ¬ Stressed I (conf I c0 r s) i (next s i)

/-- **No particle ever exceeds `κ`**: a legal run from a bounded configuration stays bounded. -/
theorem bounded_forever {I : EnergyInstance n} {c0 : EnergyConf n} {r : ℕ → Activation n}
    (h0 : Bounded I c0) (hr : LegalRun I c0 r) : ∀ t, Bounded I (conf I c0 r t)
  | 0 => h0
  | t + 1 => step_bounded (bounded_forever h0 hr t) (hr t)

/-- The harvest of a legal activation is at most `α` at a source and `0` elsewhere. -/
theorem Legal.harvest_le_src {I : EnergyInstance n} {c : EnergyConf n} {m : Activation n}
    (L : Legal I c m) :
    m.harvest ≤ I.params.alpha * (if m.active ∈ I.sources then 1 else 0) := by
  by_cases h : m.active ∈ I.sources
  · simp [h, L.harvest_le]
  · simp [h, L.harvest_source h]

/-- **Total energy** (the counting step of Thm 9, p. 12): after `t` activations of a legal run the
total energy is at most the initial total plus `α` per source activation. -/
theorem total_energy_le {I : EnergyInstance n} {c0 : EnergyConf n} {r : ℕ → Activation n}
    (hr : LegalRun I c0 r) : ∀ t, ∑ j, conf I c0 r t j ≤
      ∑ j, c0 j + I.params.alpha * ((Finset.range t).filter fun s => (r s).active ∈ I.sources).card
  | 0 => by simp [conf]
  | t + 1 => by
    have ih := total_energy_le hr t
    have hs := step_sum I (conf I c0 r t) (r t)
    have hh := (hr t).harvest_le_src
    have hsp := spent_nonneg I (r t)
    simp only [conf] at hs ⊢
    rw [hs, Finset.card_filter, Finset.sum_range_succ, ← Finset.card_filter]
    push_cast
    nlinarith

/-! ## Reachability with a step count -/

/-- `ReachIn I k s s'`: `k` legal activations lead from `s` to `s'`. -/
inductive ReachIn (I : EnergyInstance n) : ℕ → EnergyConf n → EnergyConf n → Prop
  | refl (s) : ReachIn I 0 s s
  | step {k s s'} (m : Activation n) : Legal I s m → ReachIn I k (step I s m) s' →
      ReachIn I (k + 1) s s'

theorem ReachIn.trans {I : EnergyInstance n} {k₁ k₂ : ℕ} {s s' s'' : EnergyConf n}
    (h₁ : ReachIn I k₁ s s') (h₂ : ReachIn I k₂ s' s'') : ReachIn I (k₁ + k₂) s s'' := by
  induction h₁ with
  | refl => simpa using h₂
  | step m hm _ ih =>
    rw [Nat.add_right_comm]
    exact ReachIn.step m hm (ih h₂)

/-- The run that performs `a` and then `r`. -/
def prepend (a : Activation n) (r : ℕ → Activation n) : ℕ → Activation n
  | 0 => a
  | t + 1 => r t

theorem conf_prepend (I : EnergyInstance n) (s : EnergyConf n) (a : Activation n)
    (r : ℕ → Activation n) : ∀ t, conf I s (prepend a r) (t + 1) = conf I (step I s a) r t
  | 0 => rfl
  | t + 1 => by
    show step I (conf I s (prepend a r) (t + 1)) (prepend a r (t + 1)) = _
    rw [conf_prepend I s a r t]
    rfl

/-- The idle activation of particle `i`. -/
def idle (i : Fin n) : Activation n := ⟨i, 0, 0, none⟩

theorem step_idle (I : EnergyInstance n) (c : EnergyConf n) (i : Fin n) : step I c (idle i) = c := by
  funext j
  simp [step, idle, spent]

theorem legal_idle {I : EnergyInstance n} {c : EnergyConf n} (hc : Bounded I c) (i : Fin n) :
    Legal I c (idle i) where
  harvest_nonneg := le_rfl
  harvest_le := I.params.alpha_pos.le
  harvest_source := fun _ => rfl
  harvest_room := by simpa [idle] using (hc i).2
  out_nonneg := fun _ => le_rfl
  out_adj := fun _ h => (h rfl).elim
  out_le_alpha := by simpa [idle] using I.params.alpha_pos.le
  out_le_bat := by simpa [idle] using (hc i).1
  out_room := fun j _ => by simpa [idle] using (hc j).2
  use_gate := fun a h => by simp [idle] at h

/-- The idle round-robin run. -/
def idleRun (hn : 0 < n) : ℕ → Activation n := fun t => idle ⟨t % n, Nat.mod_lt _ hn⟩

theorem idleRun_fair (hn : 0 < n) : Fair (idleRun hn) := by
  intro i t
  refine ⟨n * t + i.val, ?_, ?_⟩
  · nlinarith
  · apply Fin.ext
    simp [idleRun, idle, Nat.mod_eq_of_lt i.isLt]

theorem conf_idleRun (I : EnergyInstance n) (hn : 0 < n) (s : EnergyConf n) :
    ∀ t, conf I s (idleRun hn) t = s
  | 0 => rfl
  | t + 1 => by
    show step I (conf I s (idleRun hn) t) (idleRun hn t) = s
    rw [conf_idleRun I hn s t]
    exact step_idle I s _

/-- `k` legal activations to a bounded configuration give a legal fair run that is at that
configuration from activation `k` on. -/
theorem ReachIn.run {I : EnergyInstance n} (hn : 0 < n) {k : ℕ} {s s' : EnergyConf n}
    (h : ReachIn I k s s') (hs' : Bounded I s') :
    ∃ r, LegalRun I s r ∧ Fair r ∧ ∀ t, k ≤ t → conf I s r t = s' := by
  induction h with
  | refl s =>
    exact ⟨idleRun hn, fun t => by rw [conf_idleRun]; exact legal_idle hs' _, idleRun_fair hn,
      fun t _ => conf_idleRun I hn s t⟩
  | @step k s s'' m hm _ ih =>
    obtain ⟨r, hr, hf, ht⟩ := ih hs'
    refine ⟨prepend m r, ?_, ?_, ?_⟩
    · intro t
      cases t with
      | zero => exact hm
      | succ t => rw [conf_prepend]; exact hr t
    · intro i t
      obtain ⟨u, hu, hui⟩ := hf i t
      exact ⟨u + 1, by omega, hui⟩
    · intro t hkt
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      rw [conf_prepend]
      exact ht u (by omega)

/-! ## The line with one source -/

/-- The line `0 – 1 – … – (n-1)`. -/
def lineAdj (n : ℕ) (i j : Fin n) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem bounded_add_single {I : EnergyInstance n} {c : EnergyConf n} (hc : Bounded I c)
    (i : Fin n) {x : ℝ} (hx : 0 ≤ x) (hroom : c i + x ≤ I.params.kappa) :
    Bounded I (c + Pi.single i x) := by
  intro j
  by_cases h : j = i
  · subst h
    simp only [Pi.add_apply, Pi.single_eq_same]
    exact ⟨add_nonneg (hc j).1 hx, hroom⟩
  · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    exact hc j

section Line

variable {I : EnergyInstance n} (hn : 0 < n) (hadj : I.adj = lineAdj n)
  (hsrc : I.sources = {⟨0, hn⟩})

include hadj hsrc in
/-- One packet of `q ≤ α` from the source to particle `p`, in `p + 1` activations, through
particles with room for it. -/
theorem packet {q : ℝ} (hq0 : 0 ≤ q) (hqa : q ≤ I.params.alpha) :
    ∀ (p : ℕ) (hp : p < n) (c : EnergyConf n), Bounded I c →
      (∀ j : Fin n, j.val ≤ p → c j + q ≤ I.params.kappa) →
      ReachIn I (p + 1) c (c + Pi.single ⟨p, hp⟩ q)
  | 0, hp, c, hc, hroom => by
    have h0 : (⟨0, hp⟩ : Fin n) = ⟨0, hn⟩ := rfl
    let a : Activation n := ⟨⟨0, hp⟩, q, 0, none⟩
    have hL : Legal I c a :=
      { harvest_nonneg := hq0
        harvest_le := hqa
        harvest_source := fun h => (h (by rw [hsrc]; exact Finset.mem_singleton_self _)).elim
        harvest_room := hroom ⟨0, hp⟩ le_rfl
        out_nonneg := fun _ => le_rfl
        out_adj := fun _ h => (h rfl).elim
        out_le_alpha := by simpa [a] using I.params.alpha_pos.le
        out_le_bat := by simpa [a] using add_nonneg (hc ⟨0, hp⟩).1 hq0
        out_room := fun j _ => by simpa [a] using (hc j).2
        use_gate := fun _ h => by simp [a] at h }
    have hst : step I c a = c + Pi.single ⟨0, hp⟩ q := by
      funext j
      by_cases hj : j = ⟨0, hp⟩
      · subst hj; simp [step, a, spent]
      · simp [step, a, hj]
    exact ReachIn.step a hL (hst ▸ ReachIn.refl _)
  | p + 1, hp, c, hc, hroom => by
    have hp' : p < n := by omega
    have ih := packet hq0 hqa p hp' c hc fun j hj => hroom j (by omega)
    have hne : (⟨p + 1, hp⟩ : Fin n) ≠ ⟨p, hp'⟩ := by
      intro h; simp [Fin.ext_iff] at h
    set c' := c + Pi.single ⟨p, hp'⟩ q with hc'
    let b : Activation n := ⟨⟨p, hp'⟩, 0, Pi.single ⟨p + 1, hp⟩ q, none⟩
    have hsum : ∑ j, b.out j = q := by simp [b]
    have hcp : c' ⟨p, hp'⟩ = c ⟨p, hp'⟩ + q := by simp [hc']
    have hL : Legal I c' b :=
      { harvest_nonneg := le_rfl
        harvest_le := I.params.alpha_pos.le
        harvest_source := fun _ => rfl
        harvest_room := by
          show c' ⟨p, hp'⟩ + 0 ≤ _
          rw [hcp, add_zero]; exact hroom _ (by simp)
        out_nonneg := fun j => by
          simp only [b, Pi.single_apply]; split_ifs <;> first | exact hq0 | exact le_rfl
        out_adj := fun j h => by
          rw [hadj]
          simp only [b, Pi.single_apply] at h
          split_ifs at h with hj
          · subst hj; left; rfl
          · exact (h rfl).elim
        out_le_alpha := by rw [hsum]; exact hqa
        out_le_bat := by
          rw [hsum]; show q ≤ c' ⟨p, hp'⟩ + 0
          rw [hcp]; linarith [(hc ⟨p, hp'⟩).1]
        out_room := fun j hj => by
          have hj' : j ≠ ⟨p, hp'⟩ := hj
          simp only [b, hc', Pi.add_apply, Pi.single_eq_of_ne hj', add_zero, Pi.single_apply]
          split_ifs with h
          · subst h; exact hroom _ le_rfl
          · rw [add_zero]; exact (hc j).2
        use_gate := fun _ h => by simp [b] at h }
    have hst : step I c' b = c + Pi.single ⟨p + 1, hp⟩ q := by
      funext j
      by_cases hj : j = ⟨p, hp'⟩
      · subst hj
        simp [step, b, spent, hc', Pi.single_apply, hne.symm]
      · simp only [step, hj, ite_false, add_zero, hc', Pi.add_apply, Pi.single_eq_of_ne hj, b]
    exact ih.trans (ReachIn.step b hL (hst ▸ ReachIn.refl _))

include hadj hsrc in
/-- `k` packets of `q ≤ α` onto particle `p`, in `k (p + 1)` activations. -/
theorem fill_many {q : ℝ} (hq0 : 0 ≤ q) (hqa : q ≤ I.params.alpha) (p : ℕ) (hp : p < n) :
    ∀ (k : ℕ) (c : EnergyConf n), Bounded I c →
      (∀ j : Fin n, j.val < p → c j + q ≤ I.params.kappa) →
      c ⟨p, hp⟩ + k * q ≤ I.params.kappa →
      ReachIn I (k * (p + 1)) c (c + Pi.single ⟨p, hp⟩ (k * q))
  | 0, c, _, _, _ => by simpa using ReachIn.refl c
  | k + 1, c, hc, hroom, hcap => by
    have hkq : 0 ≤ (k : ℝ) * q := mul_nonneg (Nat.cast_nonneg k) hq0
    have hcap' : c ⟨p, hp⟩ + q ≤ I.params.kappa := by push_cast at hcap; linarith
    have h1 := packet hn hadj hsrc hq0 hqa p hp c hc fun j hj => by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact hroom j h
      · have : j = ⟨p, hp⟩ := Fin.ext h
        subst this; exact hcap'
    have hc1 := bounded_add_single hc ⟨p, hp⟩ hq0 hcap'
    have h2 := fill_many hq0 hqa p hp k (c + Pi.single ⟨p, hp⟩ q) hc1
      (fun j hj => by
        have hne : j ≠ ⟨p, hp⟩ := by intro h; subst h; simp at hj
        simpa [Pi.single_eq_of_ne hne] using hroom j hj)
      (by simp; push_cast at hcap; linarith)
    have heq : c + Pi.single ⟨p, hp⟩ q + Pi.single ⟨p, hp⟩ ((k : ℝ) * q) =
        c + Pi.single ⟨p, hp⟩ (((k + 1 : ℕ) : ℝ) * q) := by
      funext j
      by_cases hj : j = ⟨p, hp⟩
      · subst hj; simp; ring
      · simp [Pi.single_eq_of_ne hj]
    rw [show (k + 1) * (p + 1) = (p + 1) + k * (p + 1) by ring, ← heq]
    exact h1.trans h2

/-- The configuration with the last `k` particles full and the others empty. -/
def lastFull (κ : ℝ) (k : ℕ) : EnergyConf n := fun j => if n ≤ j.val + k then κ else 0

include hadj hsrc in
/-- From empty batteries, all `n` batteries full within `⌈κ/α⌉ · n · n` activations. -/
theorem fill_all : ∃ K, K ≤ ⌈I.params.kappa / I.params.alpha⌉₊ * n * n ∧
    ReachIn I K (fun _ => 0) (fun _ => I.params.kappa) := by
  set κ := I.params.kappa with hκ
  set α := I.params.alpha with hα
  have hκ0 : 0 < κ := I.params.kappa_pos
  have hα0 : 0 < α := I.params.alpha_pos
  set m := ⌈κ / α⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    rw [hm]; exact (Nat.ceil_pos.mpr (div_pos hκ0 hα0)).ne')
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmR0 : (m : ℝ) ≠ 0 := by positivity
  set q := κ / m with hq
  have hq0 : 0 ≤ q := div_nonneg hκ0.le (by positivity)
  have hmq : (m : ℝ) * q = κ := by rw [hq]; field_simp
  have hqk : q ≤ κ := by rw [hq]; exact div_le_self hκ0.le hmR
  have hqa : q ≤ α := by
    rw [hq, div_le_iff₀ (by positivity)]
    have := Nat.le_ceil (κ / α)
    rw [← hm, div_le_iff₀ hα0] at this
    linarith
  have hstage : ∀ k, k ≤ n → ∃ K, K ≤ m * n * k ∧
      ReachIn I K (lastFull κ 0) (lastFull κ k) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, le_refl _, ReachIn.refl _⟩
    | succ k ih =>
      intro hk
      obtain ⟨K, hK, hR⟩ := ih (by omega)
      have hp : n - 1 - k < n := by omega
      have hb : Bounded I (lastFull κ k) := fun j => by
        unfold lastFull; split_ifs <;> constructor <;> linarith
      have hstep := fill_many hn hadj hsrc hq0 hqa (n - 1 - k) hp m (lastFull κ k) hb
        (fun j hj => by
          have : ¬ n ≤ j.val + k := by omega
          simp only [lastFull, this, ite_false, zero_add]; exact hqk)
        (by
          have : ¬ n ≤ (n - 1 - k) + k := by omega
          simp only [lastFull, this, ite_false, zero_add, hmq]; exact le_rfl)
      have heq : lastFull κ k + Pi.single ⟨n - 1 - k, hp⟩ ((m : ℝ) * q) = lastFull κ (k + 1) := by
        funext j
        rw [hmq]
        by_cases hj : j = ⟨n - 1 - k, hp⟩
        · subst hj
          have h1 : ¬ n ≤ (n - 1 - k) + k := by omega
          have h2 : n ≤ (n - 1 - k) + (k + 1) := by omega
          simp [lastFull, h1, h2]
        · have hj' : j.val ≠ n - 1 - k := fun h => hj (Fin.ext h)
          have hiff : (n ≤ j.val + k) ↔ (n ≤ j.val + (k + 1)) := by omega
          simp only [lastFull, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
          by_cases h : n ≤ j.val + k
          · simp [h, hiff.mp h]
          · have h' : ¬ n ≤ j.val + (k + 1) := fun h' => h (hiff.mpr h')
            simp [h, h']
      rw [heq] at hstep
      refine ⟨K + m * (n - 1 - k + 1), ?_, hR.trans hstep⟩
      have : m * (n - 1 - k + 1) ≤ m * n := Nat.mul_le_mul_left _ (by omega)
      calc K + m * (n - 1 - k + 1) ≤ m * n * k + m * n := by omega
        _ = m * n * (k + 1) := by ring
  obtain ⟨K, hK, hR⟩ := hstage n le_rfl
  have h0 : lastFull κ 0 = (fun _ : Fin n => (0 : ℝ)) := by
    funext j; simp [lastFull, j.isLt]
  have hn' : lastFull κ n = (fun _ : Fin n => κ) := by
    funext j; simp [lastFull]
  rw [h0, hn'] at hR
  exact ⟨K, hK, hR⟩

include hadj hsrc in
/-- **Sanity fact (acceptance of #1179).** On the line `0 – 1 – … – (n-1)` (`n ≥ 1`) with the single
source `0` and empty batteries, for every `κ, α > 0`, there is a legal fair run in which every
particle is charged to exactly `κ` from activation `⌈κ/α⌉ · n · n` on. -/
theorem line_one_source_charges :
    ∃ r : ℕ → Activation n, LegalRun I (fun _ => 0) r ∧ Fair r ∧
      ∀ t, ⌈I.params.kappa / I.params.alpha⌉₊ * n * n ≤ t →
        ∀ i, conf I (fun _ => 0) r t i = I.params.kappa := by
  obtain ⟨K, hK, hR⟩ := fill_all hn hadj hsrc
  obtain ⟨r, hr, hf, ht⟩ := hR.run hn (fun _ => ⟨I.params.kappa_pos.le, le_rfl⟩)
  exact ⟨r, hr, hf, fun t htT i => by rw [ht t (by omega)]⟩

end Line

/-- With `n ≥ 1` particles, `k` asynchronous rounds take at least `k` activations. -/
theorem RoundsIn.le {r : ℕ → Activation n} (hn : 0 < n) :
    ∀ k t₁ t₂, RoundsIn r k t₁ t₂ → t₁ + k ≤ t₂
  | 0, _, _, h => by simpa [RoundsIn] using h
  | k + 1, t₁, t₂, ⟨m, hc, h⟩ => by
    obtain ⟨s, h1, h2, _⟩ := hc ⟨0, hn⟩
    have := RoundsIn.le hn k m t₂ h
    omega

/-- **Sanity fact, in the time measure.** On the line with one source and empty batteries, the
run of `line_one_source_charges` solves the instance (stress clause) in `⌈κ/α⌉ · n · n` rounds,
whatever actions the particles ask for. -/
theorem line_one_source_solves {I : EnergyInstance n} (hn : 0 < n) (hadj : I.adj = lineAdj n)
    (hsrc : I.sources = {⟨0, hn⟩}) :
    ∃ r : ℕ → Activation n, LegalRun I (fun _ => 0) r ∧ Fair r ∧
      ∀ next, SolvesIn I (fun _ => 0) r next (⌈I.params.kappa / I.params.alpha⌉₊ * n * n) := by
  obtain ⟨r, hr, hf, ht⟩ := line_one_source_charges hn hadj hsrc
  refine ⟨r, hr, hf, fun next i t₁ t₂ h => ⟨t₂, ?_, le_rfl, ?_⟩⟩
  · have := RoundsIn.le hn _ _ _ h; omega
  · have := RoundsIn.le hn _ _ _ h
    unfold Stressed
    rw [ht t₂ (by omega) i]
    exact not_lt.mpr (I.demand_le i _)

end MobilityMatters.Matter.Energy
