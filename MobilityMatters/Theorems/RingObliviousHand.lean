module

public import MobilityMatters.Theorems.RingOblivious.Core

@[expose] public section

/-!
# Three oblivious robots cannot explore a ring perpetually: the proof by hand, in Lean

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own myopic model
(visibility one, SSYNC), with no bridge to a generated model.  Record: the open question
`exploration-luminous/ring-async-perpetual/open/content-ceb41befa84478a0d4fac2a0dd5125b3f0e6e4205e65443fd651d865b3ced37c`
(`open_ring_async_perpetual_exploration_luminous_0`: can three oblivious robots with `φ = 1` explore a
ring perpetually under SSYNC or ASYNC?), answered "no" in this model.  Users:
`Survey/ExplorationLuminous/Proofs/Library.lean` and `Survey/ObliviousExploration/Proofs.lean`
(`no_perpetual_exploration`; the latter keeps the full-visibility rows of [Blin2010Exclusive] and
[Berard2016Formal] STATED ONLY), `Formalization/Proved.lean`, `Formalization/ObligationsRing.lean`.
Reachable (root import).

This file is the **canonical formalization of the myopic SSYNC obstruction** from
`proof/human-proof.md`. The constructive endpoint is `exists_fair_execution_missing_node`;
`no_perpetual_exploration` is its goal-facing corollary. It uses the model and realization
lemmas of `RingOblivious/Core.lean` (`Algo`, `Config`, `Step`, `Execution`, `ExploresPerpetually`),
and does not import or invoke the certificates: every case below is a round-by-round argument
written out as in the proof by hand. The older `n ≥ 10` certificate proof is an alternative derivation,
not another independent result or a same-type alias.

This is not the full-visibility model of the Blin/Bérard source protocols, and is not a
refutation of their exclusive-perpetual claims. See `docs/canonical-formalization-plan.md`.

**Theorem** (`no_perpetual_exploration`). On every ring of at least **seven** nodes, for every
algorithm and every starting configuration of three oblivious robots with visibility one, the
SSYNC adversary has a fair execution that never visits some node. In fact it keeps the robots
on at most six nodes (`six_any`).

## How the proof is organised

* `Trapped A c S`: a fair execution from `c` that never leaves the nodes of `S`. It is built from
  a few rounds (`Trapped.cons`) followed by a list of rounds that comes back to where it started
  and activates every robot (`Trapped.cycle`); `Trapped.frozen` is a cycle of one round in which
  nobody moves.
* `step_of`: a round is legal if each activated robot's move is one its decision allows. The
  decision on a view is `code A o a b` (robots on my node, on the emptier and on the fuller
  neighbour): `0` stay, `1` towards the emptier side or "move" if both sides look the same, `2`
  towards the fuller side. The adversary picks the robot's orientation (`realize`).
* Positions are written `sm x k` (the node `k` steps from `x`) and `fr x w k` (`k` steps from the
  third robot's node `x + w`). On a ring of at least seven nodes two such positions are equal
  exactly when the numbers say so (`sm_inj`, `fr_inj`, `sm_fr`), so the tactic `rnd` can check a
  round by counting the robots each activated robot sees.

## The lemmas of the proof by hand

| proof by hand | Lean | shape |
| --- | --- | --- |
| Lemma 1 | `trapped_iso` | I: no two robots on the same or neighbouring nodes |
| Lemma 2 | `trapped_pair` | P: a pair and a third robot apart |
| Lemma 3 | `trapped_tower2` | T2: a tower and a third robot apart |
| Lemma 4 | `trapped_tower21` | T21: a tower and a third robot next to it |
| Lemma 5 | `six_line` | L: three robots in a row |
| Lemma 6 | `six_tower3` | T3: all three robots on one node |
| §3 (shapes) | `six_any`, `case_tower`, `case_adj` | every configuration has one of the six shapes |
| robots are anonymous | `six_perm` | renaming the robots changes nothing |
-/

namespace MobilityMatters.Theorems.RingOblivious.Hand

-- The tactics below use one simp set for every case; not every case needs every lemma.
set_option linter.unusedSimpArgs false

open MobilityMatters.Theorems.RingOblivious

variable {n : ℕ}

/-! ## Trapping the robots -/

/-- There is a fair execution from `c` in which the robots never leave the nodes of `S`. -/
def Trapped (A : Algo) (c : Config n) (S : Finset (ZMod n)) : Prop :=
  ∃ e : Execution A c, ∀ t i, e.conf t i ∈ S

lemma Trapped.mono {A : Algo} {c : Config n} {S S' : Finset (ZMod n)} (h : Trapped A c S)
    (hS : S ⊆ S') : Trapped A c S' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun t i => hS (he t i)⟩

/-- One round before a trapped configuration. -/
lemma Trapped.cons {A : Algo} {c c' : Config n} {T : Finset (Fin 3)} {S : Finset (ZMod n)}
    (hs : Step A c T c') (hc : ∀ i, c i ∈ S) (h : Trapped A c' S) : Trapped A c S := by
  obtain ⟨e, he⟩ := h
  refine ⟨{ conf := fun t => if t = 0 then c else e.conf (t - 1)
            act := fun t => if t = 0 then T else e.act (t - 1)
            start := by simp
            step := fun t => ?_
            fair := fun i t => ?_ }, fun t i => ?_⟩
  · rcases t with _ | t
    · simpa [e.start] using hs
    · simpa using e.step t
  · obtain ⟨t', ht', hi⟩ := e.fair i t
    exact ⟨t' + 1, by omega, by simpa using hi⟩
  · rcases t with _ | t
    · simpa using hc i
    · simpa using he t i

/-- A list of rounds, each given by the robots it activates and the configuration after it,
leading from `c` to `c'`. -/
def Chain (A : Algo) : Config n → List (Finset (Fin 3) × Config n) → Config n → Prop
  | c, [], c' => c = c'
  | c, (T, d) :: L, c' => Step A c T d ∧ Chain A d L c'

/-- The configuration after `k` rounds of the list. -/
def cfgAt : Config n → List (Finset (Fin 3) × Config n) → ℕ → Config n
  | c, _, 0 => c
  | c, [], _ + 1 => c
  | _, (_, d) :: L, k + 1 => cfgAt d L k

/-- The robots activated in round `k` of the list. -/
def actAt : List (Finset (Fin 3) × Config n) → ℕ → Finset (Fin 3)
  | [], _ => ∅
  | (T, _) :: _, 0 => T
  | _ :: L, k + 1 => actAt L k

lemma chain_at {A : Algo} : ∀ {c c' : Config n} {L : List (Finset (Fin 3) × Config n)},
    Chain A c L c' → (∀ k < L.length, Step A (cfgAt c L k) (actAt L k) (cfgAt c L (k + 1))) ∧
      cfgAt c L L.length = c'
  | c, c', [], h => ⟨fun k hk => absurd hk (by simp), h⟩
  | c, c', (T, d) :: L, h => by
    obtain ⟨hs, hL⟩ := h
    obtain ⟨ih1, ih2⟩ := chain_at hL
    refine ⟨fun k hk => ?_, ih2⟩
    rcases k with _ | k
    · rcases L with _ | ⟨q, L⟩ <;> exact hs
    · exact ih1 k (by simpa using hk)

@[simp] lemma cfgAt_zero (c : Config n) (L : List (Finset (Fin 3) × Config n)) :
    cfgAt c L 0 = c := by
  cases L <;> rfl

lemma actAt_of_mem : ∀ {L : List (Finset (Fin 3) × Config n)} {q}, q ∈ L →
    ∃ k < L.length, actAt L k = q.1
  | [], _, h => absurd h (by simp)
  | (T, d) :: L, q, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨k, hk, hq⟩ := actAt_of_mem h
      exact ⟨k + 1, by simpa using hk, hq⟩

lemma cfgAt_mem {S : Finset (ZMod n)} : ∀ {c : Config n} {L : List (Finset (Fin 3) × Config n)},
    (∀ i, c i ∈ S) → (∀ q ∈ L, ∀ i, q.2 i ∈ S) → ∀ k i, cfgAt c L k i ∈ S
  | c, L, hc, _, 0, i => by cases L <;> exact hc i
  | c, [], hc, _, _ + 1, i => hc i
  | c, (T, d) :: L, _, hL, k + 1, i =>
    cfgAt_mem (fun j => hL (T, d) (by simp) j) (fun q hq => hL q (by simp [hq])) k i

lemma succ_mod {m t : ℕ} (hm : 0 < m) :
    (t + 1) % m = if t % m + 1 < m then t % m + 1 else 0 := by
  have hr := Nat.mod_lt t hm
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show t % m + 1 = m by omega, Nat.mod_self]
  · have : m = 1 := by omega
    subst this
    simp [Nat.mod_one]

/-- A list of rounds that returns to its start and activates every robot can be repeated
forever: a fair execution. -/
lemma Trapped.cycle {A : Algo} {c : Config n} {L : List (Finset (Fin 3) × Config n)}
    {S : Finset (ZMod n)} (h : Chain A c L c) (hne : L ≠ []) (hcov : ∀ i, ∃ q ∈ L, i ∈ q.1)
    (hc : ∀ i, c i ∈ S) (hS' : L.Forall fun q => ∀ i, q.2 i ∈ S) : Trapped A c S := by
  have hS : ∀ q ∈ L, ∀ i, q.2 i ∈ S := List.forall_iff_forall_mem.mp hS'
  obtain ⟨hsteps, hlast⟩ := chain_at h
  set m := L.length with hm
  have hm0 : 0 < m := List.length_pos_iff.mpr hne
  refine ⟨{ conf := fun t => cfgAt c L (t % m)
            act := fun t => actAt L (t % m)
            start := by simp
            step := fun t => ?_
            fair := fun i T0 => ?_ }, fun t i => cfgAt_mem hc hS _ i⟩
  · have := hsteps (t % m) (Nat.mod_lt t hm0)
    rw [succ_mod hm0]
    split
    · exact this
    · rw [cfgAt_zero]
      rwa [show t % m + 1 = m by have := Nat.mod_lt t hm0; omega, hlast] at this
  · obtain ⟨q, hq, hi⟩ := hcov i
    obtain ⟨k, hk, hkq⟩ := actAt_of_mem hq
    refine ⟨m * T0 + k, ?_, ?_⟩
    · have : T0 ≤ m * T0 := Nat.le_mul_of_pos_left T0 hm0
      omega
    · show i ∈ actAt L ((m * T0 + k) % m)
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, hkq]
      exact hi

lemma chain_nil {A : Algo} {c : Config n} : Chain A c [] c := rfl

lemma chain_cons {A : Algo} {c d c' : Config n} {T : Finset (Fin 3)}
    {L : List (Finset (Fin 3) × Config n)} (hs : Step A c T d) (h : Chain A d L c') :
    Chain A c ((T, d) :: L) c' := ⟨hs, h⟩

/-- If every robot stays put, activating all of them forever is fair. -/
lemma Trapped.frozen {A : Algo} {c : Config n} {S : Finset (ZMod n)} (h : Step A c Finset.univ c)
    (hc : ∀ i, c i ∈ S) : Trapped A c S :=
  Trapped.cycle (L := [(Finset.univ, c)]) ⟨h, rfl⟩ (by simp)
    (fun i => ⟨(Finset.univ, c), by simp, by simp⟩) hc (by simpa using hc)

/-! ## Rounds -/

/-- May robot `i` move by `e` in configuration `c`? The algorithm's decision on the robot's view,
read with the emptier neighbour first, as in `RingOblivious.code`. -/
def ok (A : Algo) (c : Config n) (i : Fin 3) (e : ℤ) : Bool :=
  allowed (code A (cnt c (c i)) (min (cnt c (c i - 1)) (cnt c (c i + 1)))
    (max (cnt c (c i - 1)) (cnt c (c i + 1)))) (cnt c (c i - 1)) (cnt c (c i + 1)) e

/-- A round in which the robots of `S` move by `E` and the others stay. -/
lemma step_of {A : Algo} {c c' : Config n} (S : Finset (Fin 3)) (E : Fin 3 → ℤ)
    (hS : S.Nonempty) (hc : ∀ i, c' i = c i + ((E i : ℤ) : ZMod n))
    (h : ∀ i, (i ∈ S → ok A c i (E i) = true) ∧ (i ∉ S → E i = 0)) : Step A c S c' := by
  refine ⟨hS, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain ⟨d, hd, hx⟩ := realize A (cnt c) (c i) (E i) ((h i).1 hi)
    exact ⟨d, hd, by rw [hc, hx]; rfl⟩
  · rw [hc, (h i).2 hi]
    simp

/-! ## Nodes near a node -/

/-- The integer `m` as a node offset. -/
def cz (m : ℤ) : ZMod n := m

/-- The node `k` steps from `x`. -/
def sm (x : ZMod n) (k : ℤ) : ZMod n := x + (k : ZMod n)

/-- The node `k` steps from `x + w`, where the offset `w` may be large. -/
def fr (x w : ZMod n) (k : ℤ) : ZMod n := x + w + (k : ZMod n)

@[simp] lemma sm_add_one (x : ZMod n) (k : ℤ) : sm x k + 1 = sm x (k + 1) := by
  simp [sm]; ring
@[simp] lemma sm_sub_one (x : ZMod n) (k : ℤ) : sm x k - 1 = sm x (k - 1) := by
  simp [sm]; ring
@[simp] lemma fr_add_one (x w : ZMod n) (k : ℤ) : fr x w k + 1 = fr x w (k + 1) := by
  simp [fr]; ring
@[simp] lemma fr_sub_one (x w : ZMod n) (k : ℤ) : fr x w k - 1 = fr x w (k - 1) := by
  simp [fr]; ring
@[simp] lemma sm_add_cast (x : ZMod n) (k e : ℤ) : sm x k + ((e : ℤ) : ZMod n) = sm x (k + e) := by
  simp [sm]; ring
@[simp] lemma fr_add_cast (x w : ZMod n) (k e : ℤ) :
    fr x w k + ((e : ℤ) : ZMod n) = fr x w (k + e) := by
  simp [fr]; ring
@[simp] lemma sm_sm (x : ZMod n) (a b : ℤ) : sm (sm x a) b = sm x (a + b) := by
  simp [sm]; ring
@[simp] lemma fr_cz (x : ZMod n) (m k : ℤ) : fr x (cz m) k = sm x (m + k) := by
  simp [fr, sm, cz]; ring

@[simp] lemma sm_add_neg_one (x : ZMod n) (k : ℤ) : sm x k + -1 = sm x (k - 1) := by
  simp [sm]; ring
@[simp] lemma fr_add_neg_one (x w : ZMod n) (k : ℤ) : fr x w k + -1 = fr x w (k - 1) := by
  simp [fr]; ring

lemma sm_fr {x w : ZMod n} {a b : ℤ} : sm x a = fr x w b ↔ w = cz (a - b) := by
  unfold sm fr cz
  push_cast
  constructor <;> intro h <;> linear_combination -h

lemma fr_sm {x w : ZMod n} {a b : ℤ} : fr x w b = sm x a ↔ w = cz (a - b) := by
  rw [eq_comm]; exact sm_fr

section
variable [hn : Fact (7 ≤ n)]

lemma small_eq_zero {a : ℤ} (h : |a| ≤ 6) : (a : ZMod n) = 0 ↔ a = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hd
    exact Int.eq_zero_of_abs_lt_dvd hd (by have := hn.out; omega)
  · rintro rfl
    simp

lemma sm_inj {x : ZMod n} {a b : ℤ} (h : |a - b| ≤ 6) : sm x a = sm x b ↔ a = b := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := a)]
  unfold sm
  rw [show x + (a : ZMod n) - (x + b) = ((a - b : ℤ) : ZMod n) by push_cast; ring]
  exact small_eq_zero h

lemma fr_inj {x w : ZMod n} {a b : ℤ} (h : |a - b| ≤ 6) : fr x w a = fr x w b ↔ a = b := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := a)]
  unfold fr
  rw [show x + w + (a : ZMod n) - (x + w + b) = ((a - b : ℤ) : ZMod n) by push_cast; ring]
  exact small_eq_zero h

lemma cz_inj {a b : ℤ} (h : |a - b| ≤ 6) : (cz a : ZMod n) = cz b ↔ a = b := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := a)]
  unfold cz
  rw [← Int.cast_sub]
  exact small_eq_zero h

lemma add_ne_self (x : ZMod n) : x + 1 ≠ x := by
  intro h
  have : ((1 : ℤ) : ZMod n) = 0 := by push_cast; linear_combination h
  exact absurd ((small_eq_zero (by norm_num)).mp this) (by norm_num)

lemma sub_ne_self (x : ZMod n) : x - 1 ≠ x := by
  intro h
  have : ((1 : ℤ) : ZMod n) = 0 := by push_cast; linear_combination -h
  exact absurd ((small_eq_zero (by norm_num)).mp this) (by norm_num)

/-! ## Tactics for concrete rounds

On the configurations of the proof, the positions are written `sm x k` or `fr x w k` with small
`k`, and every question "is this robot on that node?" is decided by `sm_inj`, `fr_inj`, `sm_fr`
and `fr_sm`, using what is assumed about the offset `w`. -/

/-- A round in which the robots of the round's set move by `E`: check every robot's view. -/
syntax "rnd " term : tactic
macro_rules
  | `(tactic| rnd $E) => `(tactic| (
      refine step_of _ $E (by simp) (fun i => by fin_cases i <;> simp [*]) (fun i => ?_)
      fin_cases i <;>
        simp (disch := norm_num) [ok, cnt_eq, sm_inj, fr_inj, sm_fr, fr_sm, cz_inj, allowed, *]))

/-- Every robot of a concrete configuration is on a node of a concrete set. -/
macro "mem1" : tactic => `(tactic| (
    intro i; fin_cases i <;>
      simp (disch := norm_num) [Finset.mem_insert, Finset.mem_singleton, sm_inj, fr_inj, sm_fr,
        fr_sm, cz_inj, *]))

/-- Every configuration of a list of rounds is inside a concrete set. -/
macro "mems" : tactic => `(tactic| (
    simp only [List.Forall, and_true]
    (repeat' constructor) <;> intro i <;> fin_cases i <;>
      simp (disch := norm_num) [Finset.mem_insert, Finset.mem_singleton, sm_inj, fr_inj, sm_fr,
        fr_sm, cz_inj, *]))

/-- Every robot is activated in some round of a list. -/
macro "cov" : tactic => `(tactic| (intro i; fin_cases i <;> simp))

/-- A concrete configuration has shape I. -/
macro "iso" : tactic => `(tactic| (
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp (disch := norm_num) [sm_inj, fr_inj, sm_fr, fr_sm, cz_inj, *] at hij ⊢))

/-- A concrete set is inside another. -/
macro "sub" : tactic => `(tactic| (
    simp (disch := norm_num) [Finset.insert_subset_iff, Finset.mem_insert, Finset.mem_singleton,
      sm_inj, fr_inj, sm_fr, fr_sm, cz_inj, *]))

/-! ## The seven decisions -/

lemma code_le (A : Algo) (o a b : ℕ) : code A o a b ≤ 2 := by
  unfold code; split <;> [simp; simp; split <;> simp]

lemma code_sym (A : Algo) (o a : ℕ) : code A o a a ≤ 1 := by
  unfold code; split <;> simp

/-- An asymmetric view: stay (`0`), towards the emptier side (`1`, "A"), towards the fuller (`2`, "B"). -/
lemma three (A : Algo) (o a b : ℕ) : code A o a b = 0 ∨ code A o a b = 1 ∨ code A o a b = 2 := by
  have := code_le A o a b; omega

/-- A symmetric view: stay (`0`) or move (`1`, "M"). -/
lemma two (A : Algo) (o a : ℕ) : code A o a a = 0 ∨ code A o a a = 1 := by
  have := code_sym A o a; omega

/-! ## Lemma 1: shape I -/

/-- Shape I: no two robots on the same node or on neighbouring nodes. -/
def Iso (c : Config n) : Prop := ∀ i j, i ≠ j → c j ≠ c i ∧ c j ≠ c i + 1 ∧ c j ≠ c i - 1

lemma iso_cnt {c : Config n} (h : Iso c) (i : Fin 3) :
    cnt c (c i) = 1 ∧ cnt c (c i - 1) = 0 ∧ cnt c (c i + 1) = 0 := by
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h10 := h 1 0 (by decide)
  have h12 := h 1 2 (by decide); have h20 := h 2 0 (by decide); have h21 := h 2 1 (by decide)
  have a := fun i => add_ne_self (c i); have b := fun i => sub_ne_self (c i)
  simp only [cnt_eq]
  fin_cases i <;> simp [h01, h02, h10, h12, h20, h21, (a _).symm, (b _).symm]

omit hn in
lemma iso_add {c : Config n} (h : Iso c) (e : ZMod n) : Iso fun i => c i + e := by
  intro i j hij
  obtain ⟨h1, h2, h3⟩ := h i j hij
  refine ⟨fun h' => h1 ?_, fun h' => h2 ?_, fun h' => h3 ?_⟩ <;> linear_combination h'

/-- **Lemma 1.** If no two robots are on the same or neighbouring nodes, either nothing moves
(the decision on `1·0·0` is stay) or the adversary moves everyone one step the same way and back.
-/
theorem trapped_iso {A : Algo} {c : Config n} (h : Iso c) (E : ℤ) (hE : E = 1 ∨ E = -1) :
    Trapped A c {c 0, c 1, c 2, c 0 + E, c 1 + E, c 2 + E} := by
  have hc : ∀ i, c i ∈ ({c 0, c 1, c 2, c 0 + E, c 1 + E, c 2 + E} : Finset (ZMod n)) := by
    intro i; fin_cases i <;> simp
  rcases two A 1 0 with hs | hs
  · refine Trapped.frozen (step_of _ (fun _ => 0) (by simp) (fun i => by simp)
      (fun i => ⟨fun _ => ?_, fun _ => rfl⟩)) hc
    obtain ⟨h1, h2, h3⟩ := iso_cnt h i
    simp [ok, h1, h2, h3, hs, allowed]
  · have h' : Iso (fun i => c i + (E : ZMod n)) := iso_add h _
    refine Trapped.cycle (L := [(Finset.univ, fun i => c i + (E : ZMod n)), (Finset.univ, c)])
      (chain_cons ?_ (chain_cons ?_ chain_nil)) (by simp)
      (fun i => ⟨(Finset.univ, c), by simp, by simp⟩) hc ?_
    · refine step_of _ (fun _ => E) (by simp) (fun i => rfl)
        (fun i => ⟨fun _ => ?_, fun hi => absurd (Finset.mem_univ i) hi⟩)
      obtain ⟨h1, h2, h3⟩ := iso_cnt h i
      rcases hE with rfl | rfl <;> simp [ok, h1, h2, h3, hs, allowed]
    · refine step_of _ (fun _ => -E) (by simp) (fun i => by push_cast; ring)
        (fun i => ⟨fun _ => ?_, fun hi => absurd (Finset.mem_univ i) hi⟩)
      obtain ⟨h1, h2, h3⟩ := iso_cnt h' i
      rcases hE with rfl | rfl <;> simp_all [ok, allowed]
    · simp only [List.Forall]
      refine ⟨fun i => ?_, hc⟩
      fin_cases i <;> simp

/-! ## Lemma 2: shape P -/

/-- The neighbour `z'` of the third robot used in Lemma 2: away from the pair. -/
def zo (w : ZMod n) : ℤ := if w = cz (-2) then -1 else 1

/-- The six nodes of Lemma 2: `x - 1, …, x + 2`, the third robot's node `z = x + w`, and `z'`. -/
def Penv (x w : ZMod n) : Finset (ZMod n) :=
  {sm x (-1), sm x 0, sm x 1, sm x 2, fr x w 0, fr x w (zo w)}

/-- **Lemma 2.** A pair on `x, x + 1` and a third robot on `z = x + w`, at distance at least two. -/
theorem trapped_pair (A : Algo) (x w : ZMod n) (h1 : w ≠ cz (-1)) (h0 : w ≠ cz 0)
    (h1' : w ≠ cz 1) (h2 : w ≠ cz 2) :
    Trapped A ![sm x 0, sm x 1, fr x w 0] (Penv x w) := by
  unfold Penv zo
  rcases three A 1 0 1 with hp | hp | hp
  · -- p = S: the pair stays; the third robot stays or bounces to z'
    rcases two A 1 0 with hs | hs
    · exact Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)
    · by_cases hm : w = cz (-2)
      · subst hm
        exact Trapped.cycle (L := [(Finset.univ, ![sm x 0, sm x 1, fr x (cz (-2)) (-1)]),
            (Finset.univ, ![sm x 0, sm x 1, fr x (cz (-2)) 0])])
          (chain_cons (by rnd ![0, 0, -1]) (chain_cons (by rnd ![0, 0, 1]) chain_nil))
          (by simp) (by cov) (by mem1) (by mems)
      · exact Trapped.cycle (L := [(Finset.univ, ![sm x 0, sm x 1, fr x w 1]),
            (Finset.univ, ![sm x 0, sm x 1, fr x w 0])])
          (chain_cons (by rnd ![0, 0, 1]) (chain_cons (by rnd ![0, 0, -1]) chain_nil))
          (by simp) (by cov) (by mem1) (by mems)
  · -- p = A: one robot of the pair steps away, giving shape I
    by_cases hm : w = cz (-2)
    · subst hm
      refine Trapped.cons (c' := ![sm x 0, sm x 2, fr x (cz (-2)) 0]) (T := {1})
        (by rnd ![0, 1, 0]) (by mem1) ((trapped_iso ?_ (-1) (by norm_num)).mono (by sub))
      iso
    · refine Trapped.cons (c' := ![sm x (-1), sm x 1, fr x w 0]) (T := {0})
        (by rnd ![-1, 0, 0]) (by mem1) ((trapped_iso ?_ 1 (by norm_num)).mono (by sub))
      iso
  · -- p = B: the pair swaps in every round; the third robot stays or bounces to z'
    rcases two A 1 0 with hs | hs
    · exact Trapped.cycle (L := [(Finset.univ, ![sm x 1, sm x 0, fr x w 0]),
          (Finset.univ, ![sm x 0, sm x 1, fr x w 0])])
        (chain_cons (by rnd ![1, -1, 0]) (chain_cons (by rnd ![-1, 1, 0]) chain_nil))
        (by simp) (by cov) (by mem1) (by mems)
    · by_cases hm : w = cz (-2)
      · subst hm
        exact Trapped.cycle (L := [(Finset.univ, ![sm x 1, sm x 0, fr x (cz (-2)) (-1)]),
            (Finset.univ, ![sm x 0, sm x 1, fr x (cz (-2)) 0])])
          (chain_cons (by rnd ![1, -1, -1]) (chain_cons (by rnd ![-1, 1, 1]) chain_nil))
          (by simp) (by cov) (by mem1) (by mems)
      · exact Trapped.cycle (L := [(Finset.univ, ![sm x 1, sm x 0, fr x w 1]),
            (Finset.univ, ![sm x 0, sm x 1, fr x w 0])])
          (chain_cons (by rnd ![1, -1, 1]) (chain_cons (by rnd ![-1, 1, -1]) chain_nil))
          (by simp) (by cov) (by mem1) (by mems)

/-! ## Lemma 3: shape T2 -/

/-- The six nodes of Lemma 3. -/
def T2env (x w : ZMod n) : Finset (ZMod n) :=
  if w = cz 2 then {sm x (-2), sm x (-1), sm x 0, sm x 1, sm x 2, sm x 3} else Penv x w

/-- **Lemma 3.** A tower on `x` and a third robot on `z = x + w`, at distance at least two. -/
theorem trapped_tower2 (A : Algo) (x w : ZMod n) (h1 : w ≠ cz (-1)) (h0 : w ≠ cz 0)
    (h1' : w ≠ cz 1) :
    Trapped A ![sm x 0, sm x 0, fr x w 0] (T2env x w) := by
  unfold T2env Penv zo
  rcases two A 2 0 with hd | hd
  · -- d = S: the tower stays; the third robot stays or bounces away from it
    rcases two A 1 0 with hs | hs
    · by_cases h2 : w = cz 2
      · subst h2; exact Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)
      · exact Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)
    · by_cases hm : w = cz (-2)
      · subst hm
        exact Trapped.cycle (L := [(Finset.univ, ![sm x 0, sm x 0, fr x (cz (-2)) (-1)]),
            (Finset.univ, ![sm x 0, sm x 0, fr x (cz (-2)) 0])])
          (chain_cons (by rnd ![0, 0, -1]) (chain_cons (by rnd ![0, 0, 1]) chain_nil))
          (by simp) (by cov) (by mem1) (by mems)
      · by_cases h2 : w = cz 2
        · subst h2
          exact Trapped.cycle (L := [(Finset.univ, ![sm x 0, sm x 0, fr x (cz 2) 1]),
              (Finset.univ, ![sm x 0, sm x 0, fr x (cz 2) 0])])
            (chain_cons (by rnd ![0, 0, 1]) (chain_cons (by rnd ![0, 0, -1]) chain_nil))
            (by simp) (by cov) (by mem1) (by mems)
        · exact Trapped.cycle (L := [(Finset.univ, ![sm x 0, sm x 0, fr x w 1]),
              (Finset.univ, ![sm x 0, sm x 0, fr x w 0])])
            (chain_cons (by rnd ![0, 0, 1]) (chain_cons (by rnd ![0, 0, -1]) chain_nil))
            (by simp) (by cov) (by mem1) (by mems)
  · -- d = M: one tower robot steps to the side away from the third robot: shape P
    by_cases h2 : w = cz 2
    · subst h2
      have hP := trapped_pair A (sm x (-1)) (cz 3) (by simp (disch := norm_num) [cz_inj])
        (by simp (disch := norm_num) [cz_inj]) (by simp (disch := norm_num) [cz_inj])
        (by simp (disch := norm_num) [cz_inj])
      have e1 : (![sm (sm x (-1)) 0, sm (sm x (-1)) 1, fr (sm x (-1)) (cz 3) 0] : Config n) =
          ![sm x (-1), sm x 0, fr x (cz 2) 0] := by
        ext i; fin_cases i <;> simp
      rw [e1] at hP
      refine Trapped.cons (T := {0}) (by rnd ![-1, 0, 0]) (by mem1) (hP.mono ?_)
      unfold Penv zo; sub
    · refine Trapped.cons (T := {1}) (by rnd ![0, 1, 0]) (by mem1)
        ((trapped_pair A x w h1 h0 h1' h2).mono ?_)
      unfold Penv zo; sub

/-! ## Lemma 4: shape T21 -/

/-- Six consecutive nodes from `x + a`. -/
def win (x : ZMod n) (a : ℤ) : Finset (ZMod n) :=
  {sm x a, sm x (a + 1), sm x (a + 2), sm x (a + 3), sm x (a + 4), sm x (a + 5)}

/-- Where the six nodes of Lemma 4 start, from the decisions `u` on `2·0·1` and `q` on `1·0·2`. -/
def t21base (u q : ℕ) (e : ℤ) : ℤ :=
  if u ≠ 1 ∧ q = 1 then (if e = 1 then -2 else -3) else (if e = 1 then -3 else -2)

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.** A tower on `x` and the third robot on its neighbour `x + e`. -/
theorem trapped_tower21 (A : Algo) (x : ZMod n) (e : ℤ) (he : e = 1 ∨ e = -1) :
    Trapped A ![sm x 0, sm x 0, sm x e] (win x (t21base (code A 2 0 1) (code A 1 0 2) e)) := by
  unfold win t21base
  rcases three A 2 0 1 with hu | hu | hu
  · rcases three A 1 0 2 with hq | hq | hq
    · -- u = q = S: frozen
      rcases he with he | he <;> exact Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)
    · -- q = A: the third robot steps away: shape T2 with the tower on x
      rcases he with he | he <;>
      · have hT := trapped_tower2 A x (cz (2 * e)) (by simp (disch := norm_num) [cz_inj, he])
          (by simp (disch := norm_num) [cz_inj, he]) (by simp (disch := norm_num) [cz_inj, he])
        have e1 : (![sm x 0, sm x 0, fr x (cz (2 * e)) 0] : Config n) =
            ![sm x 0, sm x 0, sm x (2 * e)] := by
          ext i; fin_cases i <;> simp
        rw [e1] at hT
        refine Trapped.cons (T := {2}) (by rnd ![0, 0, e]) (by mem1) (hT.mono ?_)
        unfold T2env Penv zo; simp (disch := norm_num) [cz_inj, he]; sub
    · -- u = S, q = B: the third robot joins the tower; then each robot steps out and back
      have h3 : Trapped A ![sm x 0, sm x 0, sm x 0]
          (win x (t21base (code A 2 0 1) (code A 1 0 2) e)) := by
        unfold win t21base
        rcases two A 3 0 with ht | ht
        · rcases he with he | he <;> exact Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)
        · rcases he with he | he <;>
          exact Trapped.cycle (L := [({0}, ![sm x e, sm x 0, sm x 0]),
              ({0}, ![sm x 0, sm x 0, sm x 0]), ({1}, ![sm x 0, sm x e, sm x 0]),
              ({1}, ![sm x 0, sm x 0, sm x 0]), ({2}, ![sm x 0, sm x 0, sm x e]),
              ({2}, ![sm x 0, sm x 0, sm x 0])])
            (chain_cons (by rnd ![e, 0, 0]) (chain_cons (by rnd ![-e, 0, 0])
              (chain_cons (by rnd ![0, e, 0]) (chain_cons (by rnd ![0, -e, 0])
              (chain_cons (by rnd ![0, 0, e]) (chain_cons (by rnd ![0, 0, -e]) chain_nil))))))
            (by simp) (by cov) (by mem1) (by mems)
      unfold win t21base at h3
      rcases he with he | he <;> exact Trapped.cons (T := {2}) (by rnd ![0, 0, -e]) (by mem1) h3
  · -- u = A: both tower robots step away from the third: shape T2 with the tower on x - e
    rcases he with he | he <;>
    · have hT := trapped_tower2 A (sm x (-e)) (cz (2 * e))
        (by simp (disch := norm_num) [cz_inj, he]) (by simp (disch := norm_num) [cz_inj, he])
        (by simp (disch := norm_num) [cz_inj, he])
      have e1 : (![sm (sm x (-e)) 0, sm (sm x (-e)) 0, fr (sm x (-e)) (cz (2 * e)) 0] : Config n) =
          ![sm x (-e), sm x (-e), sm x e] := by
        ext i; fin_cases i <;> simp [he]
      rw [e1] at hT
      refine Trapped.cons (T := {0, 1}) (by rnd ![-e, -e, 0]) (by mem1) (hT.mono ?_)
      unfold T2env Penv zo; simp (disch := norm_num) [cz_inj, he]; sub
  · rcases three A 1 0 2 with hq | hq | hq
    · -- u = B, q = S: a tower robot crosses to the third robot and back, for each tower robot
      rcases he with he | he <;>
      exact Trapped.cycle (L := [({0}, ![sm x e, sm x 0, sm x e]), ({0}, ![sm x 0, sm x 0, sm x e]),
          ({1}, ![sm x 0, sm x e, sm x e]), ({1}, ![sm x 0, sm x 0, sm x e]),
          ({2}, ![sm x 0, sm x 0, sm x e])])
        (chain_cons (by rnd ![e, 0, 0]) (chain_cons (by rnd ![-e, 0, 0])
          (chain_cons (by rnd ![0, e, 0]) (chain_cons (by rnd ![0, -e, 0])
          (chain_cons (by rnd ![0, 0, 0]) chain_nil)))))
        (by simp) (by cov) (by mem1) (by mems)
    · -- q = A: as above
      rcases he with he | he <;>
      · have hT := trapped_tower2 A x (cz (2 * e)) (by simp (disch := norm_num) [cz_inj, he])
          (by simp (disch := norm_num) [cz_inj, he]) (by simp (disch := norm_num) [cz_inj, he])
        have e1 : (![sm x 0, sm x 0, fr x (cz (2 * e)) 0] : Config n) =
            ![sm x 0, sm x 0, sm x (2 * e)] := by
          ext i; fin_cases i <;> simp
        rw [e1] at hT
        refine Trapped.cons (T := {2}) (by rnd ![0, 0, e]) (by mem1) (hT.mono ?_)
        unfold T2env Penv zo; simp (disch := norm_num) [cz_inj, he]; sub
    · -- u = q = B: everybody, every round
      rcases he with he | he <;>
      exact Trapped.cycle (L := [(Finset.univ, ![sm x e, sm x e, sm x 0]),
          (Finset.univ, ![sm x 0, sm x 0, sm x e])])
        (chain_cons (by rnd ![e, e, -e]) (chain_cons (by rnd ![-e, -e, e]) chain_nil))
        (by simp) (by cov) (by mem1) (by mems)

/-! ## At most six nodes -/

/-- There is a fair execution from `c` that never leaves some six nodes. -/
def Six (A : Algo) (c : Config n) : Prop := ∃ S : Finset (ZMod n), S.card ≤ 6 ∧ Trapped A c S

omit hn in
lemma card_Penv (x w : ZMod n) : (Penv x w).card ≤ 6 := Finset.card_le_six

omit hn in
lemma card_T2env (x w : ZMod n) : (T2env x w).card ≤ 6 := by
  unfold T2env; split_ifs
  · exact Finset.card_le_six
  · exact card_Penv x w

omit hn in
lemma card_win (x : ZMod n) (a : ℤ) : (win x a).card ≤ 6 := Finset.card_le_six

lemma six_iso {A : Algo} {c : Config n} (h : Iso c) : Six A c :=
  ⟨_, Finset.card_le_six, trapped_iso h 1 (by norm_num)⟩

lemma six_pair (A : Algo) (x w : ZMod n) (h1 : w ≠ cz (-1)) (h0 : w ≠ cz 0) (h1' : w ≠ cz 1)
    (h2 : w ≠ cz 2) : Six A ![sm x 0, sm x 1, fr x w 0] :=
  ⟨_, card_Penv x w, trapped_pair A x w h1 h0 h1' h2⟩

lemma six_tower2 (A : Algo) (x w : ZMod n) (h1 : w ≠ cz (-1)) (h0 : w ≠ cz 0) (h1' : w ≠ cz 1) :
    Six A ![sm x 0, sm x 0, fr x w 0] :=
  ⟨_, card_T2env x w, trapped_tower2 A x w h1 h0 h1' ⟩

lemma six_tower21 (A : Algo) (x : ZMod n) (e : ℤ) (he : e = 1 ∨ e = -1) :
    Six A ![sm x 0, sm x 0, sm x e] :=
  ⟨_, card_win _ _, trapped_tower21 A x e he⟩

/-! ## Lemmas 5 and 6: shapes L and T3 -/

/-- **Lemma 5.** Three robots on `x - 1, x, x + 1`. -/
theorem six_line (A : Algo) (x : ZMod n) : Six A ![sm x (-1), sm x 0, sm x 1] := by
  rcases three A 1 0 1 with hp | hp | hp
  · rcases two A 1 1 with ht | ht
    · exact ⟨{sm x (-1), sm x 0, sm x 1}, Finset.card_le_three.trans (by norm_num),
        Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)⟩
    · -- p = S, t = M: the middle robot steps to x - 1: shape T2
      have hT := trapped_tower2 A (sm x (-1)) (cz 2) (by simp (disch := norm_num) [cz_inj])
        (by simp (disch := norm_num) [cz_inj]) (by simp (disch := norm_num) [cz_inj])
      have e1 : (![sm (sm x (-1)) 0, sm (sm x (-1)) 0, fr (sm x (-1)) (cz 2) 0] : Config n) =
          ![sm x (-1), sm x (-1), sm x 1] := by
        ext i; fin_cases i <;> simp
      rw [e1] at hT
      refine ⟨_, card_T2env _ _, Trapped.cons (T := {1}) (by rnd ![0, -1, 0]) ?_ hT⟩
      unfold T2env; rw [ite_eq_left rfl]; mem1
  · -- p = A: the end robot on x + 1 steps away to x + 2: shape P
    have hP := trapped_pair A (sm x (-1)) (cz 3) (by simp (disch := norm_num) [cz_inj])
      (by simp (disch := norm_num) [cz_inj]) (by simp (disch := norm_num) [cz_inj])
      (by simp (disch := norm_num) [cz_inj])
    have e1 : (![sm (sm x (-1)) 0, sm (sm x (-1)) 1, fr (sm x (-1)) (cz 3) 0] : Config n) =
        ![sm x (-1), sm x 0, sm x 2] := by
      ext i; fin_cases i <;> simp
    rw [e1] at hP
    refine ⟨_, card_Penv _ _, Trapped.cons (T := {2}) (by rnd ![0, 0, 1]) ?_ hP⟩
    unfold Penv zo; mem1
  · -- p = B: the end robot on x - 1 joins the middle one: shape T21
    refine ⟨_, card_win _ _, Trapped.cons (T := {0}) (by rnd ![1, 0, 0]) ?_
      (trapped_tower21 A x 1 (by norm_num))⟩
    unfold win t21base; split_ifs <;> mem1

/-- **Lemma 6.** Three robots on one node. -/
theorem six_tower3 (A : Algo) (x : ZMod n) : Six A ![sm x 0, sm x 0, sm x 0] := by
  rcases two A 3 0 with ht | ht
  · exact ⟨{sm x 0}, by simp, Trapped.frozen (by rnd ![0, 0, 0]) (by mem1)⟩
  · refine ⟨_, card_win _ _, Trapped.cons (T := {2}) (by rnd ![0, 0, 1]) ?_
      (trapped_tower21 A x 1 (by norm_num))⟩
    unfold win t21base; split_ifs <;> mem1

/-! ## Renaming the robots -/

omit hn in
lemma cnt_comp (c : Config n) (g : Fin 3 ≃ Fin 3) : cnt (c ∘ g) = cnt c := by
  funext y
  unfold cnt
  rw [← Finset.card_map g.toEmbedding]
  congr 1
  ext i
  simp [Finset.mem_map_equiv]

omit hn in
lemma step_comp {A : Algo} {d d' : Config n} {T : Finset (Fin 3)} (g : Fin 3 ≃ Fin 3)
    (h : Step A d T d') : Step A (d ∘ g) (T.map g.symm.toEmbedding) (d' ∘ g) := by
  obtain ⟨hT, hs⟩ := h
  refine ⟨hT.map, fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · rw [Finset.mem_map_equiv, Equiv.symm_symm] at hr
    obtain ⟨dd, hdd, hd⟩ := (hs (g r)).1 hr
    refine ⟨dd, hdd, ?_⟩
    unfold target
    rw [cnt_comp]
    exact hd
  · rw [Finset.mem_map_equiv, Equiv.symm_symm] at hr
    exact (hs (g r)).2 hr

omit hn in
lemma trapped_comp {A : Algo} {c : Config n} {S : Finset (ZMod n)} (g : Fin 3 ≃ Fin 3)
    (h : Trapped A (c ∘ g) S) : Trapped A c S := by
  obtain ⟨e, he⟩ := h
  refine ⟨{ conf := fun t => e.conf t ∘ g.symm
            act := fun t => (e.act t).map g.toEmbedding
            start := by funext r; simp [e.start]
            step := fun t => by simpa using step_comp g.symm (e.step t)
            fair := fun r t => ?_ }, fun t r => he t _⟩
  obtain ⟨t', ht', hr⟩ := e.fair (g.symm r) t
  exact ⟨t', ht', by rwa [Finset.mem_map_equiv]⟩

omit hn in
lemma six_perm {A : Algo} {c : Config n} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h : Six A ![c i, c j, c k]) : Six A c := by
  obtain ⟨S, hS, hT⟩ := h
  have hinj : Function.Injective (![i, j, k] : Fin 3 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  let g := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hg : c ∘ g = ![c i, c j, c k] := by
    funext r; fin_cases r <;> rfl
  exact ⟨S, hS, trapped_comp g (hg ▸ hT)⟩

/-! ## Every configuration has one of the six shapes -/

omit hn in
@[simp] lemma sm_zero (x : ZMod n) : sm x 0 = x := by simp [sm]

lemma case_tower {A : Algo} {c : Config n} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (h : c i = c j) : Six A c := by
  apply six_perm hij hjk hik
  by_cases h0 : c k = c i
  · have : (![c i, c j, c k] : Config n) = ![sm (c i) 0, sm (c i) 0, sm (c i) 0] := by
      ext r; fin_cases r <;> simp [h, h0]
    rw [this]; exact six_tower3 A _
  by_cases h1 : c k = c i + 1
  · have : (![c i, c j, c k] : Config n) = ![sm (c i) 0, sm (c i) 0, sm (c i) 1] := by
      ext r; fin_cases r <;> simp [h, h1, sm]
    rw [this]; exact six_tower21 A _ 1 (by norm_num)
  by_cases h2 : c k = c i - 1
  · have : (![c i, c j, c k] : Config n) = ![sm (c i) 0, sm (c i) 0, sm (c i) (-1)] := by
      ext r; fin_cases r <;> simp [h, h2, sm, sub_eq_add_neg]
    rw [this]; exact six_tower21 A _ (-1) (by norm_num)
  have : (![c i, c j, c k] : Config n) = ![sm (c i) 0, sm (c i) 0, fr (c i) (c k - c i) 0] := by
    ext r; fin_cases r <;> simp [h, fr]
  rw [this]
  refine six_tower2 A _ _ ?_ ?_ ?_ <;> intro hw <;> simp only [cz] at hw <;> push_cast at hw
  · exact h2 (by linear_combination hw)
  · exact h0 (by linear_combination hw)
  · exact h1 (by linear_combination hw)

lemma case_adj {A : Algo} {c : Config n} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hki : c k ≠ c i) (hkj : c k ≠ c j) (h : c j = c i + 1) : Six A c := by
  by_cases h1 : c k = c i - 1
  · apply six_perm hik.symm hij hjk.symm
    have : (![c k, c i, c j] : Config n) = ![sm (c i) (-1), sm (c i) 0, sm (c i) 1] := by
      ext r; fin_cases r <;> simp [h, h1, sm, sub_eq_add_neg]
    rw [this]; exact six_line A _
  apply six_perm hij hjk hik
  by_cases h2 : c k = c i + 2
  · have : (![c i, c j, c k] : Config n) = ![sm (c j) (-1), sm (c j) 0, sm (c j) 1] := by
      ext r; fin_cases r <;> simp [h, h2, sm]
      ring
    rw [this]; exact six_line A _
  have : (![c i, c j, c k] : Config n) = ![sm (c i) 0, sm (c i) 1, fr (c i) (c k - c i) 0] := by
    ext r; fin_cases r <;> simp [h, fr, sm]
  rw [this]
  refine six_pair A _ _ ?_ ?_ ?_ ?_ <;> intro hw <;> simp only [cz] at hw <;> push_cast at hw
  · exact h1 (by linear_combination hw)
  · exact hki (by linear_combination hw)
  · exact hkj (by rw [h]; linear_combination hw)
  · exact h2 (by linear_combination hw)

/-- Every configuration of three robots on a ring of at least seven nodes has a fair SSYNC
execution that never leaves some six nodes. -/
theorem six_any (A : Algo) (c : Config n) : Six A c := by
  by_cases h01 : c 0 = c 1
  · exact case_tower (k := 2) (by decide) (by decide) (by decide) h01
  by_cases h02 : c 0 = c 2
  · exact case_tower (k := 1) (by decide) (by decide) (by decide) h02
  by_cases h12 : c 1 = c 2
  · exact case_tower (k := 0) (by decide) (by decide) (by decide) h12
  by_cases a01 : c 1 = c 0 + 1
  · exact case_adj (k := 2) (by decide) (by decide) (by decide) (Ne.symm h02) (Ne.symm h12) a01
  by_cases a10 : c 0 = c 1 + 1
  · exact case_adj (k := 2) (by decide) (by decide) (by decide) (Ne.symm h12) (Ne.symm h02) a10
  by_cases a02 : c 2 = c 0 + 1
  · exact case_adj (k := 1) (by decide) (by decide) (by decide) (Ne.symm h01) h12 a02
  by_cases a20 : c 0 = c 2 + 1
  · exact case_adj (k := 1) (by decide) (by decide) (by decide) h12 (Ne.symm h01) a20
  by_cases a12 : c 2 = c 1 + 1
  · exact case_adj (k := 0) (by decide) (by decide) (by decide) h01 h02 a12
  by_cases a21 : c 1 = c 2 + 1
  · exact case_adj (k := 0) (by decide) (by decide) (by decide) h02 h01 a21
  refine six_iso fun i j hij => ?_
  have key : ∀ i j : Fin 3, i ≠ j → c j ≠ c i ∧ c j ≠ c i + 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact ⟨fun h => h01 h.symm, a01⟩ | exact ⟨fun h => h02 h.symm, a02⟩
      | exact ⟨h01, a10⟩ | exact ⟨fun h => h12 h.symm, a12⟩ | exact ⟨h02, a20⟩
      | exact ⟨h12, a21⟩
  exact ⟨(key i j hij).1, (key i j hij).2,
    fun h => (key j i hij.symm).2 (by rw [h]; ring)⟩

end

/-! ## The theorem -/

/-- **Three oblivious robots with visibility one cannot explore a ring perpetually under
SSYNC**, by the proof by hand: on every ring of at least seven nodes, whatever the algorithm and
the starting configuration, the adversary has a fair execution in which the robots occupy at most
six nodes, so some node is never visited. -/
theorem exists_fair_execution_missing_node (hn7 : 7 ≤ n) (A : Algo) (c₀ : Config n) :
    ∃ e : Execution A c₀, ∃ x : ZMod n, ∀ t i, e.conf t i ≠ x := by
  have : Fact (7 ≤ n) := ⟨hn7⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨S, hS, e, he⟩ := six_any A c₀
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (ZMod n)).card ≤ S.card := Finset.card_le_card fun x _ => h x
    rw [Finset.card_univ, ZMod.card] at this
    omega
  exact ⟨e, x, fun t i hti => hx (hti ▸ he t i)⟩

/-- The same, in words: no algorithm explores perpetually, on any ring of at least seven nodes. -/
theorem no_perpetual_exploration (hn7 : 7 ≤ n) (A : Algo) (c₀ : Config n) :
    ∃ e : Execution A c₀, ¬ ExploresPerpetually e := by
  obtain ⟨e, x, hx⟩ := exists_fair_execution_missing_node hn7 A c₀
  refine ⟨e, fun h => ?_⟩
  obtain ⟨t, -, i, hi⟩ := h x 0
  exact hx t i hi

end MobilityMatters.Theorems.RingOblivious.Hand
