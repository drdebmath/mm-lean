module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk

@[expose] public section

/-!
# The facts of the goal `certified-search`

The goal `certified-search` (`Assumptions/Family/Evacuation/Goal/CertifiedSearch.lean`) adds the
sources' certification clause to the goal `search`: by some time `t` the transcript of the run
determines the location of the hidden point ([Georgiou2023OptimalCircle] §1.1.4 p.2;
[Czyzowicz2021Byzantine] p.1-2; engine finding SE-search-cert, hub task 222).

This file proves that the new goal is the source's clause and not a new problem:

| fact | Lean name | status |
|---|---|---|
| F1: the certified goal implies `search` (the task, and the task within the bound) | `task_search`, `within_search` | PROVED |
| F2: with no faulty robot `within` is equivalent to `search`, for both fault readings | `within_zero` | PROVED |
| F3: under the silent-fault projection `within` is equivalent to `search`, for every budget | `within_crash` | PROVED |
| F4(a): a three-robot strategy satisfies the goal predicate on a disk instance with one Byzantine robot | `disk_three_meets` | PROVED |
| F4(b): the idle strategy does not | `disk_idle_fails` | PROVED |
| F4(c): a two-robot strategy with one silent liar meets `search` but not the certified goal | `disk_pair_search`, `disk_pair_not_certified` | PROVED |

F2 and F3 are the reading of the engine finding SE-search-cert (audit #222): a crashed alternative
cannot reproduce the reliable announcement `some w.hidden` -- either the announcer is crashed there
and silent, or its announcement is its own hidden point -- while a Byzantine one can (F4(c)).

F4(c) is the strictness of the clause: in the two-robot instance the announcer may be the liar
claiming the true exit, while the honest robot never reaches the other exit, so the transcript is
explained by a run with the target at `exitWest`; the visit goal `search` holds and the certified
goal does not.  These are sanity facts about the definition, not survey rows: no row is stated
here.

The two files are read over the composed model of the search engine; the definitions of the
transcript (`msg`, `Consistent`, `Certified`) are the ones of the evacuation goal file.
-/

namespace MobilityMatters.Assemble.Search.CertifiedSearchFacts

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.CertifiedSearch
open Classical

/-- **F1: the certified goal implies `search`** -- the task. -/
theorem task_search (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool)
    (ρ : Model.Algorithm.Meaning) (alg : SearchStrategy) (w : SearchInstance) :
    (meaningAt D f byz).task ρ alg w →
      Family.Evacuation.Goal.Search.meaning.task ρ alg w := by
  rintro ⟨h, -⟩
  exact h

/-- **F1: the certified goal implies `search`** -- the task within the bound. -/
theorem within_search (D : Family.Domain.Meaning) (f : ℕ) (byz : Bool)
    (ρ : Model.Algorithm.Meaning) (alg : SearchStrategy) (w : SearchInstance) :
    (meaningAt D f byz).within ρ alg w →
      Family.Evacuation.Goal.Search.meaning.within ρ alg w := by
  intro h
  exact h.1

/-- **F2: with no faulty robot the certified goal is the goal `search`**, for both fault
readings: the finder is reliable, so its announcement of the hidden point forces every alternative
without faulty robots to place the hidden point there. -/
theorem within_zero (D : Family.Domain.Meaning) (byz : Bool) (ρ : Model.Algorithm.Meaning)
    (alg : SearchStrategy) (w : SearchInstance) :
    (meaningAt D 0 byz).within ρ alg w ↔
      Family.Evacuation.Goal.Search.meaning.within ρ alg w := by
  constructor
  · intro h
    exact h.1
  · rintro ⟨i, t, hi, ht0, htT, hit⟩
    refine ⟨⟨i, t, hi, ht0, htT, hit⟩, t, ht0, htT, ?_⟩
    intro w' _ hcard hcons
    have hzero : w'.faulty.card = 0 := by omega
    have hempty : w'.faulty = ∅ := Finset.card_eq_zero.mp hzero
    have hmem : i.val ∉ w'.faulty := by rw [hempty]; simp
    have hw : msg byz alg w i t = some w.hidden := by
      unfold msg
      rw [ite_eq_right hi, ite_eq_left hit]
    have hw' : msg byz alg w' i t = some w.hidden := by
      rw [hcons.2.1 i t ht0 le_rfl, hw]
    unfold msg at hw'
    rw [ite_eq_right hmem] at hw'
    by_cases hγ : alg.γ w' alg.coins i t = w'.hidden
    · rw [ite_eq_left hγ] at hw'
      exact Option.some.inj hw'
    · rw [ite_eq_right hγ] at hw'
      exact absurd hw' (by simp)

/-- **F3: under the silent-fault projection the certified goal is the goal `search`**, for every budget: a silent-fault
alternative cannot reproduce the announcement `some w.hidden` -- either the finder is marked faulty there
(and silent) or its announcement is its own hidden point. -/
theorem within_crash (D : Family.Domain.Meaning) (f : ℕ) (ρ : Model.Algorithm.Meaning)
    (alg : SearchStrategy) (w : SearchInstance) :
    (meaningAt D f false).within ρ alg w ↔
      Family.Evacuation.Goal.Search.meaning.within ρ alg w := by
  constructor
  · intro h
    exact h.1
  · rintro ⟨i, t, hi, ht0, htT, hit⟩
    refine ⟨⟨i, t, hi, ht0, htT, hit⟩, t, ht0, htT, ?_⟩
    intro w' _ _ hcons
    have hw : msg false alg w i t = some w.hidden := by
      unfold msg
      rw [ite_eq_right hi, ite_eq_left hit]
    have hw' : msg false alg w' i t = some w.hidden := by
      rw [hcons.2.1 i t ht0 le_rfl, hw]
    unfold msg at hw'
    by_cases hmem : i.val ∈ w'.faulty
    · rw [ite_eq_left hmem] at hw'
      exact absurd hw' (by simp)
    · rw [ite_eq_right hmem] at hw'
      by_cases hγ : alg.γ w' alg.coins i t = w'.hidden
      · rw [ite_eq_left hγ] at hw'
        exact Option.some.inj hw'
      · rw [ite_eq_right hγ] at hw'
        exact absurd hw' (by simp)

/-! ## The sanity facts on the disk, one Byzantine robot -/

/-- The exit `!₂[1,0]` of the unit disk. -/
def exitEast : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- The point `!₂[-1,0]` of the unit circle, opposite `exitEast`. -/
def exitWest : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]

theorem exitEast_mem : DiskExit exitEast := by
  rw [DiskExit, exitEast, Metric.mem_sphere, dist_eq_norm, sub_zero]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem exitWest_mem : DiskExit exitWest := by
  rw [DiskExit, exitWest, Metric.mem_sphere, dist_eq_norm, sub_zero]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem exitEast_ne_zero : exitEast ≠ 0 := by
  intro h
  have := congrArg (fun p => p 0) h
  simp [exitEast] at this

theorem zero_ne_exitWest : (0 : EuclideanSpace ℝ (Fin 2)) ≠ exitWest := by
  intro h
  have := congrArg (fun p => p 0) h
  simp [exitWest] at this

theorem exitWest_ne_east : exitWest ≠ exitEast := by
  intro h
  have := congrArg (fun p => p 0) h
  simp [exitWest, exitEast] at this
  norm_num at this

/-- `u • x ≠ x` for `x ≠ 0` and `u ≠ 1`. -/
theorem smul_ne_self {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {u : ℝ} (hu : u ≠ 1) :
    u • x ≠ x := by
  intro h
  have hz : (u - 1) • x = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp hz with h1 | h2
  · exact hu (by linarith)
  · exact hx h2

/-- **Among three robots, one is outside two sets of at most one index each.** -/
theorem exists_index_notMem_union {s t : Finset ℕ} (hs : s.card ≤ 1) (ht : t.card ≤ 1) :
    ∃ j : Fin 3, j.val ∉ s ∪ t := by
  by_contra h
  simp only [not_exists, not_not] at h
  have himg : (Finset.univ.image (fun j : Fin 3 => (j.val : ℕ))) ⊆ s ∪ t := by
    rintro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact h j
  have h3 : (Finset.univ.image (fun j : Fin 3 => (j.val : ℕ))).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext hab)]
    simp
  have hc : (s ∪ t).card ≤ 2 := by
    have := Finset.card_union_le s t
    omega
  have := Finset.card_le_card himg
  omega

/-- The strategy of three robots that all walk to the hidden point by the time `1`. -/
noncomputable def togetherStrategy : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := Set.univ
  coins := fun _ => 0
  γ := fun w _ _ t => (min t 1) • w.hidden
  T := 1
  reports := fun _ _ _ => none

/-- A disk instance with three robots, the exit at `exitEast` and one faulty robot. -/
noncomputable def diskInstance3 : SearchInstance where
  k := 3
  carrySpeed := 1
  hidden := exitEast
  exits := {exitEast}
  domain := unitDisk
  start := 0
  fence := ∅
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 1
  len := 0
  faulty := {1}
  crashed := 0

theorem diskInstance3_ok : Family.Domain.Disk.meaning.ok diskInstance3 := by
  refine ⟨exitEast_mem, rfl, rfl, ?_⟩
  simp [diskInstance3]

/-- **F4(a), goal-level sanity:** three robots walk together to the exit and announce it at
time `1`; one liar cannot explain both honest announcements. This checks the goal predicate
on a disk instance. -/
theorem disk_three_meets (ρ : Model.Algorithm.Meaning) :
    (meaningAt Family.Domain.Disk.meaning 1 true).within ρ togetherStrategy diskInstance3 := by
  obtain ⟨j, hj⟩ := exists_index_notMem_union (s := ({1} : Finset ℕ)) (t := ∅)
    (by simp) (by simp)
  have hjw : j.val ∉ diskInstance3.faulty := by simpa [diskInstance3] using hj
  refine ⟨⟨j, 1, hjw, zero_le_one, le_rfl, ?_⟩, 1, zero_le_one, le_rfl, ?_⟩
  · show (min (1 : ℝ) 1) • diskInstance3.hidden = diskInstance3.hidden
    rw [min_self, one_smul]
  · intro w' _ hcard' hcons
    obtain ⟨j', hj'⟩ := exists_index_notMem_union (s := diskInstance3.faulty) (t := w'.faulty)
      (by simp [diskInstance3]) hcard'
    simp only [Finset.mem_union, not_or] at hj'
    have hjw' : j'.val ∉ diskInstance3.faulty := hj'.1
    have hjw'' : j'.val ∉ w'.faulty := hj'.2
    have hγ : togetherStrategy.γ diskInstance3 togetherStrategy.coins j' 1 =
        diskInstance3.hidden := by
      show (min (1 : ℝ) 1) • diskInstance3.hidden = diskInstance3.hidden
      rw [min_self, one_smul]
    have hγ' : togetherStrategy.γ w' togetherStrategy.coins j' 1 = w'.hidden := by
      show (min (1 : ℝ) 1) • w'.hidden = w'.hidden
      rw [min_self, one_smul]
    have hw : msg true togetherStrategy diskInstance3 j' 1 = some diskInstance3.hidden := by
      unfold msg
      rw [ite_eq_right hjw', ite_eq_left hγ]
    have hw' : msg true togetherStrategy w' j' 1 = some w'.hidden := by
      unfold msg
      rw [ite_eq_right hjw'', ite_eq_left hγ']
    have hmsg := hcons.2.1 j' 1 zero_le_one le_rfl
    rw [hw', hw] at hmsg
    exact Option.some.inj hmsg

/-- The idle strategy: every robot stays at the origin. -/
noncomputable def idleStrategy : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := Set.univ
  coins := fun _ => 0
  γ := fun _ _ _ _ => 0
  T := 1
  reports := fun _ _ _ => none

/-- **F4(b): not every strategy meets the certified goal**: the idle strategy never reaches the
exit. -/
theorem disk_idle_fails (ρ : Model.Algorithm.Meaning) :
    ¬ (meaningAt Family.Domain.Disk.meaning 1 true).within ρ idleStrategy diskInstance3 := by
  rintro ⟨⟨i, t, -, -, -, hγ⟩, -⟩
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = exitEast := hγ
  have hcoord := congrArg (fun p => p 0) hzero
  simp [exitEast] at hcoord

/-- The strategy of two robots: robot `0` walks to the hidden point by the time `1` and stays
there, robot `1` stays at the origin. -/
noncomputable def pairStrategy : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := Set.univ
  coins := fun _ => 0
  γ := fun _ _ i t => if i.val = 0 then (min t 1) • exitEast else 0
  T := 1
  reports := fun _ _ _ => none

/-- A disk instance with two robots, the exits `exitEast` and `exitWest`, and the faulty robot
`1`, which is silent. -/
noncomputable def diskPairInstance : SearchInstance where
  k := 2
  carrySpeed := 1
  hidden := exitEast
  exits := {exitEast, exitWest}
  domain := unitDisk
  start := 0
  fence := ∅
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 1
  len := 0
  faulty := {1}
  crashed := 0

/-- The alternative run of the two-robot instance: the announcing robot is the liar, which claims
the true exit, and the honest robot never reaches the other exit. -/
noncomputable def diskPairAlt : SearchInstance :=
  { diskPairInstance with
    hidden := exitWest
    faulty := {0}
    lies := fun j u => if j = 0 then (if 1 ≤ u then some exitEast else none) else none }

/-- **F4(c), the search half**: the two-robot strategy meets the goal `search` on the instance with
the silent liar. -/
theorem disk_pair_search (ρ : Model.Algorithm.Meaning) :
    Family.Evacuation.Goal.Search.meaning.within ρ pairStrategy diskPairInstance := by
  refine ⟨(0 : Fin 2), 1, ?_, zero_le_one, le_rfl, ?_⟩
  · simp [diskPairInstance]
  · show pairStrategy.γ diskPairInstance pairStrategy.coins (0 : Fin 2) 1 = diskPairInstance.hidden
    simp [pairStrategy, diskPairInstance]

/-- The alternative run explains the transcript of the two-robot instance at every time. -/
theorem disk_pair_consistent (t : ℝ) :
    Consistent true pairStrategy diskPairInstance diskPairAlt t := by
  constructor
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, fun _ _ _ _ _ => rfl⟩
    intro j u hu0 hut
    have hk : pairStrategy.k = 2 := rfl
    have hj : j.val = 0 ∨ j.val = 1 := by
      have := j.isLt
      omega
    rcases hj with h0 | h1
    · have hL : msg true pairStrategy diskPairAlt j u =
          (if 1 ≤ u then some exitEast else none) := by
        simp [msg, pairStrategy, diskPairAlt, diskPairInstance, h0]
      have hR : msg true pairStrategy diskPairInstance j u =
          (if (min u 1) • exitEast = exitEast then some exitEast else none) := by
        simp [msg, pairStrategy, diskPairInstance, h0]
      rw [hL, hR]
      by_cases h1 : 1 ≤ u
      · rw [ite_eq_left h1, ite_eq_left (by rw [min_eq_right h1, one_smul])]
      · rw [ite_eq_right h1, ite_eq_right (by
          rw [min_eq_left (le_of_not_ge h1)]
          exact smul_ne_self exitEast_ne_zero (ne_of_lt (lt_of_not_ge h1)))]
    · have hL : msg true pairStrategy diskPairAlt j u = none := by
        simp [msg, pairStrategy, diskPairAlt, diskPairInstance, zero_ne_exitWest, h1]
      have hR : msg true pairStrategy diskPairInstance j u = none := by
        simp [msg, pairStrategy, diskPairInstance, h1]
      rw [hL, hR]

/-- **F4(c), the strictness**: the two-robot strategy with one silent liar meets `search` but not
the certified goal -- the alternative run, in which the announcer is the liar and the exit is the
other boundary point, explains the whole transcript. -/
theorem disk_pair_not_certified (ρ : Model.Algorithm.Meaning) :
    ¬ (meaningAt Family.Domain.Disk.meaning 1 true).within ρ pairStrategy diskPairInstance := by
  rintro ⟨-, t, -, -, hcert⟩
  have hok : Family.Domain.Disk.meaning.ok diskPairAlt := by
    refine ⟨exitWest_mem, rfl, rfl, ?_⟩
    simp [diskPairAlt, diskPairInstance]
  have hcard : diskPairAlt.faulty.card ≤ 1 := by
    simp [diskPairAlt]
  have hcons := disk_pair_consistent t
  exact exitWest_ne_east (hcert diskPairAlt hok hcard hcons)

end MobilityMatters.Assemble.Search.CertifiedSearchFacts
