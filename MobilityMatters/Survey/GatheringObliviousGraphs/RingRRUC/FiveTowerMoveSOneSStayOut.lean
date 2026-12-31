module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSStayOutMany

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSStayOut

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: one robot on `3`; centre view `S` stays; an end robot can only step outward (`E` bwd, `E'` fwd).
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5, case OneSStayOut with one robot on `1` | `fiveTowerMoveS_oneSStayOut` (helper `oso_single`) | PROVED, any number of robots on `0` |
| same, two or more robots on `1` | `fiveTowerMoveS_oneSStayOut_many` (hub 1521) | PROVED from that piece (pending hub 1521) |

Adversary for one robot on `1` (`oso_single`): the robots on `0` never move (they see `V1`/`V2`
or `S`); the robots `u` (on `1`) and `v` (on `3`) always stand on one of the pairs `{1,3}`,
`{1,4}`, `{2,4}` (invariant `oso_inv`), whichever robot is activated, so the order is arbitrary and
the configuration never has fewer than three occupied nodes.
-/

/-- The view function with occupied frame nodes `a, b, c`. -/
def oso_V {n : ℕ} (a b c : ZMod n) : ZMod n → ℕ :=
  fun z => if z = a ∨ z = b ∨ z = c then 1 else 0

/-- The view of a robot at `r` with orientation `o` when exactly `0, p, q` are occupied. -/
def oso_W {n : ℕ} (r p q : ZMod n) (o : Bool) : ZMod n → ℕ :=
  fun z => if r + sign o * z = 0 ∨ r + sign o * z = p ∨ r + sign o * z = q then 1 else 0

/-- The admissible positions `(p, q)` of the two single robots (the tower stays on `0`):
the tower start `{0,1,3}`, its mirror `{4,0,2}` and the three consecutive nodes `{4,0,1}`. -/
def oso_good {n : ℕ} (p q : ZMod n) : Prop :=
  (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) ∨ (p = 2 ∧ q = 4) ∨ (p = 4 ∧ q = 2) ∨
    (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1)

/-- Symmetry of `oso_good`: if `(p, q)` is one of the six admissible ordered pairs
for the two single robots (with the tower on `0`), then the swapped pair `(q, p)`
is admissible as well. -/
private theorem oso_good_symm {n : ℕ} {p q : ZMod n} (h : oso_good p q) : oso_good q p := by
  unfold oso_good at *
  tauto

/-- On the `5`-ring (`n = 5`), the two coordinates of a good pair are distinct:
if `oso_good p q` then `p ≠ q` in `ZMod n`. -/
private theorem oso_good_ne : ∀ n, n = 5 → ∀ p q : ZMod n, oso_good p q → p ≠ q := by
  rintro n rfl p q h
  unfold oso_good at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- The numerals used for the `5`-ring start are pairwise distinct on the `5`-ring
(`n = 5`): `(0 : ZMod n) ≠ 1`, `(0 : ZMod n) ≠ 3` and `(1 : ZMod n) ≠ 3`. -/
private theorem oso_numerals : ∀ n, n = 5 →
    (0 : ZMod n) ≠ 1 ∧ (0 : ZMod n) ≠ 3 ∧ (1 : ZMod n) ≠ 3 := by
  rintro n rfl
  decide

/-- A single robot of a good pair can be moved (or kept) so that the pair stays good. -/
private theorem oso_move {n : ℕ} (h5 : n = 5) (M : (ZMod n → ℕ) → Move)
    (h3 : M (oso_V 0 2 3) ≠ .stay)
    (hS : M (oso_V 0 1 3) = .stay ∨ M (oso_V 0 2 4) = .stay)
    (hEo : M (oso_V 0 1 2) = .bwd) (hE'o : M (oso_V 0 (-1) (-2)) = .fwd)
    {p q : ZMod n} (hg : oso_good p q) :
    ∃ o, oso_good (p + sign o * (M (oso_W p p q o)).delta) q := by
  subst h5
  unfold oso_good at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 : oso_W (1 : ZMod 5) 1 3 false = oso_V 0 1 3 := by funext z; revert z; decide
    have e2 : oso_W (1 : ZMod 5) 1 3 true = oso_V 0 2 4 := by funext z; revert z; decide
    rcases hS with h | h
    · exact ⟨false, by rw [e1, h]; unfold oso_good; decide⟩
    · exact ⟨true, by rw [e2, h]; unfold oso_good; decide⟩
  · have e1 : oso_W (3 : ZMod 5) 3 1 true = oso_V 0 2 3 := by funext z; revert z; decide
    have e2 : oso_W (3 : ZMod 5) 3 1 false = oso_V 0 2 3 := by funext z; revert z; decide
    cases h : M (oso_V 0 2 3) with
    | stay => exact absurd h h3
    | fwd => exact ⟨true, by rw [e1, h]; unfold oso_good; decide⟩
    | bwd => exact ⟨false, by rw [e2, h]; unfold oso_good; decide⟩
  · have e1 : oso_W (2 : ZMod 5) 2 4 true = oso_V 0 2 3 := by funext z; revert z; decide
    have e2 : oso_W (2 : ZMod 5) 2 4 false = oso_V 0 2 3 := by funext z; revert z; decide
    cases h : M (oso_V 0 2 3) with
    | stay => exact absurd h h3
    | fwd => exact ⟨false, by rw [e2, h]; unfold oso_good; decide⟩
    | bwd => exact ⟨true, by rw [e1, h]; unfold oso_good; decide⟩
  · have e1 : oso_W (4 : ZMod 5) 4 2 true = oso_V 0 1 3 := by funext z; revert z; decide
    have e2 : oso_W (4 : ZMod 5) 4 2 false = oso_V 0 2 4 := by funext z; revert z; decide
    rcases hS with h | h
    · exact ⟨true, by rw [e1, h]; unfold oso_good; decide⟩
    · exact ⟨false, by rw [e2, h]; unfold oso_good; decide⟩
  · have e1 : oso_W (1 : ZMod 5) 1 4 true = oso_V 0 (-1) (-2) := by funext z; revert z; decide
    exact ⟨true, by rw [e1, hE'o]; unfold oso_good; decide⟩
  · have e1 : oso_W (4 : ZMod 5) 4 1 true = oso_V 0 1 2 := by funext z; revert z; decide
    exact ⟨true, by rw [e1, hEo]; unfold oso_good; decide⟩

/-- A tower robot on `0` can always be kept in place. -/
private theorem oso_zero {n : ℕ} (h5 : n = 5) (M : (ZMod n → ℕ) → Move)
    (hS : M (oso_V 0 1 3) = .stay ∨ M (oso_V 0 2 4) = .stay)
    (hSc : M (oso_V (-1) 0 1) = .stay)
    {p q : ZMod n} (hg : oso_good p q) :
    ∃ o, M (oso_W 0 p q o) = .stay := by
  subst h5
  unfold oso_good at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 : oso_W (0 : ZMod 5) 1 3 true = oso_V 0 1 3 := by funext z; revert z; decide
    have e2 : oso_W (0 : ZMod 5) 1 3 false = oso_V 0 2 4 := by funext z; revert z; decide
    rcases hS with h | h
    · exact ⟨true, by rw [e1, h]⟩
    · exact ⟨false, by rw [e2, h]⟩
  · have e1 : oso_W (0 : ZMod 5) 3 1 true = oso_V 0 1 3 := by funext z; revert z; decide
    have e2 : oso_W (0 : ZMod 5) 3 1 false = oso_V 0 2 4 := by funext z; revert z; decide
    rcases hS with h | h
    · exact ⟨true, by rw [e1, h]⟩
    · exact ⟨false, by rw [e2, h]⟩
  · have e1 : oso_W (0 : ZMod 5) 2 4 false = oso_V 0 1 3 := by funext z; revert z; decide
    have e2 : oso_W (0 : ZMod 5) 2 4 true = oso_V 0 2 4 := by funext z; revert z; decide
    rcases hS with h | h
    · exact ⟨false, by rw [e1, h]⟩
    · exact ⟨true, by rw [e2, h]⟩
  · have e1 : oso_W (0 : ZMod 5) 4 2 false = oso_V 0 1 3 := by funext z; revert z; decide
    have e2 : oso_W (0 : ZMod 5) 4 2 true = oso_V 0 2 4 := by funext z; revert z; decide
    rcases hS with h | h
    · exact ⟨false, by rw [e1, h]⟩
    · exact ⟨true, by rw [e2, h]⟩
  · have e1 : oso_W (0 : ZMod 5) 1 4 true = oso_V (-1) 0 1 := by funext z; revert z; decide
    exact ⟨true, by rw [e1, hSc]⟩
  · have e1 : oso_W (0 : ZMod 5) 4 1 true = oso_V (-1) 0 1 := by funext z; revert z; decide
    exact ⟨true, by rw [e1, hSc]⟩

/-- The invariant: every robot other than `u` and `v` is on `0`, and `u`, `v` form a good pair. -/
def oso_inv {n k : ℕ} (u v : Fin k) (c : Fin k → ZMod n) : Prop :=
  (∀ i, i ≠ u → i ≠ v → c i = 0) ∧ oso_good (c u) (c v)

/-- One-step preservation of the invariant `oso_inv u v`. Given `h5 : n = 5`,
the program `alg`'s responses `h3`, `hS`, `hSc`, `hEo` and `hE'o` to the views
`oso_V 0 2 3`, `oso_V 0 1 3` / `oso_V 0 2 4`, `oso_V (-1) 0 1`, `oso_V 0 1 2` and
`oso_V 0 (-1) (-2)`, distinct `u ≠ v`, a witness `i0` distinct from both, and a
configuration `c` satisfying `oso_inv u v c`, every robot `j` can be activated:
there is an orientation `o` such that updating `c` at `j` to
`dest .none alg c o j` again satisfies `oso_inv u v`. -/
private theorem oso_step {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (h3 : alg.move n (oso_V 0 2 3) ≠ .stay)
    (hS : alg.move n (oso_V 0 1 3) = .stay ∨ alg.move n (oso_V 0 2 4) = .stay)
    (hSc : alg.move n (oso_V (-1) 0 1) = .stay)
    (hEo : alg.move n (oso_V 0 1 2) = .bwd) (hE'o : alg.move n (oso_V 0 (-1) (-2)) = .fwd)
    {u v i0 : Fin alg.robots} (huv : u ≠ v) (hi0u : i0 ≠ u) (hi0v : i0 ≠ v)
    {c : Fin alg.robots → ZMod n} (hI : oso_inv u v c) (j : Fin alg.robots) :
    ∃ o, oso_inv u v (Function.update c j (dest .none alg c o j)) := by
  obtain ⟨hz, hg⟩ := hI
  have hP : ∀ x, (x = 0 ∨ x = c u ∨ x = c v) ↔ ∃ i, c i = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, hz i0 hi0u hi0v⟩
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hu : i = u
      · subst hu; exact Or.inr (Or.inl rfl)
      by_cases hv : i = v
      · subst hv; exact Or.inr (Or.inr rfl)
      exact Or.inl (hz i hu hv)
  have hP' : ∀ x, (x = 0 ∨ x = c v ∨ x = c u) ↔ ∃ i, c i = x := by
    intro x
    rw [← hP x]
    tauto
  have hview : ∀ r o, view .none c r o = oso_W r (c u) (c v) o := by
    intro r o
    rw [tower5_view_indicator c (fun x => x = 0 ∨ x = c u ∨ x = c v) hP]
    rfl
  have hview' : ∀ r o, view .none c r o = oso_W r (c v) (c u) o := by
    intro r o
    rw [tower5_view_indicator c (fun x => x = 0 ∨ x = c v ∨ x = c u) hP']
    rfl
  by_cases hju : j = u
  · subst hju
    obtain ⟨o, ho⟩ := oso_move h5 (alg.move n) h3 hS hEo hE'o hg
    refine ⟨o, fun i hiu hiv => ?_, ?_⟩
    · rw [Function.update_of_ne hiu]
      exact hz i hiu hiv
    · rw [Function.update_self, Function.update_of_ne huv.symm]
      unfold dest
      rw [hview]
      exact ho
  by_cases hjv : j = v
  · subst hjv
    obtain ⟨o, ho⟩ := oso_move h5 (alg.move n) h3 hS hEo hE'o (oso_good_symm hg)
    refine ⟨o, fun i hiu hiv => ?_, ?_⟩
    · rw [Function.update_of_ne hiv]
      exact hz i hiu hiv
    · rw [Function.update_self, Function.update_of_ne huv]
      apply oso_good_symm
      unfold dest
      rw [hview']
      exact ho
  have hcj : c j = 0 := hz j hju hjv
  obtain ⟨o, ho⟩ := oso_zero h5 (alg.move n) hS hSc hg
  have hd : dest .none alg c o j = c j := by
    unfold dest
    rw [hview, hcj, ho]
    simp [Move.delta]
  exact ⟨o, by rw [hd, Function.update_eq_self]; exact ⟨hz, hg⟩⟩

/-- The robot activated at time `t` in the round-robin order given by the
permutation `π`: `π` applied to `⟨t % k, _⟩`, so the activations cycle through
all `Fin k` robots in `π`-order. The hypothesis `hk : 0 < k` makes the modulus
well-defined. -/
def oso_act {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- Positions over time, built by recursion on `t` from the start configuration
`c0`: at time `0` the positions are `c0`, and at time `t + 1` the robot
`oso_act hk π t` is moved to `dest .none alg` of the time-`t` positions, with
orientation `orient t` of those positions, while all other robots stay. -/
noncomputable def oso_pos {n : ℕ} (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (c0 : Fin alg.robots → ZMod n)
    (orient : ℕ → (Fin alg.robots → ZMod n) → Fin alg.robots → Bool) :
    ℕ → Fin alg.robots → ZMod n
  | 0 => c0
  | t + 1 => Function.update (oso_pos alg hk π c0 orient t) (oso_act hk π t)
      (dest .none alg (oso_pos alg hk π c0 orient t)
        (orient t (oso_pos alg hk π c0 orient t) (oso_act hk π t)) (oso_act hk π t))

/-- The adversary's execution for `axes`, `w` and `alg`, built from the
positivity `hk : 0 < alg.robots`, the round-robin permutation `π` and the
orientation choice `orient`. The hypotheses `hm`, `hs` and `ho` record that
`axes` has no multiplicity detection, a sequential scheduler and round-robin
order. Its positions are `oso_pos` from `w.start alg.robots`, exactly the robot
`oso_act hk π t` is active at time `t`, and orientations are given by `orient`. -/
noncomputable def oso_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin) (alg : RingProgram)
    (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (orient : ℕ → (Fin alg.robots → ZMod w.n) → Fin alg.robots → Bool) :
    Execution axes w alg where
  pos := oso_pos alg hk π (w.start alg.robots) orient
  active t := {oso_act hk π t}
  orient t := orient t (oso_pos alg hk π (w.start alg.robots) orient t)
  start := rfl
  step_active t j hj := by
    rw [Set.mem_singleton_iff] at hj
    subst j
    rw [hm, oso_pos, Function.update_self]
  step_idle t j hj := by
    rw [oso_pos, Function.update_of_ne (show j ≠ oso_act hk π t from hj)]
  sched := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
    · intro a t
      obtain ⟨u, htu, hu⟩ := rrSchedule_fair _ hk (π.symm a) t
      have hu' : (⟨u % alg.robots, Nat.mod_lt u hk⟩ : Fin alg.robots) = π.symm a := by
        exact (Set.mem_singleton_iff.mp hu).symm
      exact ⟨u, htu, by simp [oso_act, hu']⟩
    · change ({oso_act hk π t} : Set (Fin alg.robots)) = {π j}
      rw [oso_act, show (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) = j from Fin.ext htj]

/-- The adversary's orientation: keep the invariant if the frame `true` does, else `false`. -/
noncomputable def oso_orient {n : ℕ} (alg : RingProgram) (u v : Fin alg.robots) :
    ℕ → (Fin alg.robots → ZMod n) → Fin alg.robots → Bool :=
  fun _ c j => by
    classical
    exact if oso_inv u v (Function.update c j (dest .none alg c true j)) then true else false

/-- Correctness of the orientation choice `oso_orient alg u v`. If some
orientation `o` makes the updated configuration
`Function.update c j (dest .none alg c o j)` satisfy `oso_inv u v` (hypothesis
`hex`), then the orientation actually chosen by `oso_orient` — `true` when that
choice preserves the invariant and `false` otherwise — also preserves
`oso_inv u v`. The time `t` and configuration `c` are otherwise unconstrained. -/
private theorem oso_orient_spec {n : ℕ} (alg : RingProgram) (u v : Fin alg.robots) (t : ℕ)
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots)
    (hex : ∃ o, oso_inv u v (Function.update c j (dest .none alg c o j))) :
    oso_inv u v (Function.update c j (dest .none alg c (oso_orient alg u v t c j) j)) := by
  obtain ⟨o, ho⟩ := hex
  by_cases h : oso_inv u v (Function.update c j (dest .none alg c true j))
  · have e : oso_orient alg u v t c j = true := by simp [oso_orient, h]
    rw [e]
    exact h
  · have e : oso_orient alg u v t c j = false := by simp [oso_orient, h]
    rw [e]
    cases o
    · exact ho
    · exact absurd ho h

/-- **The case with one robot on `1`.** The tower on `0` never moves; the robots on `1` and `3`
pass through the pairs `{1,3}`, `{1,4}`, `{2,4}`, whatever the order. -/
private theorem oso_single (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (oso_V 0 2 3) ≠ .stay)
    (hS : alg.move w.n (oso_V 0 1 3) = .stay ∨ alg.move w.n (oso_V 0 2 4) = .stay)
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSc : alg.move w.n (oso_V (-1) 0 1) = .stay)
    (hEo : alg.move w.n (oso_V 0 1 2) = .bwd) (hE'o : alg.move w.n (oso_V 0 (-1) (-2)) = .fwd)
    (hb1 : ∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, _, _, hi0, _⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hn
  obtain ⟨h01, h03, h13⟩ := oso_numerals w.n h5
  have huv : u ≠ v := fun h => h13 (by rw [← hu, ← hv, h])
  have hi0u : i0 ≠ u := fun h => h01 (by rw [← hi0, ← hu, h])
  have hi0v : i0 ≠ v := fun h => h03 (by rw [← hi0, ← hv, h])
  have hk : 0 < alg.robots := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hI0 : oso_inv u v (w.start alg.robots) := by
    refine ⟨fun i hiu hiv => ?_, ?_⟩
    · rcases hall i with h | h | h
      · exact h
      · exact absurd (hb1 i u h hu) hiu
      · exact absurd (hc1 i v h hv) hiv
    · rw [hu, hv]
      exact Or.inl ⟨rfl, rfl⟩
  let e := oso_exec axes hm hs ho alg w hk (Equiv.refl _) (oso_orient alg u v)
  have hinv : ∀ t, oso_inv u v (e.pos t) := by
    intro t
    induction t with
    | zero => exact hI0
    | succ t ih =>
      change oso_inv u v (oso_pos alg hk (Equiv.refl _) (w.start alg.robots)
        (oso_orient alg u v) (t + 1))
      rw [oso_pos]
      exact oso_orient_spec alg u v t _ _
        (oso_step h5 alg h3 hS hSc hEo hE'o huv hi0u hi0v ih _)
  refine ⟨e, fun hG => ?_⟩
  obtain ⟨t, ht⟩ := hG.gathered
  exact oso_good_ne w.n h5 _ _ (hinv t).2 (ht u v)

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: OneSStayOut**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSStayOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hEo : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd) (hE'o : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hb : ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1
  · exact fiveTowerMoveS_oneSStayOut_many axes hm hs ho alg w h5 hn h3 hS hc1 hSc hEo hE'o hb
  · refine oso_single axes hm hs ho alg w h5 hn h3 hS hc1 hSc hEo hE'o ?_
    intro i j hi hj
    by_contra hij
    exact hb ⟨i, j, hij, hi, hj⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
