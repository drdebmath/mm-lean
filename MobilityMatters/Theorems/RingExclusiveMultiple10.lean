module

public import MobilityMatters.Theorems.RingExclusiveLowerBounds
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The quotient lemma: `k` robots fail on the `n`-ring if `k/d` robots fail on the `(n/d)`-ring

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model, no
bridge, no user (only the root imports it).  Record: the open question
`oblivious-exploration/ring-ssync/open/content-aae53a072b36b9e9eb5abfec9c931826288ec5829197534ea0ee650780f89590` (`open_ring_ssync_oblivious_exploration_0`:
the minimum number of robots under SSYNC when `10 ∣ n`).  The lemma is proved in the exclusive FSYNC
model of `RingExclusiveLowerBounds.lean`, while the variant `ring-ssync` asks for terminating
exploration with towers under SSYNC (the differences are listed below); the open row is not
discharged.

This file formalises the **exploration part** of the **quotient lemma** (Lemma Q of §4.1) of the
report `proof/ring-exclusive-multiple-10.md` ("Terminating ring exploration under SSYNC when 10
divides n"), and the consequence of §4.1 that is drawn from it, in the full-visibility FSYNC
model of the library (see *The model* below): the theorems are about `ExploresPerpetually` only,
the exclusivity part of the goal is not transferred, and they are not Lemma Q as the report
states it (SSYNC, explore and stop).

> **Lemma Q (the quotient lemma).** Let `d ≥ 2` divide `n` and `k`, with `k < n`. If no
> deterministic SSYNC algorithm lets `k/d` robots explore the `(n/d)`-ring and stop from every
> tower-free start, then no deterministic SSYNC algorithm lets `k` robots do so on the `n`-ring.
>
> **Corollary.** Under SSYNC, `k` robots cannot explore an `n`-ring and stop (`k < n`) whenever
> some `d ≥ 2` divides `gcd(n, k)` with `k/d ≤ 3`, that is, whenever `gcd(n, k) ≥ k/3`.

## The model

The formalisation uses the model of `MobilityMatters/Theorems/RingExclusiveLowerBounds.lean`
(the model of Blin, Milani, Potop-Butucaru and Tixeuil [BMPT10], which is also the model of the
survey's variant `oblivious-exploration / ring-exclusive-perpetual`); the report itself is in the
survey's variant `oblivious-exploration / ring-ssync`, whose goal is *terminating* exploration
with towers allowed. The two models differ in the goal and in the scheduler, and the differences
are listed below; the *quotient lemma*, which is a statement about the simulation of one ring by
another, is proved for the model of the library.

* **Ring.** An anonymous, unoriented ring of `n` nodes, written `ZMod n`. The nodes of the
  quotient ring, the `m`-ring with `m = n/d`, are `ZMod m`.
* **Robots.** `k` anonymous, oblivious, deterministic robots, numbered in clockwise order.
* **Visibility.** Full visibility: a robot sees the whole ring. Its *view* is the two readings of
  the gaps (the numbers of empty nodes between consecutive robots) in the two directions; the
  reading of a robot starts at that robot, so the view does not depend on a "cut" of the ring.
* **Algorithm.** A map from a view (an unordered pair of readings) to *stay*, *move towards the
  first side*, or *move towards the second side* (`Algo`), so that the decision is a function of
  the view and not of the frame of the robot.
* **Scheduler.** FSYNC: in every round every robot looks, computes and moves; the scheduler
  chooses, for every robot with a symmetric view, the direction of its move. Every FSYNC
  execution is an SSYNC execution, so an impossibility proved in this model holds a fortiori
  under SSYNC; conversely the adversary of the library (which chooses the direction of every
  symmetric view, round after round) is at least as strong as the SSYNC adversary of the report.
* **Exclusive.** No two robots are ever on one node, and no two robots ever cross one edge in
  opposite directions.
* **Exclusive perpetual exploration.** Every robot visits every node infinitely often, and the
  execution is exclusive.

## The proof, in outline

1. **The quotient of a robot.** The `k` robots of the `n`-ring are split into `k'` fibres of `d`
   robots each: the robots whose index is congruent modulo `k'`. (`quotOf`.)
2. **The projection.** The `n`-ring projects onto the `m`-ring by `x ↦ x mod m` (`proj`); it is
   additive, so it commutes with the moves of the robots.
3. **The lift.** The lift of a configuration of the `m`-ring is the configuration of the `n`-ring
   whose robots sit on the preimages of the nodes of the `m`-ring and whose gap word is the gap
   word of the `m`-ring read `d` times round (`lift`).
4. **The induced algorithm.** The algorithm on the `n`-ring induces an algorithm on the `m`-ring:
   a robot of the `m`-ring does what the algorithm of the `n`-ring prescribes for the view read
   `d` times round (`induced`).
5. **The views.** The view of a robot of the `n`-ring, in a lifted configuration, is the view of
   the corresponding robot of the `m`-ring read `d` times round (`readF_lift`, `readB_lift`).
6. **The displacements.** With a scheduler that moves the `d` copies of a robot together, the
   displacement of a robot of the `n`-ring is the displacement of the corresponding robot of the
   `m`-ring (`disp_lift`).
7. **The steps.** One round of the `n`-ring preserves the two invariants: the gap word is the
   repetition of the gap word of the `m`-ring, and the position of every robot projects onto the
   position of the corresponding robot of the `m`-ring (`step_lift_gaps`, `step_lift_nodes`).
8. **The main theorem.** If the `m`-ring cannot be explored from any start, then the `n`-ring
   cannot be explored from any start (`quotient_lemma`): the lift of a counterexample is a
   counterexample. Equivalently (`quotient_lemma'`): if some algorithm lets `k` robots explore the
   `n`-ring from every start, then some algorithm lets `k/d` robots explore the `(n/d)`-ring from
   every start. This is the form in which the report uses the lemma. Both forms concern the
   exploration part of the goal only (`ExploresPerpetually`), see the next section.
9. **The consequence.** The quotient ring cannot be explored by `k'` robots when `k'` divides
   `n/d` and `k' < n/d` (the evenly spaced start is a counterexample,
   `no_exploration_evenlySpaced`), and therefore the `n`-ring cannot be explored by `k` robots
   (`no_exploration_quotient`).

## What is formalised, and what is not

* The quotient lemma is proved for the model above and for the exploration part of the goal
  only (see the last bullet): `quotient_lemma`. It is not Lemma Q of the report as stated there
  (terminating exploration with towers).
* The report proves the corollary for *terminating* exploration with towers allowed; the model of
  the library is *exclusive perpetual* exploration, in which the three-robot impossibility of
  [DPT13] does not hold (three robots do explore exclusively and perpetually when `3 ∤ n`,
  [BMPT10]). The corollary of the report (`gcd(n, k) ≥ k/3`) needs [DPT13]; it is therefore *not*
  deduced here and is **not formalised**. Two statements stand in its place. `quotient_lemma` is
  the **conditional** form: its hypothesis `hquot` says that the `(n/d)`-ring cannot be explored
  by `k/d` robots. `no_exploration_quotient` has **no** such hypothesis: it takes `k' ∣ m`,
  `k' < m` and `3 ≤ m` (with `m = n/d`, `k' = k/d`) and gets the quotient bound from
  `no_exploration_evenlySpaced`; it is proved outright, for that case only.
* None of `quotient_lemma`, `quotient_lemma'`, `no_exploration_quotient` assumes `2 ≤ d`: the
  proofs do not use it (for `d = 1` the lemma is trivial), and the hypothesis was removed
  (hub task 693).
* The three-robot impossibility of [DPT13] is **not** in the library.
  `MobilityMatters/Theorems/RingOblivious.lean` proves that three *myopic* robots (visibility
  `φ = 1`) cannot explore a ring of at least ten nodes perpetually under SSYNC, which is a
  different model: the robots there see their node and its two neighbours, not the whole ring.
* The **exclusivity** part of the goal (no two robots on one node, no two crossing an edge) is
  *not* formalised here: only the exploration part of the goal is transferred. The counting
  argument that would force the exclusivity of the `m`-ring from the exclusivity of the `n`-ring
  is not written out; `no_exploration_quotient` states exactly what is proved (the exploration
  part of the goal). The lower bounds of the library are stated for the conjunction
  `ExclusivePerpetualExploration`, so they cannot be plugged in as they stand; the part of
  `RingExclusiveLowerBounds.no_perpetual_exploration_evenlySpaced` that concerns the exploration
  is re-proved here (`no_exploration_evenlySpaced`), and this is what the consequence
  `no_exploration_quotient` uses.

## Correspondence

| proof by hand (`proof/ring-exclusive-multiple-10.md`) | Lean declaration | status |
| --- | --- | --- |
| §4.1 "Setup": the projection `π` of the `n`-ring onto the `m`-ring | `proj`, `proj_add` | `proj` defined; `proj_add` proved |
| §4.1 "Lifting starts": the lift `π^{-1}(C')` of a configuration of the `m`-ring | `lift` | defined |
| §4.1 "Views": "a robot's view in `C` is its view in `C'` read `d` times round" | `readF_lift`, `readB_lift` | proved |
| §4.1 "The quotient algorithm": `A` induces an algorithm `A'` on the `m`-ring | `induced` | defined |
| §4.1 "Lifting executions": the whole fibre of a robot is activated together | `liftSched` | defined |
| §4.1 "Lifting executions": the lifted execution is the lift of the quotient one | `run_lift` (one theorem for the gap word and the positions; its round step is `step_lift_gaps`, `step_lift_nodes`) | proved |
| §4.1 "Conclusion": a node is visited in the `n`-ring iff its projection is visited in the `m`-ring | `explores_lift` | proved, one direction only: if the lifted execution on the `n`-ring explores perpetually, so does the execution on the `m`-ring; the converse is not formalised |
| §4.1 "Conclusion": the lifted configuration is terminal iff the quotient one is | — | not formalised |
| §4.1 Lemma Q (the quotient lemma) | `quotient_lemma`, `quotient_lemma'` | proved, for the exploration part of the goal only (`ExploresPerpetually`, FSYNC, full visibility); not Lemma Q as stated in the report |
| §4.1 "the quotient ring cannot be explored" (the evenly spaced start) | `no_exploration_evenlySpaced` | proved |
| §4.1, the consequence for `k/d ∣ n/d`, `k/d < n/d`, `3 ≤ n/d` | `no_exploration_quotient` | proved (no quotient hypothesis: it uses `no_exploration_evenlySpaced`) |
| §4.1 Corollary (`gcd(n, k) ≥ k/3`) | — | not formalised (needs [DPT13], see above) |
-/

namespace MobilityMatters.Theorems.RingExclusiveMultiple10

open MobilityMatters.Theorems.RingExclusiveLowerBounds

open Finset

variable {n k m k' d : ℕ}

/-! ## The quotient of a robot -/

/-- The value of a robot of the `n`-ring, read modulo `k'`. -/
def quotOf {k k' : ℕ} (hk' : 0 < k') (j : Fin k) : Fin k' :=
  ⟨j.val % k', Nat.mod_lt _ hk'⟩

/-- The value of the robot of the `n`-ring obtained from `z` by `ofzidx`. -/
theorem ofzidx_val {k : ℕ} (hk : 0 < k) (z : ZMod k) : (ofzidx hk z).val = z.val := by
  rw [ofzidx]
  rfl

/-- Two natural numbers that are congruent modulo `k'` are equal as residues modulo `k'`. -/
theorem zmod_eq_of_mod_eq {k' : ℕ} (a b : ℕ) (h : a % k' = b % k') :
    (a : ZMod k') = (b : ZMod k') := by
  rw [← ZMod.natCast_mod a k', ← ZMod.natCast_mod b k', h]

/-- Adding one to a residue modulo `k'` is the residue of the successor. -/
theorem zmod_add_one {k' : ℕ} (hk' : 0 < k') (a : ℕ) :
    ((a : ZMod k') + 1 : ZMod k') = ((a + 1 : ℕ) : ZMod k') := by
  calc ((a : ZMod k') + 1 : ZMod k') = ((a : ZMod k') + ((1 : ℕ) : ZMod k')) := by
        rw [Nat.cast_one]
    _ = ((a + 1 : ℕ) : ZMod k') := (Nat.cast_add a 1).symm

/-- The index of the quotient robot of `j` is the index of `j` read modulo `k'`. -/
theorem zidx_quotOf {k k' : ℕ} (hk' : 0 < k') (j : Fin k) :
    zidx hk' (quotOf hk' j) = (j.val : ZMod k') := by
  have h1 : zidx hk' (quotOf hk' j) = ((quotOf hk' j).val : ZMod k') := zidx_eq hk' _
  have h2 : (quotOf hk' j).val = j.val % k' := rfl
  rw [h1, h2, ZMod.natCast_mod]

/-- The quotient robot of `j`, written as a robot of the `m`-ring. -/
theorem quotOf_eq_ofzidx {k k' : ℕ} (hk' : 0 < k') (j : Fin k) :
    quotOf hk' j = ofzidx hk' ((j.val : ZMod k')) := by
  apply Fin.ext
  rw [ofzidx_val]
  exact (ZMod.val_natCast k' j.val).symm

/-- The value of a robot of the `n`-ring, in terms of the value of its quotient robot and of the
index of the copy of the ring in which it sits. -/
theorem quotOf_val_add {k k' : ℕ} (hk' : 0 < k') (j : Fin k) :
    j.val = (quotOf hk' j).val + k' * (j.val / k') := by
  have h := Nat.mod_add_div j.val k'
  exact h.symm

/-- The copy of the ring in which a robot of the `n`-ring sits is a copy of the `m`-ring. -/
theorem tOf_lt {k k' d : ℕ} (hk' : 0 < k') (hkk : k = k' * d) (j : Fin k) : j.val / k' < d := by
  have h4 : j.val < k' * d := by rw [← hkk]; exact j.isLt
  exact (Nat.div_lt_iff_lt_mul hk').2 (by rw [Nat.mul_comm d k']; exact h4)

/-- The value of the clockwise successor of a robot of the `n`-ring. -/
theorem csucc_val {k : ℕ} (hk : 0 < k) (j : Fin k) : (csucc hk j).val = (j.val + 1) % k := by
  have h1 : csucc hk j = ofzidx hk (zidx hk j + 1) := by
    rw [csucc]
  rw [h1, ofzidx_val]
  have h2 : zidx hk j = ((j.val : ℕ) : ZMod k) := zidx_eq hk j
  have h3 : ((j.val : ℕ) : ZMod k) + 1 = ((j.val + 1 : ℕ) : ZMod k) := zmod_add_one hk j.val
  rw [h2, h3, ZMod.val_natCast]

/-- The clockwise successor of a robot of the `n`-ring is the clockwise successor of the
quotient robot of the successor: the quotient of the successor is the successor of the quotient. -/
theorem quotOf_csucc {k k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hkk : k = k' * d) (j : Fin k) :
    quotOf hk' (csucc hk j) = csucc hk' (quotOf hk' j) := by
  have h1 : quotOf hk' (csucc hk j) = ofzidx hk' (((csucc hk j).val : ℕ) : ZMod k') :=
    quotOf_eq_ofzidx hk' _
  have h2 : csucc hk' (quotOf hk' j) = ofzidx hk' (zidx hk' (quotOf hk' j) + 1) := by
    rw [csucc]
  rw [h1, h2]
  have hmod : ((j.val + 1) % k : ℕ) % k' = (j.val + 1) % k' :=
    Nat.mod_mod_of_dvd (c := k') (b := k) (a := j.val + 1) (by
      rw [hkk]; exact dvd_mul_right k' d)
  rw [ofzidx_inj_iff hk']
  rw [csucc_val hk j]
  rw [zmod_eq_of_mod_eq (a := (j.val + 1) % k) (b := j.val + 1) hmod, zidx_quotOf]
  exact (zmod_add_one hk' j.val).symm

/-- The counterclockwise predecessor of a robot of the `n`-ring is the predecessor of the
quotient robot of the predecessor. This is the arithmetic heart of the quotient lemma: the
reversal of the indices of the ring commutes with the passage to the quotient. -/
theorem quotOf_prevFin {k k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hkk : k = k' * d) (j : Fin k) :
    quotOf hk' (prevFin j) = prevFin (quotOf hk' j) := by
  apply Fin.ext
  simp only [quotOf, prevFin]
  obtain ⟨v, hv⟩ : ∃ v : ℕ, j.val = v := ⟨j.val, rfl⟩
  rw [hv, hkk]
  -- the arithmetic: `(k' * d - 1 - v) % k' = k' - 1 - (v % k')`
  have hsplit : v = v % k' + k' * (v / k') := (Nat.mod_add_div v k').symm
  have hltc : v % k' < k' := Nat.mod_lt _ hk'
  have hq : v / k' < d := by
    have h4 : v < d * k' := by
      rw [Nat.mul_comm d k', ← hkk, ← hv]
      exact j.isLt
    exact (Nat.div_lt_iff_lt_mul hk').2 h4
  have hdq : 1 ≤ d - v / k' := by omega
  have hid : d - v / k' = (d - v / k' - 1) + 1 := by omega
  have hmul : k' * (d - v / k') = k' * d - k' * (v / k') := by
    rw [Nat.mul_comm k' (d - v / k'), Nat.sub_mul, Nat.mul_comm d k', Nat.mul_comm (v / k') k',
      Nat.mul_comm k' d, Nat.mul_comm k' (v / k')]
  have hmul3 : k' * (d - v / k') = k' * (d - v / k' - 1) + k' := by
    conv_lhs => rw [hid]
    rw [Nat.mul_succ]
  have hmain : (k' * d - 1 - v : ℕ) = k' * (d - v / k' - 1) + (k' - 1 - v % k') := by
    calc (k' * d - 1 - v : ℕ) = k' * d - 1 - (v % k' + k' * (v / k')) := by
          conv_lhs => rw [hsplit]
      _ = k' * d - (1 + (v % k' + k' * (v / k'))) := by rw [Nat.sub_sub]
      _ = k' * d - ((1 + v % k') + k' * (v / k')) := by rw [Nat.add_assoc]
      _ = k' * d - (k' * (v / k') + (1 + v % k')) := by
          rw [Nat.add_comm (1 + v % k') (k' * (v / k'))]
      _ = (k' * d - k' * (v / k')) - (1 + v % k') := by rw [← Nat.sub_sub]
      _ = (k' * (d - v / k') - (1 + v % k')) := by rw [← hmul]
      _ = ((k' * (d - v / k' - 1) + k') - (1 + v % k')) := by rw [hmul3]
      _ = k' * (d - v / k' - 1) + (k' - (1 + v % k')) := by
          rw [Nat.add_sub_assoc (by omega : 1 + v % k' ≤ k')]
      _ = k' * (d - v / k' - 1) + (k' - 1 - v % k') := by omega
  rw [hmain]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [Nat.mod_eq_of_lt (by omega : (k' - 1 - v % k') < k')]

/-- The quotient robot of the sum of two robots is the sum of the quotient robots: the quotient
commutes with the cyclic successor. -/
theorem quotOf_ofzidx_add {k k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hkk : k = k' * d) (j s : Fin k) :
    quotOf hk' (ofzidx hk (zidx hk j + zidx hk s))
      = ofzidx hk' (zidx hk' (quotOf hk' j) + zidx hk' (quotOf hk' s)) := by
  have h1 : quotOf hk' (ofzidx hk (zidx hk j + zidx hk s))
      = ofzidx hk' (((ofzidx hk (zidx hk j + zidx hk s)).val : ℕ) : ZMod k') :=
    quotOf_eq_ofzidx hk' _
  have h2 : ofzidx hk' (zidx hk' (quotOf hk' j) + zidx hk' (quotOf hk' s))
      = ofzidx hk' ((j.val : ZMod k') + (s.val : ZMod k')) := by
    rw [zidx_quotOf, zidx_quotOf]
  rw [h1, h2]
  have h3 : ((ofzidx hk (zidx hk j + zidx hk s)).val : ℕ) = (j.val + s.val) % k := by
    have h7 : zidx hk j + zidx hk s = ((j.val + s.val : ℕ) : ZMod k) := by
      rw [zidx_eq hk j, zidx_eq hk s]
      exact (Nat.cast_add j.val s.val).symm
    rw [ofzidx_val, h7, ZMod.val_natCast]
  have hmod : ((j.val + s.val) % k : ℕ) % k' = (j.val + s.val) % k' :=
    Nat.mod_mod_of_dvd (c := k') (b := k) (a := j.val + s.val) (by
      rw [hkk]; exact dvd_mul_right k' d)
  rw [ofzidx_inj_iff hk']
  rw [h3]
  rw [zmod_eq_of_mod_eq (a := (j.val + s.val) % k) (b := j.val + s.val) hmod]
  exact Nat.cast_add j.val s.val

/-! ## A reading, read `d` times round -/

/-- **A reading of the `m`-ring, read `d` times round.** This is the view of a robot of the
`n`-ring in a configuration that is the lift of a configuration of the `m`-ring. -/
def rep {k k' : ℕ} (hk' : 0 < k') (f : Fin k' → ℤ) : Fin k → ℤ :=
  fun j => f (quotOf hk' j)

/-- The reading, read `d` times round, at the position `j`. -/
theorem rep_apply {k k' : ℕ} (hk' : 0 < k') (f : Fin k' → ℤ) (j : Fin k) :
    rep hk' f j = f (quotOf hk' j) := rfl

/-- A reading read `d` times round determines the reading it was read from. -/
theorem rep_injective {k k' : ℕ} (hk' : 0 < k') (hle : k' ≤ k) :
    Function.Injective (rep (k := k) hk' : (Fin k' → ℤ) → (Fin k → ℤ)) := by
  intro f g h
  funext i
  have hi : (i.val : ℕ) < k := by omega
  have h1 : rep (k := k) hk' f ⟨i.val, hi⟩ = f i := by
    rw [rep_apply]
    congr 1
    apply Fin.ext
    simp only [quotOf]
    rw [Nat.mod_eq_of_lt i.isLt]
  have h2 : rep (k := k) hk' g ⟨i.val, hi⟩ = g i := by
    rw [rep_apply]
    congr 1
    apply Fin.ext
    simp only [quotOf]
    rw [Nat.mod_eq_of_lt i.isLt]
  have h3 := congrFun h ⟨i.val, hi⟩
  rw [h1, h2] at h3
  exact h3

/-- Two readings read `d` times round are equal only if the readings are equal. -/
theorem rep_ne {k k' : ℕ} (hk' : 0 < k') (hle : k' ≤ k) {f g : Fin k' → ℤ} (h : f ≠ g) :
    rep (k := k) hk' f ≠ rep (k := k) hk' g :=
  fun hfg => h (rep_injective hk' hle hfg)

/-! ## The induced algorithm -/

/-- **The algorithm induced on the `m`-ring.** A robot of the `m`-ring does what the algorithm of
the `n`-ring prescribes for the view of the corresponding robot, read `d` times round. This is
the step "the quotient algorithm" of the report. -/
def induced {k k' : ℕ} (hk' : 0 < k') (hle : k' ≤ k) (A : Algo k) : Algo k' where
  decide := fun v w => A.decide (rep hk' v) (rep hk' w)
  consistent := by
    intro v w h
    have hrep : rep hk' v ≠ rep hk' w := rep_ne hk' hle h
    exact A.consistent (rep hk' v) (rep hk' w) hrep

/-! ## The projection of the `n`-ring onto the `m`-ring -/

/-- **The projection of the `n`-ring onto the `m`-ring.** It is the map `π` of the report: the node
`v` of the `n`-ring is sent to the node `v mod m` of the `m`-ring. It is the canonical ring
homomorphism from the `n`-ring to the `m`-ring. -/
def proj {n m : ℕ} (hm : 0 < m) (hmd : m ∣ n) (x : ZMod n) : ZMod m :=
  ZMod.castHom hmd (ZMod m) x

/-- The value of the projection of a node is the remainder of the value of the node. -/
theorem proj_val {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmd : m ∣ n) (x : ZMod n) :
    (proj hm hmd x).val = x.val % m := by
  letI : NeZero n := NeZero.of_pos hn
  rw [proj, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- The projection is additive. -/
theorem proj_add {n m : ℕ} (hm : 0 < m) (hmd : m ∣ n) (x y : ZMod n) :
    proj hm hmd (x + y) = proj hm hmd x + proj hm hmd y := by
  unfold proj
  rw [map_add]

/-- The projection of the opposite of a node is the opposite of the projection. -/
theorem proj_neg {n m : ℕ} (hm : 0 < m) (hmd : m ∣ n) (x : ZMod n) :
    proj hm hmd (-x) = -(proj hm hmd x) := by
  unfold proj
  rw [map_neg]

/-- The projection of zero is zero. -/
theorem proj_zero {n m : ℕ} (hm : 0 < m) (hmd : m ∣ n) : proj hm hmd (0 : ZMod n) = 0 := by
  unfold proj
  rw [map_zero]

/-- The projection of one is one. -/
theorem proj_one {n m : ℕ} (hm : 0 < m) (hmd : m ∣ n) : proj hm hmd (1 : ZMod n) = 1 := by
  unfold proj
  rw [map_one]

/-- The projection of an integer is that integer. -/
theorem proj_intCast {n m : ℕ} (hm : 0 < m) (hmd : m ∣ n) {d : ℤ} :
    proj hm hmd ((d : ℤ) : ZMod n) = ((d : ℤ) : ZMod m) := by
  unfold proj
  rw [map_intCast]

/-- The projection of a natural number, read in the `n`-ring, is that number read in the `m`-ring. -/
theorem proj_natCast {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmd : m ∣ n) (x : ℕ) :
    proj hm hmd ((x : ℕ) : ZMod n) = ((x : ℕ) : ZMod m) := by
  letI : NeZero m := NeZero.of_pos hm
  letI : NeZero n := NeZero.of_pos hn
  apply ZMod.val_injective
  rw [proj, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_natCast]
  rw [ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd (c := m) (b := n) (a := x) hmd

/-- The number of copies of the ring is positive. -/
theorem pos_d {k k' d : ℕ} (hk' : 0 < k') (hkk : k = k' * d) (hk : 0 < k) : 0 < d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [hkk, Nat.mul_zero] at hk
    exact Nat.not_lt_zero _ hk
  exact Nat.pos_of_ne_zero hd0

/-- The number of nodes of the `n`-ring is positive. -/
theorem pos_n {n m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hnm : n = m * d) : 0 < n := by
  rw [hnm]
  exact Nat.mul_pos hm hd

/-! ## The lift of a configuration -/

/-- The sum of a function over the `k` robots of the `n`-ring is `d` times the sum over the `k'`
quotient robots. -/
theorem sum_quotOf {k k' d : ℕ} (hk' : 0 < k') (hkk : k = k' * d) (f : Fin k' → ℤ) :
    (∑ j : Fin k, f (quotOf hk' j)) = d * ∑ i : Fin k', f i := by
  have hkey : d * k' = k := by rw [Nat.mul_comm, hkk]
  have hval : ∀ t : Fin d, ∀ i : Fin k',
      (finProdFinEquiv (m := d) (n := k') (t, i)).val = i.val + k' * t.val := by
    intro t i
    rfl
  have hquot : ∀ t : Fin d, ∀ i : Fin k',
      quotOf hk' (finProdFinEquiv (m := d) (n := k') (t, i)) = i := by
    intro t i
    apply Fin.ext
    simp only [quotOf]
    rw [hval, Nat.mul_comm k' t.val, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hk'), Nat.mod_eq_of_lt i.isLt]
  calc (∑ j : Fin k, f (quotOf hk' j))
      = ∑ j : Fin (d * k'), f (quotOf hk' j) := by rw [hkey]
      _ = ∑ p : Fin d × Fin k', f (quotOf hk' (finProdFinEquiv (m := d) (n := k') p)) := by
          symm
          exact Equiv.sum_comp (finProdFinEquiv (m := d) (n := k'))
            (fun j => f (quotOf hk' j))
      _ = ∑ t : Fin d, ∑ i : Fin k', f i := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro t ht
          apply Finset.sum_congr rfl
          intro i hi
          rw [hquot]
      _ = d * ∑ i : Fin k', f i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The lift of a configuration of the `m`-ring.** The robots sit on the preimages of the nodes
of the `m`-ring: the robot with quotient index `i` has `d` copies, one in each copy of the ring,
on the node `q_i + t*m`. The gaps are the gaps of the `m`-ring, read `d` times round. This is the
step "lifting starts" of the report. -/
def lift {n k m k' d : ℕ} (hk' : 0 < k') (hkk : k = k' * d) (hnm : n = m * d) (c' : Config m k') :
    Config n k where
  nodes := fun j => ((c'.nodes (quotOf hk' j)).val + (j.val / k') * m : ℕ)
  gaps := fun j => c'.gaps (quotOf hk' j)
  hsum := by
    have h1 : (∑ j : Fin k, (c'.gaps (quotOf hk' j) + 1))
        = d * (∑ i : Fin k', (c'.gaps i + 1)) := sum_quotOf hk' hkk (fun i => c'.gaps i + 1)
    have h2 : (∑ i : Fin k', (c'.gaps i + 1)) = (m : ℤ) := c'.hsum
    rw [h1, h2]
    have h3 : d * (m : ℤ) = (n : ℤ) := by
      rw [hnm]
      push_cast
      ring
    exact h3

/-- The gaps of the lift are the gaps of the quotient ring, read `d` times round. -/
theorem lift_gaps {n k m k' d : ℕ} (hk' : 0 < k') (hkk : k = k' * d) (hnm : n = m * d)
    (c' : Config m k') (j : Fin k) :
    (lift hk' hkk hnm c').gaps j = c'.gaps (quotOf hk' j) := rfl

/-- The position of a robot of the lift is the position of its quotient robot, in the copy of the
ring in which it sits. -/
theorem lift_nodes {n k m k' d : ℕ} (hk' : 0 < k') (hkk : k = k' * d) (hnm : n = m * d)
    (c' : Config m k') (j : Fin k) :
    (lift hk' hkk hnm c').nodes j
      = ((c'.nodes (quotOf hk' j)).val + (j.val / k') * m : ℕ) := rfl

/-- The position of a robot of the lift is a node of the `n`-ring. -/
theorem lift_nodes_lt {n k m k' d : ℕ} (hk' : 0 < k') (hd : 0 < d) (hkk : k = k' * d)
    (hnm : n = m * d) (hm : 0 < m) (c' : Config m k') (j : Fin k) :
    (c'.nodes (quotOf hk' j)).val + (j.val / k') * m < n := by
  letI : NeZero m := NeZero.of_pos hm
  have h1 : (c'.nodes (quotOf hk' j)).val < m := ZMod.val_lt _
  have h2 : j.val / k' < d := tOf_lt hk' hkk j
  have h3 : j.val / k' ≤ d - 1 := by omega
  have h4 : (j.val / k') * m ≤ (d - 1) * m := Nat.mul_le_mul_right m h3
  have h5 : m + (d - 1) * m = d * m := by
    have hd : Nat.succ (d - 1) = d := by omega
    rw [← hd, Nat.succ_mul]
    exact Nat.add_comm _ _
  calc (c'.nodes (quotOf hk' j)).val + (j.val / k') * m < m + (j.val / k') * m :=
        Nat.add_lt_add_right h1 _
    _ ≤ m + (d - 1) * m := Nat.add_le_add_left h4 _
    _ = d * m := h5
    _ = n := by rw [hnm, Nat.mul_comm]

/-- The position of a robot of the lift projects onto the position of its quotient robot. -/
theorem proj_lift_nodes {n k m k' d : ℕ} (hk' : 0 < k') (hd : 0 < d) (hkk : k = k' * d)
    (hnm : n = m * d) (hm : 0 < m) (c' : Config m k') (j : Fin k) :
    proj hm (by rw [hnm]; exact dvd_mul_right m d) ((lift hk' hkk hnm c').nodes j)
      = c'.nodes (quotOf hk' j) := by
  letI : NeZero m := NeZero.of_pos hm
  rw [lift_nodes, proj_natCast (pos_n hm hd hnm) hm (by rw [hnm]; exact dvd_mul_right m d)]
  have h1 : (((c'.nodes (quotOf hk' j)).val + (j.val / k') * m : ℕ) : ZMod m)
      = (((c'.nodes (quotOf hk' j)).val : ℕ) : ZMod m) := by
    rw [Nat.cast_add]
    have h2 : (((j.val / k') * m : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [h2, add_zero]
  rw [h1]
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (ZMod.val_lt (c'.nodes (quotOf hk' j)))

/-! ## The views of a lifted configuration -/

/-- **The view of a robot of the `n`-ring in a lifted configuration is the view of the
corresponding robot of the `m`-ring, read `d` times round.** This is the step "views" of the
report. -/
theorem readF_lift {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hkk : k = k' * d)
    (hnm : n = m * d) (c' : Config m k') (j s : Fin k) :
    readF hk (lift hk' hkk hnm c') j s = readF hk' c' (quotOf hk' j) (quotOf hk' s) := by
  rw [readF, lift_gaps]
  rw [quotOf_ofzidx_add hk hk' hkk]
  rfl

/-- **The counterclockwise reading of a robot of the `n`-ring in a lifted configuration is the
counterclockwise reading of the corresponding robot of the `m`-ring, read `d` times round.** -/
theorem readB_lift {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hkk : k = k' * d)
    (hnm : n = m * d) (c' : Config m k') (j s : Fin k) :
    readB hk (lift hk' hkk hnm c') j s = readB hk' c' (quotOf hk' j) (quotOf hk' s) := by
  rw [readB, rev_apply, readF_lift]
  rw [quotOf_prevFin hk hk' hkk s]
  rfl

/-! ## The displacements -/

/-- The displacement of a robot is `0`, `1` or `-1`. -/
theorem disp_mem {n k : ℕ} (hk : 0 < k) (A : Algo k) (c : Config n k) (sched : Fin k → Bool)
    (i : Fin k) : disp hk A c sched i ∈ ({0, 1, -1} : Set ℤ) := by
  unfold disp
  cases h : A.decide (readF hk c i) (readB hk c i) with
  | stay => simp
  | first =>
    by_cases h2 : readF hk c i = readB hk c i
    · simp [dirOf, h2]
    · simp [dirOf, h2]
  | second =>
    by_cases h2 : readF hk c i = readB hk c i
    · simp [dirOf, h2]
    · simp [dirOf, h2]

/-- **The displacements of a lifted configuration.** If the scheduler moves the `d` copies of a
robot together, the displacement of a robot of the `n`-ring is the displacement of the
corresponding robot of the `m`-ring. -/
theorem disp_lift {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k) (hkk : k = k' * d)
    (hnm : n = m * d) (A : Algo k) (c : Config n k) (c' : Config m k')
    (hgap : ∀ j, c.gaps j = c'.gaps (quotOf hk' j))
    (sched : Fin k → Bool) (sched' : Fin k' → Bool)
    (hsched : ∀ j, sched j = sched' (quotOf hk' j)) (j : Fin k) :
    disp hk A c sched j = disp hk' (induced hk' hle A) c' sched' (quotOf hk' j) := by
  have hviewF : readF hk c j = rep (k := k) hk' (readF hk' c' (quotOf hk' j)) := by
    funext s
    rw [readF, rep_apply, hgap]
    rw [quotOf_ofzidx_add hk hk' hkk]
    rfl
  have hviewB : readB hk c j = rep (k := k) hk' (readB hk' c' (quotOf hk' j)) := by
    funext s
    rw [readB, rev_apply, hviewF]
    rw [rep_apply, rep_apply]
    rw [quotOf_prevFin hk hk' hkk s]
    rfl
  have hdec : (induced hk' hle A).decide (readF hk' c' (quotOf hk' j))
        (readB hk' c' (quotOf hk' j))
      = A.decide (rep (k := k) hk' (readF hk' c' (quotOf hk' j)))
        (rep (k := k) hk' (readB hk' c' (quotOf hk' j))) := rfl
  unfold disp
  rw [hviewF, hviewB, hdec]
  cases h : A.decide (rep (k := k) hk' (readF hk' c' (quotOf hk' j)))
      (rep (k := k) hk' (readB hk' c' (quotOf hk' j))) with
  | stay => rfl
  | first =>
    by_cases hs : rep (k := k) hk' (readF hk' c' (quotOf hk' j))
        = rep (k := k) hk' (readB hk' c' (quotOf hk' j))
    · have hs' : readF hk' c' (quotOf hk' j) = readB hk' c' (quotOf hk' j) :=
        rep_injective hk' hle hs
      simp [h, dirOf, hs, hs', hsched j]
    · have hs' : readF hk' c' (quotOf hk' j) ≠ readB hk' c' (quotOf hk' j) := by
        intro hh
        exact hs (congrArg (rep (k := k) hk') hh)
      simp [h, dirOf, hs, hs']
  | second =>
    by_cases hs : rep (k := k) hk' (readF hk' c' (quotOf hk' j))
        = rep (k := k) hk' (readB hk' c' (quotOf hk' j))
    · have hs' : readF hk' c' (quotOf hk' j) = readB hk' c' (quotOf hk' j) :=
        rep_injective hk' hle hs
      simp [h, dirOf, hs, hs', hsched j]
    · have hs' : readF hk' c' (quotOf hk' j) ≠ readB hk' c' (quotOf hk' j) := by
        intro hh
        exact hs (congrArg (rep (k := k) hk') hh)
      simp [h, dirOf, hs, hs']

/-! ## One round -/

/-- **The gaps of a lifted configuration after one round.** The gap word of the `n`-ring is still
the gap word of the `m`-ring read `d` times round. -/
theorem step_lift_gaps {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k)
    (hkk : k = k' * d) (hnm : n = m * d) (A : Algo k) (c : Config n k) (c' : Config m k')
    (hgap : ∀ j, c.gaps j = c'.gaps (quotOf hk' j))
    (sched : Fin k → Bool) (sched' : Fin k' → Bool)
    (hsched : ∀ j, sched j = sched' (quotOf hk' j)) (j : Fin k) :
    (step hk A c sched).gaps j
      = (step hk' (induced hk' hle A) c' sched').gaps (quotOf hk' j) := by
  simp only [step]
  rw [hgap, disp_lift hk hk' hle hkk hnm A c c' hgap sched sched' hsched j,
    disp_lift hk hk' hle hkk hnm A c c' hgap sched sched' hsched (csucc hk j),
    quotOf_csucc hk hk' hkk]

/-- **The positions of a lifted configuration after one round.** The position of every robot of
the `n`-ring projects onto the position of the corresponding robot of the `m`-ring. -/
theorem step_lift_nodes {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k)
    (hkk : k = k' * d) (hnm : n = m * d) (hm : 0 < m) (hmd : m ∣ n) (A : Algo k)
    (c : Config n k) (c' : Config m k')
    (hgap : ∀ j, c.gaps j = c'.gaps (quotOf hk' j))
    (hproj : ∀ j, proj hm hmd (c.nodes j) = c'.nodes (quotOf hk' j))
    (sched : Fin k → Bool) (sched' : Fin k' → Bool)
    (hsched : ∀ j, sched j = sched' (quotOf hk' j)) (j : Fin k) :
    proj hm hmd ((step hk A c sched).nodes j)
      = (step hk' (induced hk' hle A) c' sched').nodes (quotOf hk' j) := by
  simp only [step]
  rw [proj_add hm hmd]
  rw [disp_lift hk hk' hle hkk hnm A c c' hgap sched sched' hsched j]
  rw [proj_intCast hm hmd]
  rw [hproj j]

/-! ## The lifted execution -/

/-- The run of the induced algorithm on the `m`-ring. -/
def quotRun {m k' : ℕ} (hk' : 0 < k') (A : Algo k') (c₀ : Config m k')
    (sched : ℕ → Config m k' → Fin k' → Bool) : ℕ → Config m k' :=
  fun t => (Execution.ofRun hk' A c₀ sched).conf t

/-- **The scheduler of the lifted execution.** The `d` copies of a robot of the `m`-ring are all
sent in the same direction, so that the lifted configuration stays the lift of the quotient one.
This is the step "lifting executions" of the report. -/
def liftSched {k m k' : ℕ} (hk' : 0 < k') (hle : k' ≤ k) (A : Algo k) (c₀ : Config m k')
    (sched : ℕ → Config m k' → Fin k' → Bool) (t : ℕ) (j : Fin k) : Bool :=
  sched t (quotRun hk' (induced hk' hle A) c₀ sched t) (quotOf hk' j)

/-- **The lifted execution is the lift of the quotient execution.** Two invariants are preserved
by every round: the gap word of the `n`-ring is the gap word of the `m`-ring read `d` times
round, and the position of every robot of the `n`-ring projects onto the position of the
corresponding robot of the `m`-ring. This is the step "lifting executions" of the report. -/
theorem run_lift {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k) (hkk : k = k' * d)
    (hnm : n = m * d) (hm : 0 < m) (A : Algo k) (c₀ : Config m k')
    (sched : ℕ → Config m k' → Fin k' → Bool) (t : ℕ) :
    (∀ j, (run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t).gaps j
      = (quotRun hk' (induced hk' hle A) c₀ sched t).gaps (quotOf hk' j))
    ∧ (∀ j, proj hm (by rw [hnm]; exact dvd_mul_right m d)
        ((run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t).nodes j)
      = (quotRun hk' (induced hk' hle A) c₀ sched t).nodes (quotOf hk' j)) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro j
      simp only [run, quotRun, Execution.ofRun_conf]
      exact lift_gaps hk' hkk hnm c₀ j
    · intro j
      simp only [run, quotRun, Execution.ofRun_conf]
      exact proj_lift_nodes hk' (pos_d hk' hkk hk) hkk hnm hm c₀ j
  | succ t ih =>
    rcases ih with ⟨hg, hp⟩
    refine ⟨?_, ?_⟩
    · intro j
      have hbig : run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) (t + 1)
          = step hk A (run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t)
            (fun j => liftSched hk' hle A c₀ sched t j) := by
        simp only [run]
      have hquot : quotRun hk' (induced hk' hle A) c₀ sched (t + 1)
          = step hk' (induced hk' hle A) (quotRun hk' (induced hk' hle A) c₀ sched t)
            (fun i => sched t (quotRun hk' (induced hk' hle A) c₀ sched t) i) := by
        simp only [quotRun, Execution.ofRun_conf, run]
      rw [hbig, hquot]
      exact step_lift_gaps hk hk' hle hkk hnm A
        (run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t)
        (quotRun hk' (induced hk' hle A) c₀ sched t) hg
        (fun j => liftSched hk' hle A c₀ sched t j)
        (fun i => sched t (quotRun hk' (induced hk' hle A) c₀ sched t) i) (fun _ => rfl) j
    · intro j
      have hbig : run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) (t + 1)
          = step hk A (run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t)
            (fun j => liftSched hk' hle A c₀ sched t j) := by
        simp only [run]
      have hquot : quotRun hk' (induced hk' hle A) c₀ sched (t + 1)
          = step hk' (induced hk' hle A) (quotRun hk' (induced hk' hle A) c₀ sched t)
            (fun i => sched t (quotRun hk' (induced hk' hle A) c₀ sched t) i) := by
        simp only [quotRun, Execution.ofRun_conf, run]
      rw [hbig, hquot]
      exact step_lift_nodes hk hk' hle hkk hnm hm (by rw [hnm]; exact dvd_mul_right m d) A
        (run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t)
        (quotRun hk' (induced hk' hle A) c₀ sched t) hg hp
        (fun j => liftSched hk' hle A c₀ sched t j)
        (fun i => sched t (quotRun hk' (induced hk' hle A) c₀ sched t) i) (fun _ => rfl) j

/-- **The exploration of the `n`-ring implies the exploration of the `m`-ring.** A node of the
`m`-ring is visited by a robot of the `m`-ring as soon as the corresponding node of the `n`-ring
is visited by the corresponding robot of the `n`-ring. This is one direction of the step
"conclusion" of the report (which states an "iff"); the converse is not formalised. -/
theorem explores_lift {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k)
    (hkk : k = k' * d) (hnm : n = m * d) (hm : 0 < m) (A : Algo k) (c₀ : Config m k')
    (sched : ℕ → Config m k' → Fin k' → Bool)
    (hexp : ExploresPerpetually (Execution.ofRun hk A (lift hk' hkk hnm c₀)
      (fun t _ j => liftSched hk' hle A c₀ sched t j))) :
    ExploresPerpetually (Execution.ofRun hk' (induced hk' hle A) c₀ sched) := by
  letI : NeZero m := NeZero.of_pos hm
  have hd : 0 < d := pos_d hk' hkk hk
  have hmd : m ∣ n := by rw [hnm]; exact dvd_mul_right m d
  have hn : 0 < n := pos_n hm hd hnm
  intro y t i
  have hjv : (i.val : ℕ) < k := by omega
  have hquotj : quotOf hk' ⟨i.val, hjv⟩ = i := by
    apply Fin.ext
    simp only [quotOf]
    rw [Nat.mod_eq_of_lt i.isLt]
  obtain ⟨t', ht', hnode⟩ :=
    hexp ((y.val : ℕ) : ZMod n) t ⟨i.val, hjv⟩
  rw [Execution.ofRun_conf] at hnode
  have hrun := run_lift hk hk' hle hkk hnm hm A c₀ sched t'
  have hproj : proj hm hmd
      ((run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t').nodes
        ⟨i.val, hjv⟩)
      = (quotRun hk' (induced hk' hle A) c₀ sched t').nodes i := by
    rw [hrun.2 ⟨i.val, hjv⟩, hquotj]
  have hx : proj hm hmd ((y.val : ℕ) : ZMod n) = y := by
    rw [proj_natCast hn hm hmd]
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (ZMod.val_lt y)
  refine ⟨t', ht', ?_⟩
  have h2 : proj hm hmd
      ((run hk A (lift hk' hkk hnm c₀) (fun t _ j => liftSched hk' hle A c₀ sched t j) t').nodes
        ⟨i.val, hjv⟩)
      = y := by
    rw [hnode]
    exact hx
  exact hproj.symm.trans h2

/-! ## The quotient lemma -/

/-- **The quotient lemma (the exploration part of Lemma Q of the report).** If no algorithm lets `k/d` robots explore
the `(n/d)`-ring (from any start, and whatever the adversary does), then no algorithm lets `k`
robots explore the `n`-ring (from any start, and whatever the adversary does).

The hypothesis is the negation of the existence of an algorithm that explores the quotient ring
from every start; the conclusion is the negation of the existence of an algorithm that explores
the `n`-ring from every start. Exploration here is `ExploresPerpetually` only (every robot
visits every node infinitely often), in the library's full-visibility FSYNC model; the exclusivity
part of the goal is not transferred (see the module docstring, "What is formalised, and what is
not"). This is therefore not Lemma Q of the report as stated there (terminating exploration with
towers under SSYNC), but the exploration part of the goal in the model of the library. -/
theorem quotient_lemma {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k)
    (hkk : k = k' * d) (hnm : n = m * d) (hm : 0 < m) (A : Algo k)
    (hquot : ∀ A' : Algo k', ∃ c₀ : Config m k', ∃ sched : ℕ → Config m k' → Fin k' → Bool,
        ¬ ExploresPerpetually (Execution.ofRun hk' A' c₀ sched)) :
    ∃ c₀ : Config n k, ∃ sched : ℕ → Config n k → Fin k → Bool,
        ¬ ExploresPerpetually (Execution.ofRun hk A c₀ sched) := by
  obtain ⟨c₀', sched', hbad⟩ := hquot (induced hk' hle A)
  refine ⟨lift hk' hkk hnm c₀', fun t _ j => liftSched hk' hle A c₀' sched' t j, ?_⟩
  intro hexp
  exact hbad (explores_lift hk hk' hle hkk hnm hm A c₀' sched' hexp)

/-- **The quotient lemma, contraposed.** If some algorithm lets `k` robots explore the `n`-ring
from every start, then some algorithm lets `k/d` robots explore the `(n/d)`-ring from every start.
This is the form in which the report uses the lemma; as for `quotient_lemma`, exploration is
`ExploresPerpetually` only (the exclusivity part of the goal is not transferred), in the library's
full-visibility FSYNC model, so it is not Lemma Q of the report as stated there. -/
theorem quotient_lemma' {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k)
    (hkk : k = k' * d) (hnm : n = m * d) (hm : 0 < m)
    (h : ∃ A : Algo k, ∀ c₀ : Config n k, ∀ sched : ℕ → Config n k → Fin k → Bool,
        ExploresPerpetually (Execution.ofRun hk A c₀ sched)) :
    ∃ A' : Algo k', ∀ c₀ : Config m k', ∀ sched : ℕ → Config m k' → Fin k' → Bool,
        ExploresPerpetually (Execution.ofRun hk' A' c₀ sched) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨induced hk' hle A, ?_⟩
  intro c₀' sched'
  exact explores_lift hk hk' hle hkk hnm hm A c₀' sched' (hA (lift hk' hkk hnm c₀')
    (fun t _ j => liftSched hk' hle A c₀' sched' t j))

/-! ## The consequence for the evenly spaced start -/

/-- **The evenly spaced execution does not explore the ring.** This is the part of
`RingExclusiveLowerBounds.no_perpetual_exploration_evenlySpaced` that concerns the exploration:
the library's statement is about *exclusive* exploration, and the exclusivity of the execution is
not needed here. The adversary sends all the robots clockwise in the even rounds and
counterclockwise in the odd ones, so every robot oscillates between two nodes, and no node but
those two is ever visited. -/
theorem no_exploration_evenlySpaced {n k : ℕ} (hk : 0 < k) (hn : 3 ≤ n) (hdiv : k ∣ n)
    (hlt : k < n) (A : Algo k) :
    ¬ ExploresPerpetually
        (Execution.ofRun hk A (evenlySpaced n k hk (n / k) (Nat.mul_div_cancel' hdiv)) evenSched) := by
  have hm : k * (n / k) = n := Nat.mul_div_cancel' hdiv
  set m := n / k with hmdef
  have hm' : k * m = n := by rw [hmdef]; exact hm
  set c₀ : Config n k := evenlySpaced n k hk m hm' with hc₀
  by_cases hstay : evenAct hk m hm' A = .stay
  · -- the robots never move
    intro hexp
    have hnodes : ∀ t, (run hk A c₀ evenSched t).nodes (robot0 hk) = 0 := by
      intro t
      have h1 := (run_stay hk m hm' A hstay t).1 (robot0 hk)
      rw [← hc₀] at h1
      norm_num [robot0] at h1
      exact h1
    obtain ⟨hx0, hx1⟩ := zmod_two_ne hn
    obtain ⟨t', ht', hnode⟩ := hexp ((2 : ℕ) : ZMod n) 0 (robot0 hk)
    rw [Execution.ofRun_conf] at hnode
    rw [hnodes t'] at hnode
    exact hx0 hnode.symm
  · -- the robots oscillate between two nodes
    intro hexp
    have hnodes : ∀ t, (run hk A c₀ evenSched t).nodes (robot0 hk) = 0
        ∨ (run hk A c₀ evenSched t).nodes (robot0 hk) = 1 := by
      intro t
      have h1 := (run_move hk m hm' A hstay t).1 (robot0 hk)
      rw [← hc₀] at h1
      norm_num [robot0] at h1
      rcases evenShift_range t with h2 | h2
      · left
        rw [h2] at h1
        norm_num at h1
        exact h1
      · right
        rw [h2] at h1
        norm_num at h1
        exact h1
    obtain ⟨hx0, hx1⟩ := zmod_two_ne hn
    obtain ⟨t', ht', hnode⟩ := hexp ((2 : ℕ) : ZMod n) 0 (robot0 hk)
    rw [Execution.ofRun_conf] at hnode
    rcases hnodes t' with h2 | h2
    · exact hx0 ((h2.symm.trans hnode).symm)
    · exact hx1 ((h2.symm.trans hnode).symm)

/-- **The quotient lemma, applied to the evenly spaced start.** If `k'` divides `n/d` and
`k' < n/d`, then the `(n/d)`-ring cannot be explored by `k'` robots (the evenly spaced start is a
counterexample, by `no_exploration_evenlySpaced`), and therefore the `n`-ring cannot be explored
by `k` robots. This is `quotient_lemma` applied to that one start; it is not the corollary
`gcd(n, k) ≥ k/3` of the report, which is not formalised. -/
theorem no_exploration_quotient {n k m k' d : ℕ} (hk : 0 < k) (hk' : 0 < k') (hle : k' ≤ k)
    (hkk : k = k' * d) (hnm : n = m * d) (hm : 0 < m) (A : Algo k)
    (hdiv : k' ∣ m) (hlt : k' < m) (hn : 3 ≤ m) :
    ∃ c₀ : Config n k, ∃ sched : ℕ → Config n k → Fin k → Bool,
        ¬ ExploresPerpetually (Execution.ofRun hk A c₀ sched) := by
  have hquot : ∀ A' : Algo k', ∃ c₀ : Config m k', ∃ sched : ℕ → Config m k' → Fin k' → Bool,
      ¬ ExploresPerpetually (Execution.ofRun hk' A' c₀ sched) := by
    intro A'
    refine ⟨evenlySpaced m k' hk' (m / k') (Nat.mul_div_cancel' hdiv), evenSched, ?_⟩
    exact no_exploration_evenlySpaced hk' hn hdiv hlt A'
  exact quotient_lemma hk hk' hle hkk hnm hm A hquot

end MobilityMatters.Theorems.RingExclusiveMultiple10
