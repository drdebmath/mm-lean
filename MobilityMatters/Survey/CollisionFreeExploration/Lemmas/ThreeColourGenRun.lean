module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourAlgo
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenApproach
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenSeek
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenSignal
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenTravel
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenExplore

@[expose] public section

/-!
# Collision-free exploration with three pebble colours: the run, general case

Hub task 494 (split), lemma file of the family `collision-free-exploration`
([Das2025Collisionfree] §2.2, Theorem 2.2, p. 28; time: remark of §2.3, p. 29). With the
pebbles meeting `GenOk` for X on `x = start a` and Y on `y = start b`, the run of
`ThreeColourAlgo.algo3` solves the instance and no agent moves `64 (n + Δ^D)` rounds after the
later wake-up.

Timeline (hub task 494 notes; checked by simulation). X never moves before its trigger
(presence, absence, absence), which only Y's one round on `a` followed by `b` causes (Y's probes
give single absences). Y: `E(y)` (`eWalk_hit`) or the seeking P-travel to `b ∉ N[x]`; waits on
`b`; X's probe of all ports of `x` passes `a`, so Y senses it; Y holds `2 n`, retraces
(`eWalk_stack`) and travels `P` (scan direction = colour, `GenOk.dir`; cost `GenOk.cost`) to
`z`, not a neighbour of `x` (`GenOk.far`), and stops, all before X's rest of `16 n` rounds ends;
X runs `E(x)` to the pebble `3` (`GenOk.e_stop`), never on `z`, and stops. Coverage: Y visits
`P`, X every other node. Time: `E(y)` and `E(x)` at most `16 Δ^D + 1` each, the rest `O(n)`.

Hub task 654 split the run into four phases, proved by five lemmas (subtasks 662-666, the
approach having two cases) over the context `GenContext` of `ThreeColourGenApproach`: Y's approach
(`gen_approach_far` by `E(y)`, `gen_approach_near` by the seeking P-travel), the signal
(`gen_signal`: oscillation, X's trigger and probe, Y's hold), Y's travel to `z` (`gen_travel`) and
X's exploration (`gen_explore`). `gen_facts` chains the four phases (rounds `t1 ≤ t2 ≤ t3 ≤ t4`)
and proves `t4 ≤ lastWake + 64 (n + Δ^D)`. Adding the phase bounds by hand gives about
`32 Δ^D + 41 n + 12` rounds after `lastWake`; that figure is an informal count, not a Lean
statement.

| source | Lean name | status |
|---|---|---|
| the four phases chained (safety, coverage, stopping by `lastWake + 64 (n + Δ^D)`) | `gen_facts` | PROVED (from the phase lemmas of subtasks 662-666, all sorry-free) |
| the run, general case | `gen_run` | PROVED (lemma for Theorem 2.2; the pebble placement `GenOk` is a hypothesis, supplied by #653) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenRun

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo

open ThreeColourGenApproach ThreeColourGenSeek ThreeColourGenSignal ThreeColourGenTravel
  ThreeColourGenExplore in
/-- The four phases chained: safety on every round, coverage, and both agents stopped by
round `lastWake + 64 (n + Δ ^ D)`. -/
theorem gen_facts (C : GenContext) :
    (∀ t, C.node t C.a ≠ C.node t C.b) ∧
      (∀ v, ∃ t i, C.node t i = v) ∧
      ∀ i, (C.state (lastWake C.w + 64 * (C.w.g.n + dd C.w.g)) i).stopped = true := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hLa : C.w.wake C.a ≤ lastWake C.w := Finset.le_sup (f := C.w.wake) (Finset.mem_univ _)
  have hLb : C.w.wake C.b ≤ lastWake C.w := Finset.le_sup (f := C.w.wake) (Finset.mem_univ _)
  obtain ⟨t1, bn, an, ap, cont, ht1, hA⟩ : ∃ t1 bn an ap cont,
      t1 ≤ C.w.wake C.b + 16 * dd C.w.g + 7 * C.w.g.n + 4 ∧ Approached C t1 bn an ap cont := by
    by_cases hadj : Adj C.w.g C.y C.x
    · obtain ⟨t1, bn, an, ap, cont, h1, h2⟩ := gen_approach_near C hadj
      exact ⟨t1, bn, an, ap, cont, by omega, h2⟩
    · obtain ⟨t1, bn, an, ap, cont, h1, h2⟩ := gen_approach_far C hadj
      exact ⟨t1, bn, an, ap, cont, by omega, h2⟩
  obtain ⟨t2, c, h12, ht2, hc, hsafe2, hwa2, hx2, hxs2, hxm2, hy2, hys2, hym2⟩ :=
    gen_signal C hA
  have hwb1 := hA.1
  obtain ⟨t3, h23, ht3, hsafe3, hcovP, hz3, hys3, hxs3, hxm3⟩ :=
    gen_travel C hA.2.1 (by omega) hwa2 (by omega) ⟨hx2, hxs2, hxm2⟩ ⟨hy2, hys2, hym2⟩
  obtain ⟨t4, h34, ht4, hxs4, hnotP, hcovX⟩ :=
    gen_explore C (c := t3 - t2) (by omega) (by omega) ⟨(hsafe3 t3 h23 le_rfl).1, hxs3, hxm3⟩
  have hfix : ∀ (i : Fin C.w.k) (t0 t : ℕ), (C.state t0 i).stopped = true → t0 ≤ t →
      C.state t i = C.state t0 i := by
    intro i t0 t hs ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact run_add_of_stopped ax algo3 C.w t0 i hs s
  have hL : t4 ≤ lastWake C.w + 64 * (C.w.g.n + dd C.w.g) := by
    have hm : max t1 (C.w.wake C.a) ≤ lastWake C.w + 16 * dd C.w.g + 7 * C.w.g.n + 4 :=
      max_le (by omega) (by omega)
    omega
  refine ⟨fun t => ?_, fun v => ?_, fun i => ?_⟩
  · by_cases h1 : t ≤ t1
    · obtain ⟨hxa, hyb⟩ := hA.2.2.1 t h1
      rw [hxa]
      exact fun he => hyb he.symm
    by_cases h2 : t ≤ t2
    · exact (hsafe2 t (by omega) h2).1
    by_cases h3 : t ≤ t3
    · obtain ⟨hxa, hyb⟩ := hsafe3 t (by omega) h3
      rw [hxa]
      exact fun he => hyb he.symm
    · have hyz : C.node t C.b = C.z := by
        change (C.state t C.b).pos = _
        rw [hfix C.b t3 t hys3 (by omega)]
        exact hz3
      rw [hyz]
      exact hnotP t (by omega)
  · by_cases hv : v ∈ C.P
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
      by_cases hcase : cont = none → ∀ i, C.P[i + 1]? = some bn → i < j
      · obtain ⟨t, ht⟩ := hcovP j v hj hcase
        exact ⟨t, C.b, ht⟩
      · push Not at hcase
        obtain ⟨hcont, i, hi, hle⟩ := hcase
        obtain ⟨t, ht⟩ := hA.2.2.2.2.2.2.2 hcont i j v hi hj hle
        exact ⟨t, C.b, ht⟩
    · obtain ⟨t, ht⟩ := hcovX v hv
      exact ⟨t, C.a, ht⟩
  · rcases C.two i with rfl | rfl
    · rw [hfix C.a t4 _ hxs4 hL]
      exact hxs4
    · rw [hfix C.b t3 _ hys3 (by omega)]
      exact hys3

/-- **The run in the general case** solves the instance and settles within `64 (n + Δ ^ D)`
rounds after the later wake-up. -/
theorem gen_run (w : CFInstance) (hw : WellFormed ax w) (a b : Fin w.k) (hab : a ≠ b)
    (P : List (Fin w.g.n)) (h : GenOk w.g (pebbles algo3 w) (w.start a) (w.start b) P) :
    Solves ax algo3 w ∧ SettledBy ax algo3 w (64 * (w.g.n + dd w.g)) := by
  let C : ThreeColourGenApproach.GenContext := ⟨w, hw, a, b, hab, P, h⟩
  obtain ⟨hsafe, hcov, hstop⟩ := gen_facts C
  refine ⟨⟨?_, ?_, ?_⟩, settledBy_of_stoppedBy ax algo3 w hstop⟩
  · intro t i j hij
    rcases C.two i with hi | hi <;> rcases C.two j with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi, hj]
      exact hsafe t
    · rw [hi, hj]
      exact (hsafe t).symm
    · exact (hij (hi.trans hj.symm)).elim
  · exact hcov
  · intro i
    exact ⟨lastWake w + 64 * (w.g.n + dd w.g), hstop i, by intro he; cases he⟩

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenRun
