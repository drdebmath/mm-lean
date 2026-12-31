module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourAlgo
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourStarScan
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourStarSignal
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourStarProbe

@[expose] public section

/-!
# Collision-free exploration with three pebble colours: the run, star case

Hub task 494 (split), lemma file of the family `collision-free-exploration`
([Das2025Collisionfree] §2.2, Theorem 2.2, p. 28). With the pebbles meeting `StarOk` for X on
`x = start a` and Y on `y = start b` (`y` of degree `n - 1`), the run of
`ThreeColourAlgo.algo3` solves the instance and no agent moves `64 (n + Δ^D)` rounds after the
later wake-up.

Timeline. Case b (`x` also of degree `n - 1`): X stops at once; Y scans every neighbour of
`y` but `x` (the pebble `1` before `x` in its scan order skips it), finds no `b` and stops on
`y`. Case a: Y scans the same way (X waits on `x`: Y's probes give single absences), moves to
`b`; X is triggered (presence while Y is on `y`, absence twice on `b`), probes every port of `x`
(not `b`), passing `y`, a neighbour of `b`, so Y senses it and stops on `b`; X rests and stops at
once on its pebble `3`. Coverage: Y visits every node but `x`.

| source | Lean name | status |
|---|---|---|
| Thm 2.2, the run, star case (p. 28) | `star_run` | PROVED (via `ThreeColourStarScan`, `ThreeColourStarSignal`, `ThreeColourStarProbe`; lemma of the protocol, the bound `64 (n + Δ^D)` is the brief's O(n) budget) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarRun

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo

open ThreeColourStarScan in
/-- A stopped agent never changes: if agent `i` is stopped at round `s` and `s ≤ t`, its state at round `t` equals its state at round `s`. -/
private theorem stopped_state (C : StarContext) (i : Fin C.w.k) {s t : ℕ}
    (hst : s ≤ t) (hs : (C.state s i).stopped = true) :
    C.state t i = C.state s i := by
  rw [show t = s + (t - s) by omega]
  exact run_add_of_stopped ax algo3 C.w s i hs _

open ThreeColourStarScan in
/-- Star case b, where `x` has degree `n - 1` and its pebble is `0` or `3`. Agent `a` never leaves `x`, and it is stopped one round after its wake-up (its first transition is `halt, stop`). -/
private theorem full_start_stops (C : StarContext) (hfull : C.w.g.deg C.x + 1 = C.w.g.n)
    (hc : C.peb C.x = 0 ∨ C.peb C.x = 3) :
    (∀ t, C.node t C.a = C.x) ∧ (C.state (C.w.wake C.a + 1) C.a).stopped = true := by
  let s := C.w.wake C.a
  have hs := C.beforeWake C.a (t := s) le_rfl
  have hm : C.memory s C.a = .init := by rw [StarContext.memory, hs]; rfl
  have hvp : (C.view s C.a).pebble = C.peb C.x := by
    change C.peb (C.state s C.a).pos = _
    rw [hs]
  have hvd : (C.view s C.a).deg = C.w.g.deg C.x := by
    change C.w.g.deg (C.state s C.a).pos = _
    rw [hs]
  have htr : tr C.w.g.n (C.memory s C.a) (C.view s C.a) = (.halt, .stop) := by
    rcases hc with hc | hc <;> simp [tr, hm, hvp, hvd, hc, hfull]
  have hr := C.awakeStep s C.a le_rfl (by rw [hs])
  rw [htr] at hr
  have hstop : (C.state (s + 1) C.a).stopped = true := by rw [hr]; rfl
  refine ⟨fun t => ?_, hstop⟩
  change (C.state t C.a).pos = C.x
  by_cases ht : t ≤ s
  · rw [C.beforeWake C.a ht]
  · rw [stopped_state C C.a (by omega : s + 1 ≤ t) hstop, hr, hs]
    rfl

open ThreeColourStarScan in
/-- Because `y` has degree `n - 1`, every node `v ≠ y` is the neighbour of `y` at some port `i < deg y`. This holds because the neighbour map on ports is injective and its image is all nodes but `y`. -/
private theorem scan_surjective (C : StarContext) (v : Fin C.w.g.n) (hv : v ≠ C.y) :
    ∃ i, i < C.w.g.deg C.y ∧ C.neighbour i = v := by
  classical
  let f : Fin (C.w.g.deg C.y) → Fin C.w.g.n := fun i => C.neighbour i
  have hf : Function.Injective f := by
    intro i j hij
    have he := C.hw.1.2.2 C.y (C.port i) (C.port j) (C.port_lt i.isLt) (C.port_lt j.isLt) hij
    exact Fin.ext (C.port_injective i.isLt j.isLt he)
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase C.y := by
    intro z hz
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr
      ⟨he ▸ C.hw.1.2.1 C.y (C.port i) (C.port_lt i.isLt), Finset.mem_univ z⟩
  have heq : Finset.univ.image f = Finset.univ.erase C.y := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hfull : C.w.g.deg C.y + 1 = C.w.g.n := C.placement.y_full
    omega
  have hmem : v ∈ Finset.univ.image f := by rw [heq]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, i.isLt, hi⟩

open ThreeColourStarScan ThreeColourStarSignal ThreeColourStarProbe in
/-- The three facts behind `star_run`, by cases on the placement (case b: `x` full; case a: the signalling route through `b`). First, `a` and `b` are never on the same node. Second, `b` visits the neighbour of `y` at every port other than `iq`. Third, both agents are stopped within `64 (n + Δ^D)` rounds after the last wake-up. -/
private theorem star_run_facts (C : StarContext) :
    (∀ t, C.node t C.a ≠ C.node t C.b) ∧
    (∀ i, i < C.w.g.deg C.y → i ≠ C.iq → ∃ t, C.node t C.b = C.neighbour i) ∧
    StoppedBy ax algo3 C.w (64 * (C.w.g.n + dd C.w.g)) := by
  let limit := lastWake C.w + 64 * (C.w.g.n + dd C.w.g)
  have hwa : C.w.wake C.a ≤ lastWake C.w := Finset.le_sup (Finset.mem_univ _)
  have hwb : C.w.wake C.b ≤ lastWake C.w := Finset.le_sup (Finset.mem_univ _)
  have hyfull : C.w.g.deg C.y + 1 = C.w.g.n := C.placement.y_full
  have hybound : C.scanEnd ≤ lastWake C.w + 2 * C.w.g.n + 1 := by
    unfold StarContext.scanEnd
    omega
  have deadline {s : ℕ} (hs : s ≤ limit) (i : Fin C.w.k)
      (hstop : (C.state s i).stopped = true) : (C.state limit i).stopped = true :=
    (congrArg AState.stopped (stopped_state C i hs hstop)).trans hstop
  rcases C.placement.cases with ⟨hfull, hxcol, hclear⟩ | ⟨hdegree, hxcol, ib, hil, hskip, hcol, hnonadj, hclear⟩
  · have hmark i (hi : i < C.w.g.deg C.y) (hne : i ≠ C.iq) :
        (C.peb (C.neighbour i) = 2 ∨ C.peb (C.neighbour i) = 3) ↔ (none : Option ℕ) = some i := by
      obtain ⟨hn2, hn3⟩ := hclear i hi hne
      simp [hn2, hn3]
    obtain ⟨hpref, hcover, hy, _⟩ := star_scan C none hmark (by intro i hi; cases hi) hxcol
    obtain ⟨hxpos, hxstop⟩ := full_start_stops C hfull hxcol
    refine ⟨?_, fun i hi hne => ?_, ?_⟩
    · intro t ht
      by_cases ht' : t ≤ C.scanEnd
      · exact (hpref t ht').2 (ht.symm.trans (hpref t ht').1)
      · have hb : C.node t C.b = C.y :=
          (congrArg AState.pos (stopped_state C C.b (by omega) hy.2)).trans hy.1
        exact C.x_ne_y ((hxpos t).symm.trans (ht.trans hb))
    · obtain ⟨t, _, ht⟩ := hcover i hi hne
      exact ⟨t, ht⟩
    · intro i
      change (C.state limit i).stopped = true
      rcases C.two i with rfl | rfl
      · exact deadline (by dsimp [limit]; omega) C.a hxstop
      · exact deadline (by dsimp [limit]; omega) C.b hy.2
  · have hmark i (hi : i < C.w.g.deg C.y) (hne : i ≠ C.iq) :
        (C.peb (C.neighbour i) = 2 ∨ C.peb (C.neighbour i) = 3) ↔ some ib = some i := by
      by_cases hei : i = ib
      · subst i
        exact ⟨fun _ => rfl, fun _ => hcol⟩
      · obtain ⟨hn2, hn3⟩ := hclear i hi hne hei
        simp [hn2, hn3, Ne.symm hei]
    have hvalid i (hi : some ib = some i) : i < C.w.g.deg C.y ∧ i ≠ C.iq := by
      have he := Option.some.inj hi
      subst i
      exact ⟨hil, hskip⟩
    obtain ⟨hpref, hcover, hy, hxwait⟩ := star_scan C (some ib) hmark hvalid (Or.inr hxcol)
    have hport := C.port_lt hil
    have hsafe := C.scan_ne_x hil hskip
    obtain ⟨r, hsr, hrbound, hmid, hwake, hactive, hmem, hpark⟩ :=
      star_signal C hport hsafe hnonadj hdegree hxcol (hpref C.scanEnd le_rfl).1
        (hxwait hdegree) hy
    obtain ⟨hsafe', hxstop, hystop⟩ := star_probe C hport hsafe hnonadj hxcol
      (hmid r hsr le_rfl).1 hwake hactive hmem hpark
    refine ⟨?_, fun i hi hne => ?_, ?_⟩
    · intro t
      by_cases ht : r ≤ t
      · exact hsafe' t ht
      · have ⟨hx, hy⟩ : C.node t C.a = C.x ∧ C.node t C.b ≠ C.x := by
          by_cases ht' : t ≤ C.scanEnd
          · exact hpref t ht'
          · exact hmid t (by omega) (by omega)
        exact fun he => hy (he.symm.trans hx)
    · obtain ⟨t, _, ht⟩ := hcover i hi hne
      exact ⟨t, ht⟩
    · have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
      have hmax : max C.scanEnd (C.w.wake C.a) ≤ lastWake C.w + 2 * C.w.g.n + 1 :=
        max_le hybound (by omega)
      have hbound : r + 20 * C.w.g.n + 4 ≤ limit := by dsimp [limit]; omega
      intro i
      change (C.state limit i).stopped = true
      rcases C.two i with rfl | rfl
      · exact deadline hbound C.a hxstop
      · exact deadline hbound C.b hystop

/-- **The run in the star case** solves the instance and settles within `64 (n + Δ ^ D)`
rounds after the later wake-up. -/
theorem star_run (w : CFInstance) (hw : WellFormed ax w) (a b : Fin w.k) (hab : a ≠ b)
    (iq : ℕ) (h : StarOk w.g (pebbles algo3 w) (w.start a) (w.start b) iq) :
    Solves ax algo3 w ∧ SettledBy ax algo3 w (64 * (w.g.n + dd w.g)) := by
  let C : ThreeColourStarScan.StarContext := ⟨w, hw, a, b, hab, iq, h⟩
  obtain ⟨hsafe, hscan, hstop⟩ := star_run_facts C
  refine ⟨⟨?_, ?_, ?_⟩, settledBy_of_stoppedBy ax algo3 w hstop⟩
  · intro t i j hij
    rcases C.two i with hi | hi <;> rcases C.two j with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi, hj]
      exact hsafe t
    · rw [hi, hj]
      exact (hsafe t).symm
    · exact (hij (hi.trans hj.symm)).elim
  · change ∀ v, ∃ t i, C.node t i = v
    intro v
    by_cases hx : v = C.x
    · exact ⟨0, C.a, hx.symm⟩
    by_cases hy : v = C.y
    · exact ⟨0, C.b, hy.symm⟩
    obtain ⟨i, hi, hhit⟩ := scan_surjective C v hy
    have hne : i ≠ C.iq := by
      intro he
      subst i
      exact hx (hhit.symm.trans C.placement.iq_x)
    obtain ⟨t, ht⟩ := hscan i hi hne
    exact ⟨t, C.b, ht.trans hhit⟩
  · intro i
    exact ⟨lastWake w + 64 * (w.g.n + dd w.g), hstop i, by intro he; cases he⟩

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarRun
