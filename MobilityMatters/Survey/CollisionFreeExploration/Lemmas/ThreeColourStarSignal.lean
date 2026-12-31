module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourStarScan

@[expose] public section

/-!
# The wake-up signal in the three-colour star case

Das2025Collisionfree §2.2 (p. 9, Phase 2), adapted to the machine `tr`.
The visits of Y to its start node signal its wake-up to X.

From `StarParked C q 0 s`, Y waits `4n` rounds on the marked node `nbr y q` (never adjacent to
`x`) and returns to `y` (adjacent to `x` through the port of scan index `iq`) for one round,
period `4n + 1`. X, still on `x`, sees presence exactly in the rounds Y spends on `y`. If X is
already awake with last presence bit `true`, it is triggered in the next round. If X is asleep,
its first view comes at its wake round; it sees no presence until Y's first home visit at or
after that round (within `4n` rounds), and two rounds later it holds `xWait true false` with Y
parked with count `1`. Only the definitions and the proved one-round lemmas of
`ThreeColourStarScan` are used, not `star_scan`.

| source | Lean name | status |
|---|---|---|
| Phase 2, the signal from Y to X | `star_signal` | PROVED (lemma of the run of `algo3`, star case, arbitrary wake rounds) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarSignal

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarScan

/-- Y on its start node between two waits on the marked node behind port `q`. -/
def StarHome (C : StarContext) (q t : ℕ) : Prop :=
  C.node t C.b = C.y ∧ (C.state t C.b).stopped = false ∧ C.memory t C.b = .stY q ∧
    C.w.wake C.b ≤ t

/-- The conclusion of `star_signal` from round `s`. -/
def SignalGoal (C : StarContext) (q s : ℕ) : Prop :=
  ∃ r, s ≤ r ∧ r ≤ max s (C.w.wake C.a) + 4 * C.w.g.n + 4 ∧
      (∀ t, s ≤ t → t ≤ r → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧
      C.w.wake C.a ≤ r ∧ (C.state r C.a).stopped = false ∧
      C.memory r C.a = .xWait true false ∧ StarParked C q 1 r

/-- Adjacency in the graph of `C` is symmetric: a port from `u` to `v` has a back port from `v` to `u`. -/
theorem adj_symm (C : StarContext) {u v : Fin C.w.g.n} (h : Adj C.w.g u v) : Adj C.w.g v u := by
  unfold Adj at h ⊢
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨C.w.g.back u p, (C.hw.1.1 u p hp).1, (C.hw.1.1 u p hp).2.1⟩

/-- If the marked node `nbr y q` is not adjacent to `x`, X on `x` and Y on that marked node, then X sees no presence. -/
theorem presX_m (C : StarContext) {q t : ℕ} (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hx : C.node t C.a = C.x) (hy : C.node t C.b = C.w.g.nbr C.y q) :
    (C.view t C.a).presence = false := by
  cases h : (C.view t C.a).presence
  · rfl
  · have h' := (C.presence t C.a C.b C.hab).1 h
    rw [hx, hy] at h'
    exact absurd (adj_symm C h') hnadj

/-- If X is on `x` and Y on its start node `y`, X sees presence, since `y` is adjacent to `x` through the port of scan index `iq`. -/
theorem presX_y (C : StarContext) {t : ℕ} (hx : C.node t C.a = C.x) (hy : C.node t C.b = C.y) :
    (C.view t C.a).presence = true := by
  rw [C.presence t C.a C.b C.hab, hx, hy]
  apply adj_symm C
  unfold Adj
  exact ⟨C.port C.iq, C.port_lt C.placement.iq_lt, C.placement.iq_x⟩

/-- If the marked node `nbr y q` is not adjacent to `x`, X is on `x` and Y is parked there (`StarParked`), then Y sees no presence. -/
theorem presY_false (C : StarContext) {q c t : ℕ} (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hx : C.node t C.a = C.x) (hp : StarParked C q c t) : (C.view t C.b).presence = false := by
  cases h : (C.view t C.b).presence
  · rfl
  · have h' := (C.presence t C.b C.a C.hab.symm).1 h
    rw [hp.1, hx] at h'
    exact absurd h' hnadj

/-- If the marked node `nbr y q` differs from `x`, a parked Y is not on `x`. -/
theorem parked_ne (C : StarContext) {q c t : ℕ} (hneq : C.w.g.nbr C.y q ≠ C.x)
    (hp : StarParked C q c t) : C.node t C.b ≠ C.x :=
  fun h => hneq (hp.1.symm.trans h)

/-- Y on its start node `y` (`StarHome`) is not on `x`, because `x` and `y` are distinct. -/
theorem home_ne (C : StarContext) {q t : ℕ} (hh : StarHome C q t) : C.node t C.b ≠ C.x :=
  fun h => C.x_ne_y (hh.1.symm.trans h).symm

/-- Y waits one more round on the marked node. -/
theorem park_step (C : StarContext) {q c t : ℕ} (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hx : C.node t C.a = C.x) (hp : StarParked C q c t) (hc : c + 1 < 4 * C.w.g.n) :
    StarParked C q (c + 1) (t + 1) := by
  have hpres := presY_false C hnadj hx hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have htr : tr C.w.g.n (.stOsc c q) (C.view t C.b) = (.stOsc (c + 1) q, .stay) := by
    simp [tr, hpres, hc]
  have hst := C.awakeStep t C.b h5 h2
  have hmem := C.memoryStep t C.b h5 h2
  rw [h4, htr] at hst hmem
  refine ⟨?_, ?_, ?_, hmem, by omega⟩
  · change (C.state (t + 1) C.b).pos = _
    rw [hst]; exact h1
  · rw [hst]; rfl
  · rw [hst]; exact h3

/-- After `4n` rounds of waiting Y returns to its start node. -/
theorem park_home (C : StarContext) {q c t : ℕ} (hq : q < C.w.g.deg C.y)
    (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hx : C.node t C.a = C.x) (hp : StarParked C q c t) (hc : ¬ c + 1 < 4 * C.w.g.n) :
    StarHome C q (t + 1) := by
  have hpres := presY_false C hnadj hx hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have hent : (C.view t C.b).entry = some (C.w.g.back C.y q) := h3
  have htr : tr C.w.g.n (.stOsc c q) (C.view t C.b) = (.stY q, .move (C.w.g.back C.y q)) := by
    simp [tr, hpres, hent, hc]
  have hports := C.hw.1.1 C.y q hq
  have hst := C.awakeStep t C.b h5 h2
  have hmem := C.memoryStep t C.b h5 h2
  rw [h4, htr] at hst hmem
  have h1' : (C.state t C.b).pos = C.w.g.nbr C.y q := h1
  refine ⟨?_, ?_, hmem, by omega⟩
  · change (C.state (t + 1) C.b).pos = _
    rw [hst]
    simp only [applyAct, CFGraph.after, h1', hports.1, ite_true, hports.2.1]
  · rw [hst]; rfl

/-- From its start node Y goes back to the marked node, with count `0`. -/
theorem home_park (C : StarContext) {q t : ℕ} (hq : q < C.w.g.deg C.y) (hh : StarHome C q t) :
    StarParked C q 0 (t + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hh
  have htr : tr C.w.g.n (.stY q) (C.view t C.b) = (.stOsc 0 q, .move q) := rfl
  have hst := C.awakeStep t C.b h4 h2
  have hmem := C.memoryStep t C.b h4 h2
  rw [h3, htr] at hst hmem
  have h1' : (C.state t C.b).pos = C.y := h1
  refine ⟨?_, ?_, ?_, hmem, by omega⟩
  · change (C.state (t + 1) C.b).pos = _
    rw [hst]
    simp only [applyAct, CFGraph.after, h1', hq, ite_true]
  · rw [hst]; rfl
  · rw [hst]
    simp only [applyAct, h1', hq, ite_true]

/-- Y's waiting rounds, as long as X stays on `x`. -/
theorem park_upto (C : StarContext) {q t0 : ℕ} (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hp : StarParked C q 0 t0) : ∀ k, k < 4 * C.w.g.n →
      (∀ t, t0 ≤ t → t < t0 + k → C.node t C.a = C.x) → StarParked C q k (t0 + k) := by
  intro k
  induction k with
  | zero => intro _ _; exact hp
  | succ k ih =>
    intro hk hx
    exact park_step C hnadj (hx (t0 + k) (by omega) (by omega))
      (ih (by omega) (fun t h1 h2 => hx t h1 (by omega))) hk

/-- Y's home visit `4n` rounds after count `0`. -/
theorem home_at (C : StarContext) {q t0 : ℕ} (hq : q < C.w.g.deg C.y)
    (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x) (hp : StarParked C q 0 t0)
    (hx : ∀ t, t0 ≤ t → t < t0 + 4 * C.w.g.n → C.node t C.a = C.x) :
    StarHome C q (t0 + 4 * C.w.g.n) := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hk := park_upto C hnadj hp (4 * C.w.g.n - 1) (by omega)
    (fun t h1 h2 => hx t h1 (by omega))
  have h := park_home C hq hnadj (hx (t0 + (4 * C.w.g.n - 1)) (by omega) (by omega)) hk
    (by omega)
  have e : t0 + (4 * C.w.g.n - 1) + 1 = t0 + 4 * C.w.g.n := by omega
  rwa [e] at h

/-- Up to and including its wake round, X is still on `x`, not stopped, and in memory state `init`. -/
theorem x_asleep (C : StarContext) {t : ℕ} (h : t ≤ C.w.wake C.a) :
    C.node t C.a = C.x ∧ (C.state t C.a).stopped = false ∧ C.memory t C.a = .init := by
  have hs := C.beforeWake C.a h
  refine ⟨?_, ?_, ?_⟩
  · change (C.state t C.a).pos = _
    rw [hs]
  · rw [hs]
  · unfold StarContext.memory
    rw [hs]
    rfl

/-- X waiting on `x` without trigger stays and shifts its presence bits. -/
theorem x_wait (C : StarContext) {t : ℕ} {p2 p1 : Bool} (hw : C.w.wake C.a ≤ t)
    (hs : (C.state t C.a).stopped = false) (hx : C.node t C.a = C.x)
    (hm : C.memory t C.a = .xWait p2 p1)
    (hc : ¬ (p2 = true ∧ p1 = false ∧ (C.view t C.a).presence = false)) :
    C.node (t + 1) C.a = C.x ∧ (C.state (t + 1) C.a).stopped = false ∧
      C.memory (t + 1) C.a = .xWait p1 (C.view t C.a).presence := by
  have htr : tr C.w.g.n (.xWait p2 p1) (C.view t C.a) =
      (.xWait p1 (C.view t C.a).presence, .stay) := by
    show xWaitStep p2 p1 _ = _
    unfold xWaitStep
    rw [ite_eq_right_iff]
    exact fun h => absurd h hc
  have hst := C.awakeStep t C.a hw hs
  have hmem := C.memoryStep t C.a hw hs
  rw [hm, htr] at hst hmem
  refine ⟨?_, ?_, hmem⟩
  · change (C.state (t + 1) C.a).pos = _
    rw [hst]; exact hx
  · rw [hst]; rfl

/-- X's first view on `x` (pebble `3`, degree below `n - 1`): it starts waiting. -/
theorem x_init (C : StarContext) (hxdeg : C.w.g.deg C.x + 1 ≠ C.w.g.n) (hxcol : C.peb C.x = 3)
    {t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hs : (C.state t C.a).stopped = false) (hx : C.node t C.a = C.x)
    (hm : C.memory t C.a = .init) :
    C.node (t + 1) C.a = C.x ∧ (C.state (t + 1) C.a).stopped = false ∧
      C.memory (t + 1) C.a = .xWait false (C.view t C.a).presence := by
  have hpeb : (C.view t C.a).pebble = 3 := by
    change C.peb (C.node t C.a) = 3
    rw [hx]; exact hxcol
  have hdeg : (C.view t C.a).deg + 1 ≠ C.w.g.n := by
    change C.w.g.deg (C.node t C.a) + 1 ≠ C.w.g.n
    rw [hx]; exact hxdeg
  have htr : tr C.w.g.n .init (C.view t C.a) = (.xWait false (C.view t C.a).presence, .stay) := by
    simp [tr, xWaitStep, hpeb, hdeg]
  have hst := C.awakeStep t C.a hw hs
  have hmem := C.memoryStep t C.a hw hs
  rw [hm, htr] at hst hmem
  refine ⟨?_, ?_, hmem⟩
  · change (C.state (t + 1) C.a).pos = _
    rw [hst]; exact hx
  · rw [hst]; rfl

/-- An awake, unstopped X on `x` (pebble `3`, degree below `n - 1`) in memory `init` or `xWait false false` stays on `x` and moves to `xWait false` with its current presence bit. -/
theorem x_go (C : StarContext) (hxdeg : C.w.g.deg C.x + 1 ≠ C.w.g.n) (hxcol : C.peb C.x = 3)
    {t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hs : (C.state t C.a).stopped = false) (hx : C.node t C.a = C.x)
    (hm : C.memory t C.a = .init ∨ C.memory t C.a = .xWait false false) :
    C.node (t + 1) C.a = C.x ∧ (C.state (t + 1) C.a).stopped = false ∧
      C.memory (t + 1) C.a = .xWait false (C.view t C.a).presence := by
  rcases hm with hm | hm
  · exact x_init C hxdeg hxcol hw hs hx hm
  · exact x_wait C hw hs hx hm (fun h => absurd h.1 (by decide))

/-- X wakes within `4n` rounds of a count-`0` round of Y. -/
theorem signal_base (C : StarContext) {q t0 : ℕ} (hq : q < C.w.g.deg C.y)
    (hneq : C.w.g.nbr C.y q ≠ C.x) (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hxdeg : C.w.g.deg C.x + 1 ≠ C.w.g.n) (hxcol : C.peb C.x = 3)
    (hp : StarParked C q 0 t0) (h1 : t0 ≤ C.w.wake C.a)
    (h2 : C.w.wake C.a ≤ t0 + 4 * C.w.g.n) : SignalGoal C q t0 := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have claim : ∀ k, k ≤ 4 * C.w.g.n →
      ((C.state (t0 + k) C.a).stopped = false ∧
        (C.memory (t0 + k) C.a = .init ∨ C.memory (t0 + k) C.a = .xWait false false)) ∧
      ∀ t, t0 ≤ t → t ≤ t0 + k → C.node t C.a = C.x := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨hx0, hs0, hm0⟩ := x_asleep C h1
      refine ⟨⟨hs0, Or.inl hm0⟩, fun t ha hb => ?_⟩
      have e : t = t0 := by omega
      rw [e]; exact hx0
    | succ k ih =>
      intro hk
      obtain ⟨⟨hsk, hmk⟩, hpos⟩ := ih (by omega)
      by_cases hsl : t0 + k + 1 ≤ C.w.wake C.a
      · obtain ⟨hx1, hs1, hm1⟩ := x_asleep C hsl
        refine ⟨⟨hs1, Or.inl hm1⟩, fun t ha hb => ?_⟩
        by_cases ht : t ≤ t0 + k
        · exact hpos t ha ht
        · have e : t = t0 + k + 1 := by omega
          rw [e]; exact hx1
      · have hpk := park_upto C hnadj hp k (by omega) (fun t ha hb => hpos t ha (by omega))
        have hxk := hpos (t0 + k) (by omega) le_rfl
        have hpres := presX_m C hnadj hxk hpk.1
        obtain ⟨hx1, hs1, hm1⟩ := x_go C hxdeg hxcol (by omega) hsk hxk hmk
        rw [hpres] at hm1
        refine ⟨⟨hs1, Or.inr hm1⟩, fun t ha hb => ?_⟩
        by_cases ht : t ≤ t0 + k
        · exact hpos t ha ht
        · have e : t = t0 + k + 1 := by omega
          rw [e]; exact hx1
  obtain ⟨⟨hsh, hmh⟩, hpos⟩ := claim (4 * C.w.g.n) le_rfl
  have hhome := home_at C hq hnadj hp (fun t ha hb => hpos t ha (by omega))
  have hxh := hpos (t0 + 4 * C.w.g.n) (by omega) le_rfl
  have hpresh := presX_y C hxh hhome.1
  obtain ⟨hx1, hs1, hm1⟩ := x_go C hxdeg hxcol h2 hsh hxh hmh
  rw [hpresh] at hm1
  have hp0 := home_park C hq hhome
  have hpres1 := presX_m C hnadj hx1 hp0.1
  obtain ⟨hx2, hs2, hm2⟩ := x_wait C (by omega) hs1 hx1 hm1 (fun h => absurd h.1 (by decide))
  rw [hpres1] at hm2
  have hp1 := park_step C hnadj hx1 hp0 (by omega)
  unfold SignalGoal
  refine ⟨t0 + 4 * C.w.g.n + 1 + 1, by omega,
    by have := le_max_left t0 (C.w.wake C.a); omega, ?_, by omega, hs2, hm2, hp1⟩
  intro t ht1 ht2
  by_cases ha : t < t0 + 4 * C.w.g.n
  · refine ⟨hpos t ht1 (by omega), ?_⟩
    have hpt := park_upto C hnadj hp (t - t0) (by omega) (fun t' ha' hb' => hpos t' ha' (by omega))
    rw [show t0 + (t - t0) = t by omega] at hpt
    exact parked_ne C hneq hpt
  · rcases (show t = t0 + 4 * C.w.g.n ∨ t = t0 + 4 * C.w.g.n + 1 ∨
        t = t0 + 4 * C.w.g.n + 1 + 1 by omega) with e | e | e <;> rw [e]
    · exact ⟨hxh, home_ne C hhome⟩
    · exact ⟨hx1, parked_ne C hneq hp0⟩
    · exact ⟨hx2, parked_ne C hneq hp1⟩

/-- While X sleeps, Y completes whole cycles; then `signal_base` applies. -/
theorem signal_asleep (C : StarContext) {q : ℕ} (hq : q < C.w.g.deg C.y)
    (hneq : C.w.g.nbr C.y q ≠ C.x) (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hxdeg : C.w.g.deg C.x + 1 ≠ C.w.g.n) (hxcol : C.peb C.x = 3) (N0 : ℕ) :
    ∀ t0, t0 ≤ C.w.wake C.a → C.w.wake C.a ≤ t0 + N0 → StarParked C q 0 t0 →
      SignalGoal C q t0 := by
  induction N0 with
  | zero =>
    intro t0 h1 h2 hp
    exact signal_base C hq hneq hnadj hxdeg hxcol hp h1 (by omega)
  | succ N0 ih =>
    intro t0 h1 h2 hp
    by_cases hc : C.w.wake C.a ≤ t0 + 4 * C.w.g.n
    · exact signal_base C hq hneq hnadj hxdeg hxcol hp h1 hc
    · have hxs : ∀ t, t0 ≤ t → t ≤ t0 + 4 * C.w.g.n → C.node t C.a = C.x :=
        fun t _ ht => (x_asleep C (show t ≤ C.w.wake C.a by omega)).1
      have hhome := home_at C hq hnadj hp (fun t ha hb => hxs t ha (by omega))
      have hp' := home_park C hq hhome
      obtain ⟨r, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ :=
        ih (t0 + 4 * C.w.g.n + 1) (by omega) (by omega) hp'
      have e1 : max (t0 + 4 * C.w.g.n + 1) (C.w.wake C.a) = C.w.wake C.a :=
        max_eq_right (by omega)
      have e2 : max t0 (C.w.wake C.a) = C.w.wake C.a := max_eq_right h1
      unfold SignalGoal
      refine ⟨r, by omega, by rw [e1] at hr2; rw [e2]; exact hr2, ?_, hr4, hr5, hr6, hr7⟩
      intro t ht1 ht2
      by_cases ht : t0 + 4 * C.w.g.n + 1 ≤ t
      · exact hr3 t ht ht2
      · refine ⟨hxs t ht1 (by omega), ?_⟩
        by_cases ht' : t < t0 + 4 * C.w.g.n
        · have hpt := park_upto C hnadj hp (t - t0) (by omega)
            (fun t' ha hb => hxs t' ha (by omega))
          rw [show t0 + (t - t0) = t by omega] at hpt
          exact parked_ne C hneq hpt
        · have e : t = t0 + 4 * C.w.g.n := by omega
          rw [e]; exact home_ne C hhome

/-- The first trigger for X is the second absence at the marked node,
following a visit of Y to its own start node. -/
theorem star_signal (C : StarContext) {q s : ℕ}
    (hq : q < C.w.g.deg C.y) (hneq : C.w.g.nbr C.y q ≠ C.x)
    (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hxdeg : C.w.g.deg C.x + 1 ≠ C.w.g.n) (hxcol : C.peb C.x = 3)
    (hx : C.node s C.a = C.x) (hwait : StarWaiting C s) (hpark : StarParked C q 0 s) :
    ∃ r, s ≤ r ∧ r ≤ max s (C.w.wake C.a) + 4 * C.w.g.n + 4 ∧
      (∀ t, s ≤ t → t ≤ r → C.node t C.a = C.x ∧ C.node t C.b ≠ C.x) ∧
      C.w.wake C.a ≤ r ∧ (C.state r C.a).stopped = false ∧
      C.memory r C.a = .xWait true false ∧ StarParked C q 1 r := by
  rcases hwait with ⟨hs, ⟨hle, -⟩ | ⟨hlt, older, hm⟩⟩
  · exact signal_asleep C hq hneq hnadj hxdeg hxcol (C.w.wake C.a - s) s hle (by omega) hpark
  · have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
    have hpres := presX_m C hnadj hx hpark.1
    obtain ⟨hx1, hs1, hm1⟩ := x_wait C (by omega) hs hx hm (fun h => absurd h.2.1 (by decide))
    rw [hpres] at hm1
    have hp1 := park_step C hnadj hx hpark (by omega)
    refine ⟨s + 1, by omega, by have := le_max_left s (C.w.wake C.a); omega, ?_, by omega,
      hs1, hm1, hp1⟩
    intro t ht1 ht2
    rcases (show t = s ∨ t = s + 1 by omega) with e | e <;> rw [e]
    · exact ⟨hx, parked_ne C hneq hpark⟩
    · exact ⟨hx1, parked_ne C hneq hp1⟩

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarSignal
