module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourStarScan

@[expose] public section

/-!
# The final probes in the three-colour star case

Das2025Collisionfree §2.2 (p. 9, Phase 2 and Theorem 2.2), adapted to `tr`.
X signals back by probing its ports, and Y stops when it sees X.

| source | Lean name | status |
|---|---|---|
| Phase 2, the reply from X to Y and the final stops | `star_probe` | PROVED (hub task 660; lemma of the run of `algo3`, star case, arbitrary wake rounds) |

X probes port `j` of `x` at round `r + 1 + 2 j`, rests from `r + 1 + 2 deg x` and stops on its
pebble `3` at `r + 2 deg x + 16 n + 2 ≤ r + 20 n + 4` (`deg x ≤ n`, `pr_deg_le`). Y waits on the
marked node (never on `x` or a neighbour of `x`) and stops at the latest one round after X stands
on `y` (`r + 2 + 2 j0`, `j0 < deg x`), before its `4 n` counter can expire.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarProbe

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarScan

/-! ## Proof of `star_probe` (hub task 660) -/

theorem pr_adj_symm (C : StarContext) {u v : Fin C.w.g.n} (h : Adj C.w.g u v) :
    Adj C.w.g v u := by
  unfold Adj at h ⊢
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨C.w.g.back u p, (C.hw.1.1 u p hp).1, (C.hw.1.1 u p hp).2.1⟩

/-- A degree is at most `n` (the ports of a node lead to distinct nodes). -/
theorem pr_deg_le (C : StarContext) (v : Fin C.w.g.n) : C.w.g.deg v ≤ C.w.g.n := by
  have hinj : Function.Injective (fun p : Fin (C.w.g.deg v) => C.w.g.nbr v p) := by
    intro p p' h
    exact Fin.ext (C.hw.1.2.2 v p p' p.isLt p'.isLt h)
  simpa using Fintype.card_le_of_injective _ hinj

/-- Once agent `i` is stopped at round `s`, its state is frozen: for every later round `t` with `s ≤ t`, `C.state t i` equals `C.state s i`. The hypothesis `h` records that `(C.state s i).stopped = true`; `hst` gives the order of the two rounds. -/
theorem pr_stopped_after (C : StarContext) (i : Fin C.w.k) {s t : ℕ} (hst : s ≤ t)
    (h : (C.state s i).stopped = true) : C.state t i = C.state s i := by
  have := run_add_of_stopped ax algo3 C.w s i h (t - s)
  rw [show s + (t - s) = t by omega] at this
  exact this

/-- One awake, unstopped step in which `tr` returns `(m', .stay)`. Given `hw : C.w.wake i ≤ t`, `hs : (C.state t i).stopped = false`, `hpos : (C.state t i).pos = u`, and `htr` saying that the transition from `C.memory t i` and `C.view t i` is `(m', .stay)`, the next state stays at `u`, remains unstopped, has memory `m'`, and keeps the same `entry` as at round `t`. -/
theorem pr_stay (C : StarContext) (i : Fin C.w.k) {t : ℕ} {u : Fin C.w.g.n} {m' : Mem}
    (hw : C.w.wake i ≤ t) (hs : (C.state t i).stopped = false) (hpos : (C.state t i).pos = u)
    (htr : tr C.w.g.n (C.memory t i) (C.view t i) = (m', .stay)) :
    (C.state (t + 1) i).pos = u ∧ (C.state (t + 1) i).stopped = false ∧
      C.memory (t + 1) i = m' ∧ (C.state (t + 1) i).entry = (C.state t i).entry := by
  have hst := C.awakeStep t i hw hs
  have hmem := C.memoryStep t i hw hs
  rw [htr] at hst hmem
  refine ⟨?_, ?_, hmem, ?_⟩
  · rw [hst]; exact hpos
  · rw [hst]; rfl
  · rw [hst]; rfl

/-- One awake, unstopped step in which `tr` returns `(m', .move p)`. Given `hw : C.w.wake i ≤ t`, `hs : (C.state t i).stopped = false`, `hpos : (C.state t i).pos = u`, and `hp : p < C.w.g.deg u`, the next state is at `C.w.g.nbr u p`, remains unstopped, has `entry = some (C.w.g.back u p)`, and has memory `m'`. -/
theorem pr_move (C : StarContext) (i : Fin C.w.k) {t p : ℕ} {u : Fin C.w.g.n} {m' : Mem}
    (hw : C.w.wake i ≤ t) (hs : (C.state t i).stopped = false) (hpos : (C.state t i).pos = u)
    (hp : p < C.w.g.deg u)
    (htr : tr C.w.g.n (C.memory t i) (C.view t i) = (m', .move p)) :
    (C.state (t + 1) i).pos = C.w.g.nbr u p ∧ (C.state (t + 1) i).stopped = false ∧
      (C.state (t + 1) i).entry = some (C.w.g.back u p) ∧ C.memory (t + 1) i = m' := by
  have hst := C.awakeStep t i hw hs
  have hmem := C.memoryStep t i hw hs
  rw [htr] at hst hmem
  refine ⟨?_, ?_, ?_, hmem⟩
  · rw [hst]; simp only [applyAct, CFGraph.after, hpos, hp, ite_true]
  · rw [hst]; rfl
  · rw [hst]; simp only [applyAct, hpos, hp, ite_true]

/-- One awake, unstopped step in which `tr` returns `(m', .stop)`. Given `hw : C.w.wake i ≤ t`, `hs : (C.state t i).stopped = false`, and `hpos : (C.state t i).pos = u`, the next state remains at `u` and is stopped. The new memory `m'` is not constrained by the conclusion. -/
theorem pr_stop (C : StarContext) (i : Fin C.w.k) {t : ℕ} {u : Fin C.w.g.n} {m' : Mem}
    (hw : C.w.wake i ≤ t) (hs : (C.state t i).stopped = false) (hpos : (C.state t i).pos = u)
    (htr : tr C.w.g.n (C.memory t i) (C.view t i) = (m', .stop)) :
    (C.state (t + 1) i).pos = u ∧ (C.state (t + 1) i).stopped = true := by
  have hst := C.awakeStep t i hw hs
  rw [htr] at hst
  exact ⟨by rw [hst]; exact hpos, by rw [hst]; rfl⟩

/-- X on the neighbour behind port `j` of `x` (its probe). -/
def PrOut (C : StarContext) (j t : ℕ) : Prop :=
  (C.state t C.a).pos = C.w.g.nbr C.x j ∧ (C.state t C.a).stopped = false ∧
    (C.state t C.a).entry = some (C.w.g.back C.x j) ∧ C.memory t C.a = .xPOut j

/-- X back on `x` after probing port `j`. -/
def PrBack (C : StarContext) (j t : ℕ) : Prop :=
  (C.state t C.a).pos = C.x ∧ (C.state t C.a).stopped = false ∧ C.memory t C.a = .xPBack j

/-- X resting on `x`, `c` rounds done. -/
def PrRest (C : StarContext) (c t : ℕ) : Prop :=
  (C.state t C.a).pos = C.x ∧ (C.state t C.a).stopped = false ∧ C.memory t C.a = .xRest c

/-- The first probe of X after the trigger. At round `r`, X is awake (`hwake`), unstopped (`hactive`), at `C.x` (`hx`), with memory `.xWait true false` (`hmem`), while Y is parked (`hpark : StarParked C q 1 r`) at `C.w.g.nbr C.y q`, which is not adjacent to `C.x` (`hnadj`), and `C.x` has positive degree (`hd0`). Then X moves out along port `0` of `C.x`, so `PrOut C 0 (r + 1)` holds. -/
theorem pr_trigger (C : StarContext) {q r : ℕ} (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hx : C.node r C.a = C.x) (hwake : C.w.wake C.a ≤ r)
    (hactive : (C.state r C.a).stopped = false) (hmem : C.memory r C.a = .xWait true false)
    (hpark : StarParked C q 1 r) (hd0 : 0 < C.w.g.deg C.x) : PrOut C 0 (r + 1) := by
  have hpres : (C.view r C.a).presence = false := by
    cases h : (C.view r C.a).presence
    · rfl
    · have h' := (C.presence r C.a C.b C.hab).1 h
      rw [hx, hpark.1] at h'
      exact absurd (pr_adj_symm C h') hnadj
  have htr : tr C.w.g.n (C.memory r C.a) (C.view r C.a) = (.xPOut 0, .move 0) := by
    rw [hmem]
    show xWaitStep true false (C.view r C.a) = _
    unfold xWaitStep
    rw [ite_eq_left ⟨rfl, rfl, hpres⟩]
  have hx' : (C.state r C.a).pos = C.x := hx
  exact pr_move C C.a hwake hactive hx' hd0 htr

/-- X returns from a probe. If X is awake at `t` (`hw`), `j < C.w.g.deg C.x` (`hj`), and `PrOut C j t` holds (X is at `C.w.g.nbr C.x j`, unstopped, entered through `C.w.g.back C.x j`, with memory `.xPOut j`), then at `t + 1` it is back on `C.x`, unstopped, with memory `.xPBack j`: `PrBack C j (t + 1)`. -/
theorem pr_out_back (C : StarContext) {j t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hj : j < C.w.g.deg C.x) (h : PrOut C j t) : PrBack C j (t + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp := C.hw.1.1 C.x j hj
  have hent : (C.view t C.a).entry = some (C.w.g.back C.x j) := h3
  have htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) =
      (.xPBack j, .move (C.w.g.back C.x j)) := by
    rw [h4]
    show (Mem.xPBack j, CFAction.move ((C.view t C.a).entry.getD 0)) = _
    rw [hent, Option.getD_some]
  obtain ⟨g1, g2, -, g4⟩ := pr_move C C.a hw h2 h1 hp.1 htr
  exact ⟨g1.trans hp.2.1, g2, g4⟩

/-- X probes the next port after returning. If X is awake at `t` (`hw`), `j + 1 < C.w.g.deg C.x` (`hj`), and `PrBack C j t` holds (X is on `C.x`, unstopped, with memory `.xPBack j`), then at `t + 1` it is out along port `j + 1`, with memory `.xPOut (j + 1)`: `PrOut C (j + 1) (t + 1)`. -/
theorem pr_back_out (C : StarContext) {j t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hj : j + 1 < C.w.g.deg C.x) (h : PrBack C j t) : PrOut C (j + 1) (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hdeg : (C.view t C.a).deg = C.w.g.deg C.x := by
    rw [view_deg]; exact congrArg C.w.g.deg h1
  have htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) = (.xPOut (j + 1), .move (j + 1)) := by
    rw [h3]
    show (if j + 1 < (C.view t C.a).deg then _ else _) = _
    rw [hdeg, ite_eq_left hj]
  exact pr_move C C.a hw h2 h1 hj htr

/-- After the last probe, X rests instead of probing again. If X is awake at `t` (`hw`), `¬ j + 1 < C.w.g.deg C.x` (`hj`, so port `j` was the last one), and `PrBack C j t` holds (X is on `C.x`, unstopped, with memory `.xPBack j`), then at `t + 1` it stays on `C.x`, unstopped, with memory `.xRest 0`: `PrRest C 0 (t + 1)`. -/
theorem pr_back_rest (C : StarContext) {j t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hj : ¬ j + 1 < C.w.g.deg C.x) (h : PrBack C j t) : PrRest C 0 (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hdeg : (C.view t C.a).deg = C.w.g.deg C.x := by
    rw [view_deg]; exact congrArg C.w.g.deg h1
  have htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) = (.xRest 0, .stay) := by
    rw [h3]
    show (if j + 1 < (C.view t C.a).deg then _ else _) = _
    rw [hdeg, ite_eq_right hj]
  obtain ⟨g1, g2, g3, -⟩ := pr_stay C C.a hw h2 h1 htr
  exact ⟨g1, g2, g3⟩

/-- One further round of X's rest on `C.x`. If X is awake at `t` (`hw`), `c < 16 * C.w.g.n` (`hc`), and `PrRest C c t` holds (X is on `C.x`, unstopped, with memory `.xRest c`), then at `t + 1` it stays on `C.x`, unstopped, with memory `.xRest (c + 1)`: `PrRest C (c + 1) (t + 1)`. -/
theorem pr_rest_step (C : StarContext) {c t : ℕ} (hw : C.w.wake C.a ≤ t)
    (hc : c < 16 * C.w.g.n) (h : PrRest C c t) : PrRest C (c + 1) (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) = (.xRest (c + 1), .stay) := by
    rw [h3]
    show (if c < 16 * C.w.g.n then _ else _) = _
    rw [ite_eq_left hc]
  obtain ⟨g1, g2, g3, -⟩ := pr_stay C C.a hw h2 h1 htr
  exact ⟨g1, g2, g3⟩

/-- X stops after its rest expires. If the pebble at `C.x` is `3` (`hxcol : C.peb C.x = 3`), X is awake at `t` (`hw`), `¬ c < 16 * C.w.g.n` (`hc`, so the rest counter has reached its limit), and `PrRest C c t` holds (X is on `C.x`, unstopped, with memory `.xRest c`), then at `t + 1` it remains at `C.x` and is stopped. -/
theorem pr_rest_stop (C : StarContext) (hxcol : C.peb C.x = 3) {c t : ℕ}
    (hw : C.w.wake C.a ≤ t) (hc : ¬ c < 16 * C.w.g.n) (h : PrRest C c t) :
    (C.state (t + 1) C.a).pos = C.x ∧ (C.state (t + 1) C.a).stopped = true := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpb : (C.view t C.a).pebble = 3 := by
    rw [view_peb]
    change C.peb (C.state t C.a).pos = 3
    rw [h1]; exact hxcol
  have htr : tr C.w.g.n (C.memory t C.a) (C.view t C.a) = (.halt, .stop) := by
    rw [h3]
    show (if c < 16 * C.w.g.n then _ else xStartE (C.view t C.a)) = _
    rw [ite_eq_right hc]
    unfold xStartE
    rw [ite_eq_left hpb]
  exact pr_stop C C.a hw h2 h1 htr

/-- X's probes: port `j` at round `r + 1 + 2 j`, back on `x` one round later. -/
theorem pr_probes (C : StarContext) {r : ℕ} (hwake : C.w.wake C.a ≤ r)
    (h0 : PrOut C 0 (r + 1)) :
    ∀ j, j < C.w.g.deg C.x → PrOut C j (r + 1 + 2 * j) ∧ PrBack C j (r + 2 + 2 * j) := by
  intro j
  induction j with
  | zero =>
    intro hj
    refine ⟨by simpa using h0, ?_⟩
    have := pr_out_back C (t := r + 1) (by omega) hj h0
    rw [show r + 1 + 1 = r + 2 + 2 * 0 by omega] at this
    exact this
  | succ j ih =>
    intro hj
    obtain ⟨-, hb⟩ := ih (by omega)
    have ho := pr_back_out C (t := r + 2 + 2 * j) (by omega) hj hb
    rw [show r + 2 + 2 * j + 1 = r + 1 + 2 * (j + 1) by omega] at ho
    refine ⟨ho, ?_⟩
    have := pr_out_back C (by omega) hj ho
    rw [show r + 1 + 2 * (j + 1) + 1 = r + 2 + 2 * (j + 1) by omega] at this
    exact this

/-- X's rest on `x` after the last probe. -/
theorem pr_rests (C : StarContext) {r : ℕ} (hwake : C.w.wake C.a ≤ r)
    (hd : 0 < C.w.g.deg C.x)
    (hb : PrBack C (C.w.g.deg C.x - 1) (r + 2 + 2 * (C.w.g.deg C.x - 1))) :
    ∀ c, c ≤ 16 * C.w.g.n → PrRest C c (r + 1 + 2 * C.w.g.deg C.x + c) := by
  intro c
  induction c with
  | zero =>
    intro _
    have := pr_back_rest C (by omega) (by omega) hb
    rw [show r + 2 + 2 * (C.w.g.deg C.x - 1) + 1 = r + 1 + 2 * C.w.g.deg C.x + 0 by omega]
      at this
    exact this
  | succ c ih =>
    intro hc
    have := pr_rest_step C (by omega) (by omega : c < 16 * C.w.g.n) (ih (by omega))
    rw [show r + 1 + 2 * C.w.g.deg C.x + c + 1 = r + 1 + 2 * C.w.g.deg C.x + (c + 1) by omega]
      at this
    exact this

/-- Y on the marked node stops when it senses presence. -/
theorem pr_y_halt (C : StarContext) {q c t : ℕ} (hp : StarParked C q c t)
    (hpres : (C.view t C.b).presence = true) :
    (C.state (t + 1) C.b).pos = C.w.g.nbr C.y q ∧ (C.state (t + 1) C.b).stopped = true := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hp
  have h1' : (C.state t C.b).pos = C.w.g.nbr C.y q := h1
  have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) = (.halt, .stop) := by
    rw [h4]
    show (if (C.view t C.b).presence = true then _ else _) = _
    rw [ite_eq_left hpres]
  exact pr_stop C C.b h5 h2 h1' htr

/-- Y on the marked node waits one more round or stops there. -/
theorem pr_y_step (C : StarContext) {q c t : ℕ} (hp : StarParked C q c t)
    (hc : c + 1 < 4 * C.w.g.n) :
    StarParked C q (c + 1) (t + 1) ∨
      ((C.state (t + 1) C.b).pos = C.w.g.nbr C.y q ∧ (C.state (t + 1) C.b).stopped = true) := by
  cases hpres : (C.view t C.b).presence with
  | true => exact Or.inr (pr_y_halt C hp hpres)
  | false =>
    left
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    have h1' : (C.state t C.b).pos = C.w.g.nbr C.y q := h1
    have hnp : ¬ ((C.view t C.b).presence = true) := by rw [hpres]; decide
    have htr : tr C.w.g.n (C.memory t C.b) (C.view t C.b) = (.stOsc (c + 1) q, .stay) := by
      rw [h4]
      show (if (C.view t C.b).presence = true then _ else _) = _
      rw [ite_eq_right hnp, ite_eq_left hc]
    obtain ⟨g1, g2, g3, g4⟩ := pr_stay C C.b h5 h2 h1' htr
    exact ⟨g1, g2, g4.trans h3, g3, by omega⟩

/-- Y's waiting rounds after the trigger, as long as the counter cannot expire. -/
theorem pr_y_wait (C : StarContext) {q r : ℕ} (hpark : StarParked C q 1 r) (S : ℕ)
    (hS : S + 2 < 4 * C.w.g.n) :
    ∀ s, s ≤ S → StarParked C q (1 + s) (r + s) ∨
      ((C.state (r + s) C.b).pos = C.w.g.nbr C.y q ∧ (C.state (r + s) C.b).stopped = true) := by
  intro s
  induction s with
  | zero => intro _; left; simpa using hpark
  | succ s ih =>
    intro hs
    rcases ih (by omega) with h | h
    · have := pr_y_step C h (by omega)
      rw [show 1 + s + 1 = 1 + (s + 1) by omega, show r + s + 1 = r + (s + 1) by omega] at this
      exact this
    · right
      have e := pr_stopped_after C C.b (show r + s ≤ r + (s + 1) by omega) h.2
      rw [e]; exact h

/-- Starting at the trigger, X completes its probes and stops at its
initial node after the rest. Y stops at the marked node. -/
theorem star_probe (C : StarContext) {q r : ℕ}
    (hq : q < C.w.g.deg C.y) (hneq : C.w.g.nbr C.y q ≠ C.x)
    (hnadj : ¬ Adj C.w.g (C.w.g.nbr C.y q) C.x)
    (hxcol : C.peb C.x = 3) (hx : C.node r C.a = C.x)
    (hwake : C.w.wake C.a ≤ r) (hactive : (C.state r C.a).stopped = false)
    (hmem : C.memory r C.a = .xWait true false) (hpark : StarParked C q 1 r) :
    (∀ t, r ≤ t → C.node t C.a ≠ C.node t C.b) ∧
    (C.state (r + 20 * C.w.g.n + 4) C.a).stopped = true ∧
    (C.state (r + 20 * C.w.g.n + 4) C.b).stopped = true := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hdle := pr_deg_le C C.x
  -- the port `j0` of `x` leading to `y`
  obtain ⟨j0, hj0, hj0y⟩ : ∃ j0, j0 < C.w.g.deg C.x ∧ C.w.g.nbr C.x j0 = C.y := by
    have hq0 := C.port_lt C.placement.iq_lt
    have hp0 := C.hw.1.1 C.y (C.port C.iq) hq0
    have hiqx : C.w.g.nbr C.y (C.port C.iq) = C.x := C.placement.iq_x
    rw [hiqx] at hp0
    exact ⟨_, hp0.1, hp0.2.1⟩
  have hd0 : 0 < C.w.g.deg C.x := by omega
  -- X's run
  have h0 := pr_trigger C hnadj hx hwake hactive hmem hpark hd0
  have hprobe := pr_probes C hwake h0
  have hlast := (hprobe (C.w.g.deg C.x - 1) (by omega)).2
  have hrest := pr_rests C hwake hd0 hlast
  have hxstop := pr_rest_stop C hxcol (by omega) (by omega) (hrest (16 * C.w.g.n) le_rfl)
  -- Y's run
  have hyw := pr_y_wait C hpark (1 + 2 * j0) (by omega)
  have hyS : (C.state (r + (1 + 2 * j0) + 1) C.b).pos = C.w.g.nbr C.y q ∧
      (C.state (r + (1 + 2 * j0) + 1) C.b).stopped = true := by
    rcases hyw (1 + 2 * j0) le_rfl with h | h
    · have hXy : (C.state (r + (1 + 2 * j0)) C.a).pos = C.y := by
        have := (hprobe j0 hj0).1.1
        rw [show r + (1 + 2 * j0) = r + 1 + 2 * j0 by omega, this, hj0y]
      have hYm : (C.state (r + (1 + 2 * j0)) C.b).pos = C.w.g.nbr C.y q := h.1
      apply pr_y_halt C h
      rw [C.presence _ C.b C.a C.hab.symm]
      change Adj C.w.g (C.state _ C.b).pos (C.state _ C.a).pos
      rw [hXy, hYm]
      unfold Adj
      exact ⟨C.w.g.back C.y q, (C.hw.1.1 C.y q hq).1, (C.hw.1.1 C.y q hq).2.1⟩
    · have e := pr_stopped_after C C.b (show r + (1 + 2 * j0) ≤ r + (1 + 2 * j0) + 1 by omega)
        h.2
      rw [e]; exact h
  have hYpos : ∀ t, r ≤ t → (C.state t C.b).pos = C.w.g.nbr C.y q := by
    intro t ht
    by_cases h : t ≤ r + (1 + 2 * j0)
    · rcases hyw (t - r) (by omega) with h' | h'
      · have h1 : C.node (r + (t - r)) C.b = C.w.g.nbr C.y q := h'.1
        rw [show r + (t - r) = t by omega] at h1
        exact h1
      · have h1 := h'.1
        rw [show r + (t - r) = t by omega] at h1
        exact h1
    · rw [pr_stopped_after C C.b (show r + (1 + 2 * j0) + 1 ≤ t by omega) hyS.2]
      exact hyS.1
  have hXpos : ∀ t, r ≤ t → (C.state t C.a).pos = C.x ∨
      ∃ j, j < C.w.g.deg C.x ∧ (C.state t C.a).pos = C.w.g.nbr C.x j := by
    intro t ht
    by_cases h1 : t = r
    · left; rw [h1]; exact hx
    by_cases h2 : t ≤ r + 2 * C.w.g.deg C.x
    · obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (t - r - 1)
      · right
        refine ⟨j, by omega, ?_⟩
        have := (hprobe j (by omega)).1.1
        rw [show r + 1 + 2 * j = t by omega] at this
        exact this
      · left
        have := (hprobe j (by omega)).2.1
        rw [show r + 2 + 2 * j = t by omega] at this
        exact this
    by_cases h3 : t ≤ r + 1 + 2 * C.w.g.deg C.x + 16 * C.w.g.n
    · left
      have := (hrest (t - (r + 1 + 2 * C.w.g.deg C.x)) (by omega)).1
      rw [show r + 1 + 2 * C.w.g.deg C.x + (t - (r + 1 + 2 * C.w.g.deg C.x)) = t by omega]
        at this
      exact this
    · left
      rw [pr_stopped_after C C.a
        (show r + 1 + 2 * C.w.g.deg C.x + 16 * C.w.g.n + 1 ≤ t by omega) hxstop.2]
      exact hxstop.1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht he
    have hne : (C.state t C.a).pos ≠ (C.state t C.b).pos := by
      rw [hYpos t ht]
      rcases hXpos t ht with h | ⟨j, hj, h⟩
      · rw [h]; exact fun e => hneq e.symm
      · rw [h]
        intro e
        have hadj : Adj C.w.g C.x (C.w.g.nbr C.y q) := by
          unfold Adj; exact ⟨j, hj, e⟩
        exact hnadj (pr_adj_symm C hadj)
    exact hne he
  · rw [pr_stopped_after C C.a
      (show r + 1 + 2 * C.w.g.deg C.x + 16 * C.w.g.n + 1 ≤ r + 20 * C.w.g.n + 4 by omega)
      hxstop.2]
    exact hxstop.2
  · rw [pr_stopped_after C C.b
      (show r + (1 + 2 * j0) + 1 ≤ r + 20 * C.w.g.n + 4 by omega) hyS.2]
    exact hyS.2

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourStarProbe
