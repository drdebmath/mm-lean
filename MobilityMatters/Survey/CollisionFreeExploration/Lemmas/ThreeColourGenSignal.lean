module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenApproach

@[expose] public section

/-!
# Three-colour protocol, general case: the signal

Hub task 654 (split of the general-case run of the three-colour protocol, hub task 494),
lemma file of the family `collision-free-exploration` ([Das2025Collisionfree] §2.2,
Theorem 2.2, p. 28; time: remark of §2.3, p. 29). Y oscillates on `bn` until X, awake, triggers and probes; Y senses the probe and holds.

| source | Lean name | status |
|---|---|---|
| the signal and X's probe | `gen_signal` | PROVED (lemma of the run of `algo3`, general case, arbitrary wake rounds; helpers `period`, `reach`, `probe`, `yh`) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenSignal

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenApproach

/-- Y on `bn`, not stopped, oscillating with counter `c`. -/
def YAt (C : GenContext) (bn : Fin C.w.g.n) (ap : ℕ) (cont : Option (List (ℕ × ℕ))) (t c : ℕ) :
    Prop :=
  C.node t C.b = bn ∧ (C.state t C.b).stopped = false ∧ C.memory t C.b = .osc c ap cont

/-- X out on the neighbour behind port `j` of `x` during the probe. -/
def XP (C : GenContext) (t j : ℕ) : Prop :=
  C.node t C.a = C.w.g.nbr C.x j ∧ (C.state t C.a).stopped = false ∧
    C.memory t C.a = .xPOut j ∧ (C.state t C.a).entry = some (C.w.g.back C.x j)

/-- Y on `bn` `r` rounds after the trigger round `T`: still oscillating (no presence seen so
far) or holding with a counter below `r`. -/
def YH (C : GenContext) (bn : Fin C.w.g.n) (ap : ℕ) (cont : Option (List (ℕ × ℕ))) (T r : ℕ) :
    Prop :=
  C.node (T + r) C.b = bn ∧ (C.state (T + r) C.b).stopped = false ∧
    ((C.memory (T + r) C.b = .osc (r + 1) ap cont ∧
        ∀ v, v < r → ¬ Adj C.w.g bn (C.node (T + v) C.a)) ∨
      ∃ c, c < r ∧ C.memory (T + r) C.b = .yHold c ap cont)

/-- Every node `v` of `C.w.g` has degree strictly below the number of nodes: `C.w.g.deg v < C.w.g.n`. The neighbours of `v` are distinct nodes different from `v` itself, by well-formedness `C.hw`, so they inject into the `C.w.g.n - 1` other nodes. -/
theorem deg_lt (C : GenContext) (v : Fin C.w.g.n) : C.w.g.deg v < C.w.g.n := by
  classical
  have hinj : Function.Injective (fun j : Fin (C.w.g.deg v) => C.w.g.nbr v j.val) :=
    fun i j h => Fin.ext (C.hw.1.2.2 v i j i.isLt j.isLt h)
  have h2 : Finset.univ.image (fun j : Fin (C.w.g.deg v) => C.w.g.nbr v j.val) ⊆
      Finset.univ.erase v := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨j, rfl⟩ := hu
    exact Finset.mem_erase.2 ⟨C.hw.1.2.1 v j j.isLt, Finset.mem_univ _⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h3
  have := v.isLt
  omega

/-- One awake `.stay` step of agent `i` in `C` at round `u`. If `i` is awake (`C.w.wake i ≤ u`), not stopped, has memory `m` at `u`, and the transition `tr C.w.g.n m (C.view u i)` returns memory `m'` with action `.stay`, then at `u + 1` the agent is still on `C.node u i`, still not stopped, and has memory `m'`. -/
theorem stay_step (C : GenContext) (i : Fin C.w.k) {u : ℕ} {m m' : Mem}
    (hw : C.w.wake i ≤ u) (hs : (C.state u i).stopped = false) (hm : C.memory u i = m)
    (htr : tr C.w.g.n m (C.view u i) = (m', .stay)) :
    C.node (u + 1) i = C.node u i ∧ (C.state (u + 1) i).stopped = false ∧
      C.memory (u + 1) i = m' := by
  have hst := C.awakeStep u i hw hs
  have hmem := C.memoryStep u i hw hs
  rw [hm, htr] at hst hmem
  refine ⟨?_, ?_, hmem⟩
  · show (C.state (u + 1) i).pos = (C.state u i).pos
    rw [hst]; rfl
  · rw [hst]; rfl

/-- One awake `.move` step of agent `i` in `C` at round `u`. If `i` is awake (`C.w.wake i ≤ u`), not stopped, has memory `m` at `u`, the transition `tr C.w.g.n m (C.view u i)` returns memory `m'` with action `.move p`, and `p` is a valid port (`p < C.w.g.deg (C.node u i)`), then at `u + 1` the agent is on `C.w.g.nbr (C.node u i) p`, still not stopped, has memory `m'`, and its entry port is `some (C.w.g.back (C.node u i) p)`. -/
theorem move_step (C : GenContext) (i : Fin C.w.k) {u p : ℕ} {m m' : Mem}
    (hw : C.w.wake i ≤ u) (hs : (C.state u i).stopped = false) (hm : C.memory u i = m)
    (htr : tr C.w.g.n m (C.view u i) = (m', .move p)) (hp : p < C.w.g.deg (C.node u i)) :
    C.node (u + 1) i = C.w.g.nbr (C.node u i) p ∧ (C.state (u + 1) i).stopped = false ∧
      C.memory (u + 1) i = m' ∧
      (C.state (u + 1) i).entry = some (C.w.g.back (C.node u i) p) := by
  have hst := C.awakeStep u i hw hs
  have hmem := C.memoryStep u i hw hs
  rw [hm, htr] at hst hmem
  have hp' : p < C.w.g.deg (C.state u i).pos := hp
  refine ⟨?_, ?_, hmem, ?_⟩
  · show (C.state (u + 1) i).pos = C.w.g.nbr (C.state u i).pos p
    rw [hst]; simp only [applyAct, CFGraph.after, hp', ↓reduceIte]
  · rw [hst]; rfl
  · show (C.state (u + 1) i).entry = some (C.w.g.back (C.state u i).pos p)
    rw [hst]; simp only [applyAct, hp', ↓reduceIte]

/-- X sees no presence at `x` when Y is not next to `x`. If `bn` is not adjacent to `C.x` (`hna : ¬ Adj C.w.g bn C.x`), X is on `C.x` (`hx`) and Y is on `bn` (`hy`) at round `u`, then `(C.view u C.a).presence = false`. -/
theorem xpres_false (C : GenContext) {bn : Fin C.w.g.n} (hna : ¬ Adj C.w.g bn C.x) {u : ℕ}
    (hx : C.node u C.a = C.x) (hy : C.node u C.b = bn) : (C.view u C.a).presence = false := by
  cases h : (C.view u C.a).presence
  · rfl
  · have h' := (C.presence u C.a C.b C.hab).1 h
    rw [hx, hy] at h'
    exact absurd (C.adj_symm h') hna

/-- X sees presence at `x` when Y is next to `x`. If `an` is adjacent to `C.x` (`had : Adj C.w.g an C.x`), X is on `C.x` (`hx`) and Y is on `an` (`hy`) at round `u`, then `(C.view u C.a).presence = true`. -/
theorem xpres_true (C : GenContext) {an : Fin C.w.g.n} (had : Adj C.w.g an C.x) {u : ℕ}
    (hx : C.node u C.a = C.x) (hy : C.node u C.b = an) : (C.view u C.a).presence = true := by
  rw [C.presence u C.a C.b C.hab, hx, hy]
  exact C.adj_symm had

/-- X asleep stays waiting with cleared bits. If `u < C.w.wake C.a` and `hX : XWaitM C u p2 p1` (X on `C.x`, not stopped, waiting or still in `.init` with `p2 = p1 = false`), then `XWaitM C (u + 1) false false`: the state is unchanged while asleep, so the next round is still before wake-up and both presence bits are `false`. -/
theorem x_asleep_step (C : GenContext) {u : ℕ} {p2 p1 : Bool} (h : u < C.w.wake C.a)
    (hX : XWaitM C u p2 p1) : XWaitM C (u + 1) false false := by
  have hs : C.state (u + 1) C.a = C.state u C.a := run_succ_of_asleep ax algo3 C.w u C.a h
  obtain ⟨h1, h2, h3⟩ := hX
  rcases h3 with ⟨_, hm, _, _⟩ | ⟨hw, _⟩
  · refine ⟨?_, ?_, Or.inl ⟨by omega, ?_, rfl, rfl⟩⟩
    · rw [hs]; exact h1
    · show (C.state (u + 1) C.a).pos = C.x
      rw [hs]; exact h2
    · unfold GenContext.memory
      rw [hs]; exact hm
  · omega

/-- One awake waiting round of X. If X is awake (`C.w.wake C.a ≤ u`), `hX : XWaitM C u p2 p1`, and the trigger pattern does not hold (`¬ (p2 = true ∧ p1 = false ∧ (C.view u C.a).presence = false)`), then `XWaitM C (u + 1) p1 (C.view u C.a).presence`: X stays on `C.x`, not stopped, and its two presence bits shift, dropping `p2` and taking the new presence bit as `p1`. -/
theorem x_awake_step (C : GenContext) {u : ℕ} {p2 p1 : Bool} (hw : C.w.wake C.a ≤ u)
    (hX : XWaitM C u p2 p1)
    (hc : ¬ (p2 = true ∧ p1 = false ∧ (C.view u C.a).presence = false)) :
    XWaitM C (u + 1) p1 (C.view u C.a).presence := by
  obtain ⟨h1, h2, h3⟩ := hX
  rcases h3 with ⟨_, hm, rfl, rfl⟩ | ⟨_, hm⟩
  · have hpeb : (C.view u C.a).pebble = C.peb C.x := by
      change C.peb (C.node u C.a) = _
      rw [h2]
    have hcol : ¬ (C.peb C.x = 1 ∨ C.peb C.x = 2) :=
      fun h => C.placement.x_notin ((C.placement.col C.x).1 h)
    have hdeg : (C.view u C.a).deg + 1 ≠ C.w.g.n := by
      change C.w.g.deg (C.node u C.a) + 1 ≠ _
      rw [h2]; exact C.placement.degx
    have htr : tr C.w.g.n .init (C.view u C.a) =
        (.xWait false (C.view u C.a).presence, .stay) := by
      simp only [tr]
      rw [hpeb]; simp only [hcol, hdeg, ↓reduceIte]
      simp [xWaitStep]
    obtain ⟨e1, e2, e3⟩ := stay_step C C.a hw h1 hm htr
    exact ⟨e2, e1.trans h2, Or.inr ⟨by omega, e3⟩⟩
  · have htr : tr C.w.g.n (.xWait p2 p1) (C.view u C.a) =
        (.xWait p1 (C.view u C.a).presence, .stay) := by
      show xWaitStep p2 p1 _ = _
      unfold xWaitStep
      rw [ite_eq_right_iff]
      exact fun h => absurd h hc
    obtain ⟨e1, e2, e3⟩ := stay_step C C.a hw h1 hm htr
    exact ⟨e2, e1.trans h2, Or.inr ⟨by omega, e3⟩⟩

/-- X stays waiting with cleared bits while Y is not next to `x`. If `bn` is not adjacent to `C.x` (`hna`), `hX : XWaitM C u p2 false` (X on `C.x`, not stopped, waiting with `p1 = false`), the trigger is not already armed (`hnt : ¬ (C.w.wake C.a ≤ u ∧ p2 = true)`), and Y is on `bn` (`hy`) at round `u`, then `XWaitM C (u + 1) false false`: whether X is asleep or awake, the presence seen is `false` by `xpres_false` and the bits clear. -/
theorem x_quiet (C : GenContext) {bn : Fin C.w.g.n} (hna : ¬ Adj C.w.g bn C.x) {u : ℕ}
    {p2 : Bool} (hX : XWaitM C u p2 false) (hnt : ¬ (C.w.wake C.a ≤ u ∧ p2 = true))
    (hy : C.node u C.b = bn) : XWaitM C (u + 1) false false := by
  by_cases hw : C.w.wake C.a ≤ u
  · have hp := xpres_false C hna hX.2.1 hy
    have h := x_awake_step C hw hX (fun h => hnt ⟨hw, h.1⟩)
    rwa [hp] at h
  · exact x_asleep_step C (by omega) hX

/-- X's first sighting of Y next to `x`. If `an` is adjacent to `C.x` (`had`), `hX : XWaitM C u false false`, and Y is on `an` (`hy`) at round `u`, then for some `q`, `XWaitM C (u + 1) false q`, and if X was awake (`C.w.wake C.a ≤ u`) then `q = true`, by `xpres_true`. If X was asleep, `q = false`. -/
theorem x_seen (C : GenContext) {an : Fin C.w.g.n} (had : Adj C.w.g an C.x) {u : ℕ}
    (hX : XWaitM C u false false) (hy : C.node u C.b = an) :
    ∃ q, XWaitM C (u + 1) false q ∧ (C.w.wake C.a ≤ u → q = true) := by
  by_cases hw : C.w.wake C.a ≤ u
  · exact ⟨_, x_awake_step C hw hX (by simp), fun _ => xpres_true C had hX.2.1 hy⟩
  · exact ⟨false, x_asleep_step C (by omega) hX, fun h => absurd h hw⟩

/-- X shifts its presence bits while Y is not next to `x`. If `bn` is not adjacent to `C.x` (`hna`), `hX : XWaitM C u false q`, and Y is on `bn` (`hy`) at round `u`, then for some `q'`, `XWaitM C (u + 1) q' false`, and if X was awake (`C.w.wake C.a ≤ u`) then `q' = q`, since the presence seen is `false` by `xpres_false`. If X was asleep, `q' = false`. -/
theorem x_shift (C : GenContext) {bn : Fin C.w.g.n} (hna : ¬ Adj C.w.g bn C.x) {u : ℕ}
    {q : Bool} (hX : XWaitM C u false q) (hy : C.node u C.b = bn) :
    ∃ q', XWaitM C (u + 1) q' false ∧ (C.w.wake C.a ≤ u → q' = q) := by
  by_cases hw : C.w.wake C.a ≤ u
  · have hp := xpres_false C hna hX.2.1 hy
    have h := x_awake_step C hw hX (by simp)
    rw [hp] at h
    exact ⟨q, h, fun _ => rfl⟩
  · exact ⟨false, x_asleep_step C (by omega) hX, fun h => absurd h hw⟩

/-- One oscillation round of Y on `bn`. If Y is awake (`C.w.wake C.b ≤ u`), on `bn` (`hy`), not stopped, has memory `.osc c ap cont` (`hm`), X is not on a neighbour of `bn` (`hna : ¬ Adj C.w.g bn (C.node u C.a)`), and `c + 1 < 4 * C.w.g.n` (the oscillation has not yet reached its exit count), then `YAt C bn ap cont (u + 1) (c + 1)`: Y stays on `bn`, not stopped, with its oscillation counter incremented to `c + 1`. -/
theorem y_osc (C : GenContext) {bn : Fin C.w.g.n} {ap c u : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hb : C.w.wake C.b ≤ u) (hy : C.node u C.b = bn) (hs : (C.state u C.b).stopped = false)
    (hm : C.memory u C.b = .osc c ap cont) (hna : ¬ Adj C.w.g bn (C.node u C.a))
    (hc : c + 1 < 4 * C.w.g.n) : YAt C bn ap cont (u + 1) (c + 1) := by
  have hpres : (C.view u C.b).presence = false := by
    cases h : (C.view u C.b).presence
    · rfl
    · have h' := (C.presence u C.b C.a (Ne.symm C.hab)).1 h
      rw [hy] at h'
      exact absurd h' hna
  have htr : tr C.w.g.n (.osc c ap cont) (C.view u C.b) = (.osc (c + 1) ap cont, .stay) := by
    simp [tr, oscStep, hpres, hc]
  obtain ⟨e1, e2, e3⟩ := stay_step C C.b hb hs hm htr
  exact ⟨e1.trans hy, e2, e3⟩

theorem y_hold0 (C : GenContext) {bn : Fin C.w.g.n} {ap c u : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hb : C.w.wake C.b ≤ u) (hy : C.node u C.b = bn) (hs : (C.state u C.b).stopped = false)
    (hm : C.memory u C.b = .osc c ap cont) (had : Adj C.w.g bn (C.node u C.a)) :
    C.node (u + 1) C.b = bn ∧ (C.state (u + 1) C.b).stopped = false ∧
      C.memory (u + 1) C.b = .yHold 0 ap cont := by
  have hpres : (C.view u C.b).presence = true := by
    rw [C.presence u C.b C.a (Ne.symm C.hab), hy]; exact had
  have htr : tr C.w.g.n (.osc c ap cont) (C.view u C.b) = (.yHold 0 ap cont, .stay) := by
    simp [tr, oscStep, hpres]
  obtain ⟨e1, e2, e3⟩ := stay_step C C.b hb hs hm htr
  exact ⟨e1.trans hy, e2, e3⟩

theorem y_hold (C : GenContext) {bn : Fin C.w.g.n} {ap c u : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hb : C.w.wake C.b ≤ u) (hy : C.node u C.b = bn) (hs : (C.state u C.b).stopped = false)
    (hm : C.memory u C.b = .yHold c ap cont) (hc : c < 2 * C.w.g.n) :
    C.node (u + 1) C.b = bn ∧ (C.state (u + 1) C.b).stopped = false ∧
      C.memory (u + 1) C.b = .yHold (c + 1) ap cont := by
  have htr : tr C.w.g.n (.yHold c ap cont) (C.view u C.b) = (.yHold (c + 1) ap cont, .stay) := by
    simp [tr, hc]
  obtain ⟨e1, e2, e3⟩ := stay_step C C.b hb hs hm htr
  exact ⟨e1.trans hy, e2, e3⟩

theorem y_out (C : GenContext) {bn : Fin C.w.g.n} {ap c u : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hb : C.w.wake C.b ≤ u) (hy : C.node u C.b = bn) (hs : (C.state u C.b).stopped = false)
    (hm : C.memory u C.b = .osc c ap cont) (hna : ¬ Adj C.w.g bn (C.node u C.a))
    (hc : ¬ c + 1 < 4 * C.w.g.n) (hap : ap < C.w.g.deg bn) :
    C.node (u + 1) C.b = C.w.g.nbr bn ap ∧ (C.state (u + 1) C.b).stopped = false ∧
      C.memory (u + 1) C.b = .oscA ap cont ∧
      (C.state (u + 1) C.b).entry = some (C.w.g.back bn ap) := by
  have hpres : (C.view u C.b).presence = false := by
    cases h : (C.view u C.b).presence
    · rfl
    · have h' := (C.presence u C.b C.a (Ne.symm C.hab)).1 h
      rw [hy] at h'
      exact absurd h' hna
  have htr : tr C.w.g.n (.osc c ap cont) (C.view u C.b) = (.oscA ap cont, .move ap) := by
    simp [tr, oscStep, hpres, hc]
  have e := move_step C C.b hb hs hm htr (by rw [hy]; exact hap)
  rw [hy] at e
  exact e

theorem y_back (C : GenContext) {ap e u : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hb : C.w.wake C.b ≤ u) (hs : (C.state u C.b).stopped = false)
    (hm : C.memory u C.b = .oscA ap cont) (hent : (C.state u C.b).entry = some e)
    (he : e < C.w.g.deg (C.node u C.b)) :
    C.node (u + 1) C.b = C.w.g.nbr (C.node u C.b) e ∧ (C.state (u + 1) C.b).stopped = false ∧
      C.memory (u + 1) C.b = .osc 0 ap cont := by
  have hent' : (C.view u C.b).entry = some e := hent
  have htr : tr C.w.g.n (.oscA ap cont) (C.view u C.b) = (.osc 0 ap cont, .move e) := by
    simp [tr, hent']
  have h := move_step C C.b hb hs hm htr he
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- One period of Y's oscillation while X does not trigger. -/
theorem period (C : GenContext) {bn an : Fin C.w.g.n} {ap : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hP : YPlan C bn an ap cont) {t : ℕ} {p2 : Bool} (hb : C.w.wake C.b ≤ t)
    (hY : YAt C bn ap cont t 1) (hX : XWaitM C t p2 false)
    (hnt : ¬ (C.w.wake C.a ≤ t ∧ p2 = true)) :
    YAt C bn ap cont (t + 4 * C.w.g.n + 1) 1 ∧
      (∃ q, XWaitM C (t + 4 * C.w.g.n + 1) q false ∧
        (C.w.wake C.a + 2 ≤ t + 4 * C.w.g.n + 1 → q = true)) ∧
      ∀ u, t ≤ u → u ≤ t + 4 * C.w.g.n + 1 →
        C.node u C.a = C.x ∧ (C.node u C.b = bn ∨ C.node u C.b = an) := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hA : ∀ k, 1 ≤ k → k + 2 ≤ 4 * C.w.g.n →
      YAt C bn ap cont (t + k) (k + 1) ∧ XWaitM C (t + k) false false ∧
        ∀ u, t ≤ u → u ≤ t + k → C.node u C.a = C.x ∧ C.node u C.b = bn := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rw [show t + (k + 1) = t + k + 1 by omega]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hxna : ¬ Adj C.w.g bn (C.node t C.a) := by rw [hX.2.1]; exact hP.1
        have hX1 := x_quiet C hP.1 hX hnt hY.1
        have hY1 := y_osc C hb hY.1 hY.2.1 hY.2.2 hxna (by omega)
        refine ⟨hY1, hX1, ?_⟩
        intro u h1 h2
        rcases (show u = t ∨ u = t + 0 + 1 by omega) with rfl | rfl
        · exact ⟨hX.2.1, hY.1⟩
        · exact ⟨hX1.2.1, hY1.1⟩
      · obtain ⟨hYk, hXk, hpos⟩ := ih (by omega) (by omega)
        have hxna : ¬ Adj C.w.g bn (C.node (t + k) C.a) := by rw [hXk.2.1]; exact hP.1
        have hX1 := x_quiet C hP.1 hXk (by simp) hYk.1
        have hY1 := y_osc C (by omega) hYk.1 hYk.2.1 hYk.2.2 hxna (by omega)
        refine ⟨hY1, hX1, ?_⟩
        intro u h1 h2
        by_cases hu : u ≤ t + k
        · exact hpos u h1 hu
        · obtain rfl : u = t + k + 1 := by omega
          exact ⟨hX1.2.1, hY1.1⟩
  obtain ⟨hYa, hXa, hposA⟩ := hA (4 * C.w.g.n - 2) (by omega) (by omega)
  have hports := C.hw.1.1 bn ap hP.2.2.2.1
  have hxna : ¬ Adj C.w.g bn (C.node (t + (4 * C.w.g.n - 2)) C.a) := by
    rw [hXa.2.1]; exact hP.1
  have hY2 := y_out C (by omega) hYa.1 hYa.2.1 hYa.2.2 hxna (by omega) hP.2.2.2.1
  have hX2 := x_quiet C hP.1 hXa (by simp) hYa.1
  have hYan : C.node (t + (4 * C.w.g.n - 2) + 1) C.b = an := hY2.1.trans hP.2.2.2.2.1
  have hY3 := y_back C (by omega) hY2.2.1 hY2.2.2.1 hY2.2.2.2 (by rw [hY2.1]; exact hports.1)
  rw [hY2.1, hports.2.1] at hY3
  obtain ⟨q, hX3, hq⟩ := x_seen C hP.2.2.1 hX2 hYan
  have hxna3 : ¬ Adj C.w.g bn (C.node (t + (4 * C.w.g.n - 2) + 1 + 1) C.a) := by
    rw [hX3.2.1]; exact hP.1
  have hY4 := y_osc C (by omega) hY3.1 hY3.2.1 hY3.2.2 hxna3 (by omega)
  obtain ⟨q', hX4, hq'⟩ := x_shift C hP.1 hX3 hY3.1
  have e : t + (4 * C.w.g.n - 2) + 1 + 1 + 1 = t + 4 * C.w.g.n + 1 := by omega
  rw [e] at hY4 hX4
  refine ⟨hY4, ⟨q', hX4, fun h => (hq' (by omega)).trans (hq (by omega))⟩, ?_⟩
  intro u h1 h2
  by_cases hu : u ≤ t + (4 * C.w.g.n - 2)
  · obtain ⟨h3, h4⟩ := hposA u h1 hu
    exact ⟨h3, Or.inl h4⟩
  · rcases (show u = t + (4 * C.w.g.n - 2) + 1 ∨ u = t + (4 * C.w.g.n - 2) + 1 + 1 ∨
        u = t + 4 * C.w.g.n + 1 by omega) with rfl | rfl | rfl
    · exact ⟨hX2.2.1, Or.inr hYan⟩
    · exact ⟨hX3.2.1, Or.inl hY3.1⟩
    · exact ⟨hX4.2.1, Or.inl hY4.1⟩

/-- X triggers within `4 n + 2` rounds of its wake-up (or at once). -/
theorem reach (C : GenContext) {bn an : Fin C.w.g.n} {ap : ℕ} {cont : Option (List (ℕ × ℕ))}
    (hP : YPlan C bn an ap cont) : ∀ (m t : ℕ) (p2 : Bool),
    C.w.wake C.a + 2 ≤ t + m → C.w.wake C.b ≤ t → YAt C bn ap cont t 1 →
    XWaitM C t p2 false → (C.w.wake C.a + 2 ≤ t → p2 = true) →
    ∃ T, t ≤ T ∧ T ≤ max t (C.w.wake C.a + 4 * C.w.g.n + 2) ∧ YAt C bn ap cont T 1 ∧
      C.w.wake C.a ≤ T ∧ XWaitM C T true false ∧
      ∀ u, t ≤ u → u ≤ T → C.node u C.a = C.x ∧ (C.node u C.b = bn ∨ C.node u C.b = an) := by
  intro m
  induction m with
  | zero =>
    intro t p2 hm hb hY hX hp2
    have h2 := hp2 (by omega)
    subst h2
    refine ⟨t, le_rfl, le_max_left _ _, hY, by omega, hX, ?_⟩
    intro u h1 h2
    obtain rfl : u = t := by omega
    exact ⟨hX.2.1, Or.inl hY.1⟩
  | succ m ih =>
    intro t p2 hm hb hY hX hp2
    by_cases htrig : C.w.wake C.a ≤ t ∧ p2 = true
    · obtain ⟨hw, rfl⟩ := htrig
      refine ⟨t, le_rfl, le_max_left _ _, hY, hw, hX, ?_⟩
      intro u h1 h2
      obtain rfl : u = t := by omega
      exact ⟨hX.2.1, Or.inl hY.1⟩
    · have hlt : t < C.w.wake C.a + 2 := by
        by_contra h
        exact htrig ⟨by omega, hp2 (by omega)⟩
      obtain ⟨hY', ⟨q, hX', hq⟩, hpos⟩ := period C hP hb hY hX htrig
      obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ :=
        ih (t + 4 * C.w.g.n + 1) q (by omega) (by omega) hY' hX' hq
      refine ⟨T, by omega, ?_, h3, h4, h5, ?_⟩
      · have hmax : max (t + 4 * C.w.g.n + 1) (C.w.wake C.a + 4 * C.w.g.n + 2) =
            C.w.wake C.a + 4 * C.w.g.n + 2 := max_eq_right (by omega)
        rw [hmax] at h2
        exact le_trans h2 (le_max_right _ _)
      · intro u hu1 hu2
        by_cases hu : u ≤ t + 4 * C.w.g.n + 1
        · exact hpos u hu1 hu
        · exact h6 u (by omega) hu2

theorem x_trigger (C : GenContext) {bn : Fin C.w.g.n} (hna : ¬ Adj C.w.g bn C.x) {u : ℕ}
    (hw : C.w.wake C.a ≤ u) (hX : XWaitM C u true false) (hy : C.node u C.b = bn) :
    XP C (u + 1) 0 := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  obtain ⟨h1, h2, h3⟩ := hX
  have hm : C.memory u C.a = .xWait true false := by
    rcases h3 with ⟨_, _, h, _⟩ | ⟨_, hm⟩
    · exact absurd h (by decide)
    · exact hm
  have hpres := xpres_false C hna h2 hy
  have htr : tr C.w.g.n (.xWait true false) (C.view u C.a) = (.xPOut 0, .move 0) := by
    simp [tr, xWaitStep, hpres]
  have e := move_step C C.a hw h1 hm htr
    (by rw [h2]; exact tcDeg_pos C.w.g C.hw.2.1 hn C.x)
  rw [h2] at e
  exact e

theorem x_out (C : GenContext) {u j : ℕ} (hw : C.w.wake C.a ≤ u) (hXP : XP C u j)
    (hj : j < C.w.g.deg C.x) :
    C.node (u + 1) C.a = C.x ∧ (C.state (u + 1) C.a).stopped = false ∧
      C.memory (u + 1) C.a = .xPBack j := by
  have hent : (C.view u C.a).entry = some (C.w.g.back C.x j) := hXP.2.2.2
  have htr : tr C.w.g.n (.xPOut j) (C.view u C.a) = (.xPBack j, .move (C.w.g.back C.x j)) := by
    simp [tr, hent]
  have hports := C.hw.1.1 C.x j hj
  have e := move_step C C.a hw hXP.2.1 hXP.2.2.1 htr (by rw [hXP.1]; exact hports.1)
  rw [hXP.1, hports.2.1] at e
  exact ⟨e.1, e.2.1, e.2.2.1⟩

theorem x_backm (C : GenContext) {u j : ℕ} (hw : C.w.wake C.a ≤ u) (hx : C.node u C.a = C.x)
    (hs : (C.state u C.a).stopped = false) (hm : C.memory u C.a = .xPBack j)
    (hj : j + 1 < C.w.g.deg C.x) : XP C (u + 1) (j + 1) := by
  have hdeg : (C.view u C.a).deg = C.w.g.deg C.x := by
    change C.w.g.deg (C.node u C.a) = _
    rw [hx]
  have htr : tr C.w.g.n (.xPBack j) (C.view u C.a) = (.xPOut (j + 1), .move (j + 1)) := by
    simp [tr, hdeg, hj]
  have e := move_step C C.a hw hs hm htr (by rw [hx]; exact hj)
  rw [hx] at e
  exact e

theorem x_backl (C : GenContext) {u j : ℕ} (hw : C.w.wake C.a ≤ u) (hx : C.node u C.a = C.x)
    (hs : (C.state u C.a).stopped = false) (hm : C.memory u C.a = .xPBack j)
    (hj : ¬ j + 1 < C.w.g.deg C.x) :
    C.node (u + 1) C.a = C.x ∧ (C.state (u + 1) C.a).stopped = false ∧
      C.memory (u + 1) C.a = .xRest 0 := by
  have hdeg : (C.view u C.a).deg = C.w.g.deg C.x := by
    change C.w.g.deg (C.node u C.a) = _
    rw [hx]
  have htr : tr C.w.g.n (.xPBack j) (C.view u C.a) = (.xRest 0, .stay) := by
    simp [tr, hdeg, hj]
  obtain ⟨e1, e2, e3⟩ := stay_step C C.a hw hs hm htr
  exact ⟨e1.trans hx, e2, e3⟩

/-- X's probe: out by port `j` at round `T + 2 j + 1`; before, on `x` or a neighbour of it. -/
theorem probe (C : GenContext) {bn : Fin C.w.g.n} (hna : ¬ Adj C.w.g bn C.x) {T : ℕ}
    (hw : C.w.wake C.a ≤ T) (hX : XWaitM C T true false) (hy : C.node T C.b = bn) :
    ∀ j, j < C.w.g.deg C.x → XP C (T + 2 * j + 1) j ∧
      ∀ u, T ≤ u → u ≤ T + 2 * j + 1 →
        (C.node u C.a = C.x ∨ ∃ i, i < C.w.g.deg C.x ∧ C.node u C.a = C.w.g.nbr C.x i) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have h := x_trigger C hna hw hX hy
    refine ⟨h, ?_⟩
    intro u h1 h2
    rcases (show u = T ∨ u = T + 1 by omega) with rfl | rfl
    · exact Or.inl hX.2.1
    · exact Or.inr ⟨0, hj, h.1⟩
  | succ j ih =>
    intro hj
    obtain ⟨hp, hpos⟩ := ih (by omega)
    have hb1 := x_out C (by omega) hp (by omega)
    have hb2 := x_backm C (by omega) hb1.1 hb1.2.1 hb1.2.2 hj
    rw [show T + 2 * (j + 1) + 1 = T + 2 * j + 1 + 1 + 1 by omega]
    refine ⟨hb2, ?_⟩
    intro u h1 h2
    by_cases hu : u ≤ T + 2 * j + 1
    · exact hpos u h1 hu
    · rcases (show u = T + 2 * j + 1 + 1 ∨ u = T + 2 * j + 1 + 1 + 1 by omega) with rfl | rfl
      · exact Or.inl hb1.1
      · exact Or.inr ⟨j + 1, hj, hb2.1⟩

/-- Y after the trigger round: oscillating until it senses X, then holding. -/
theorem yh (C : GenContext) {bn : Fin C.w.g.n} {ap : ℕ} {cont : Option (List (ℕ × ℕ))} {T : ℕ}
    (hb : C.w.wake C.b ≤ T) (hY : YAt C bn ap cont T 1) :
    ∀ r, r ≤ 2 * C.w.g.n - 1 → YH C bn ap cont T r := by
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨hY.1, hY.2.1, Or.inl ⟨hY.2.2, fun v hv => absurd hv (Nat.not_lt_zero _)⟩⟩
  | succ r ih =>
    intro hr
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    unfold YH
    rw [show T + (r + 1) = T + r + 1 by omega]
    rcases h3 with ⟨hm, hnv⟩ | ⟨c, hc, hm⟩
    · by_cases hadj : Adj C.w.g bn (C.node (T + r) C.a)
      · obtain ⟨e1, e2, e3⟩ := y_hold0 C (by omega) h1 h2 hm hadj
        exact ⟨e1, e2, Or.inr ⟨0, by omega, e3⟩⟩
      · obtain ⟨e1, e2, e3⟩ := y_osc C (by omega) h1 h2 hm hadj (by omega)
        refine ⟨e1, e2, Or.inl ⟨e3, ?_⟩⟩
        intro v hv
        by_cases hvr : v < r
        · exact hnv v hvr
        · obtain rfl : v = r := by omega
          exact hadj
    · obtain ⟨e1, e2, e3⟩ := y_hold C (by omega) h1 h2 hm (by omega)
      exact ⟨e1, e2, Or.inr ⟨c + 1, by omega, e3⟩⟩

/-- **The signal**: Y oscillates (`4 n` rounds on `bn`, one on `an`) until X, awake, sees
presence, absence, absence; X probes every port of `x` out and back (`≤ 2 deg x` rounds) and
starts resting; Y senses X on `an` (a neighbour of `bn`) and holds, its counter still below
`2 n`. -/
theorem gen_signal (C : GenContext) {t1 : ℕ} {bn an : Fin C.w.g.n} {ap : ℕ}
    {cont : Option (List (ℕ × ℕ))} (hA : Approached C t1 bn an ap cont) :
    ∃ t2 c, t1 ≤ t2 ∧ t2 ≤ max t1 (C.w.wake C.a) + 6 * C.w.g.n + 6 ∧ c < 2 * C.w.g.n ∧
      (∀ t, t1 ≤ t → t ≤ t2 → C.node t C.a ≠ C.node t C.b ∧ C.node t C.b ≠ C.x) ∧
      C.w.wake C.a ≤ t2 ∧ C.node t2 C.a = C.x ∧ (C.state t2 C.a).stopped = false ∧
      C.memory t2 C.a = .xRest 0 ∧
      C.node t2 C.b = bn ∧ (C.state t2 C.b).stopped = false ∧
      C.memory t2 C.b = .yHold c ap cont := by
  obtain ⟨hwb, hP, -, hy1, hs1, hm1, ⟨p2, hX1, hp2⟩, -⟩ := hA
  have hn : 3 ≤ C.w.g.n := C.hw.2.2.2.1.2
  have hdpos : 0 < C.w.g.deg C.x := tcDeg_pos C.w.g C.hw.2.1 hn C.x
  have hdlt := deg_lt C C.x
  obtain ⟨T, hT1, hT2, hYT, hwT, hXT, hposT⟩ :=
    reach C hP (C.w.wake C.a + 2) t1 p2 (by omega) (by omega) ⟨hy1, hs1, hm1⟩ hX1 hp2
  have hprobe := probe C hP.1 hwT hXT hYT.1
  obtain ⟨hpd, hposP⟩ := hprobe (C.w.g.deg C.x - 1) (by omega)
  have hB := x_out C (by omega) hpd (by omega)
  have hR := x_backl C (by omega) hB.1 hB.2.1 hB.2.2 (by omega)
  have e2 : T + 2 * (C.w.g.deg C.x - 1) + 1 + 1 + 1 = T + (2 * C.w.g.deg C.x + 1) := by omega
  have hR' := hR
  rw [e2] at hR'
  have hYH := yh C (by omega) hYT (2 * C.w.g.deg C.x + 1) (by omega)
  obtain ⟨hyb, hys, hcases⟩ := hYH
  have han : an ≠ C.x := by
    intro h
    obtain ⟨p, hp, he⟩ := hP.2.2.1
    exact C.hw.1.2.1 an p hp (he.trans h.symm)
  obtain ⟨c, hc, hm⟩ : ∃ c, c < 2 * C.w.g.n ∧
      C.memory (T + (2 * C.w.g.deg C.x + 1)) C.b = .yHold c ap cont := by
    rcases hcases with ⟨_, hnv⟩ | ⟨c, hc, hm⟩
    · exfalso
      obtain ⟨j0, hj0, hj0e⟩ := C.adj_symm hP.2.2.1
      have hx0 := (hprobe j0 hj0).1.1
      rw [show T + 2 * j0 + 1 = T + (2 * j0 + 1) by omega] at hx0
      apply hnv (2 * j0 + 1) (by omega)
      rw [hx0, hj0e]
      exact ⟨ap, hP.2.2.2.1, hP.2.2.2.2.1⟩
    · exact ⟨c, by omega, hm⟩
  have hmax : max t1 (C.w.wake C.a + 4 * C.w.g.n + 2) ≤
      max t1 (C.w.wake C.a) + 4 * C.w.g.n + 2 := by
    apply max_le
    · have := le_max_left t1 (C.w.wake C.a); omega
    · have := le_max_right t1 (C.w.wake C.a); omega
  refine ⟨T + (2 * C.w.g.deg C.x + 1), c, by omega, by omega, hc, ?_, by omega, hR'.1,
    hR'.2.1, hR'.2.2, hyb, hys, hm⟩
  intro u h1 h2
  by_cases hu : u ≤ T
  · obtain ⟨hxa, hyb'⟩ := hposT u h1 hu
    rw [hxa]
    rcases hyb' with h | h <;> rw [h]
    · exact ⟨fun h' => hP.2.1 h'.symm, hP.2.1⟩
    · exact ⟨fun h' => han h'.symm, han⟩
  · obtain ⟨r, rfl⟩ : ∃ r, u = T + r := ⟨u - T, by omega⟩
    have hYr := (yh C (by omega) hYT r (by omega)).1
    have hxu : C.node (T + r) C.a = C.x ∨
        ∃ i, i < C.w.g.deg C.x ∧ C.node (T + r) C.a = C.w.g.nbr C.x i := by
      by_cases hu2 : T + r ≤ T + 2 * (C.w.g.deg C.x - 1) + 1
      · exact hposP (T + r) (by omega) hu2
      · rcases (show T + r = T + 2 * (C.w.g.deg C.x - 1) + 1 + 1 ∨
            T + r = T + 2 * (C.w.g.deg C.x - 1) + 1 + 1 + 1 by omega) with h | h
        · rw [h]; exact Or.inl hB.1
        · rw [h]; exact Or.inl hR.1
    rw [hYr]
    refine ⟨?_, hP.2.1⟩
    rcases hxu with h | ⟨i, hi, h⟩ <;> rw [h]
    · exact fun h' => hP.2.1 h'.symm
    · intro h'
      exact hP.1 (C.adj_symm ⟨i, hi, h'⟩)

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourGenSignal
