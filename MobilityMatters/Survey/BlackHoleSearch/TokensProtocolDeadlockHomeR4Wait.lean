module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.Shared.Sus4wComputeWaitfor
public import MobilityMatters.Survey.BlackHoleSearch.TokensInterpreterHalts
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.Shared.DegreeTwoLe

@[expose] public section

/-!
# Dobrev token protocol, stuck configurations: an uninformed agent waiting in `sus4` waits on port #1 (hub #3143 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), §3 rule R4 (p. 35) and Alg. 6 Suspend (p. 37); used in the proof of Lemma 16 (p. 43, par. 3). Piece of the proof of Lemma 16 (p. 43, "eventually no token in H") for
`dobrev_stuck_home_empty` (TokensProtocolDeadlockHome.lean, hub #3143). A configuration is *stuck* if it
is `Reachable`, no agent is `Enabled` or in transit, and some agent `j` is neither dead nor done; `ports`
is Lemma 15 (p. 43) in its static form.

| source | Lean name | status |
|---|---|---|
| p. 35 R4 trigger + p. 37 Alg. 6 wait: an uninformed suspended agent is woken by a free port #1 | `dobrev_sus4_waits_port0` | PROVED (every black-hole position `b`, every `Reachable` configuration of `dobrevProtocol`) |
| p. 37 Alg. 6: per-agent invariant of Suspend (empty hand after the H put, trace back to H, `sus4` waits at H on the centre and on port #1) | `sus4w_Inv`, `sus4w_own`, `sus4w_inv` | PROVED |
| Alg. 6 frames `sus0`–`sus4` and the progress scan, one frame / one `exec` run | `sus4w_SR`, `sus4w_step`, `sus4w_exec` | PROVED |
| model fact: 2-connected simple graphs have degree ≥ 2 (so the moves to `Sr` and back are taken) | `sus4w_two_le_degree` | PROVED (application of `Shared.DegreeTwoLe.degree_two_le`) |
| model fact: transit and entry ports are valid ports (any protocol) | `sus4w_valid` | PROVED |

Proof. `TokensInterpreterHalts` gives the stack shapes (`Good`) and that `exec` stops within 256 frames,
so a stored memory with top frame `sus4` is `[sus4, mainLoop]` and was produced by the `sus4` wait
itself (`sus4w_step`, `sus4w_exec`: a chain of control frames reaching that wait starts from `sus2`,
`sus3` or `sus4`, and unless it starts at H in one of those frames a `home` frame has returned, so the
trace is empty). The invariant `sus4w_Inv` follows the agent through Suspend: the H put leaves the
hand empty (`sus1`), the moves to `Sr` and back are taken (degree ≥ 2, entry ports valid), so the trace
is empty again at H; there R4 (`r4auto`, not inhibited on these stacks) replaces the stack when port
#1 is free, hence the `sus4` wait that is reached sees a token on port #1 and adds port #1 to the
waiting set (Alg. 6). From `[sus4, mainLoop]` with an empty hand every request is legal, so the guard
never keeps that state with another waiting set; other agents' steps leave the agent's state, hand,
status and waiting set unchanged. No hypothesis `b ≠ H` is needed.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Control stacks of Suspend after the H put (`sus1`–`sus4`, the progress scan above `sus3`). -/
def sus4w_Reg (s : List Fr) : Prop :=
  s = [.sus1, .mainLoop] ∨ s = [.sus2, .mainLoop] ∨ s = [.sus4, .mainLoop] ∨ Fr.sus3 ∈ s

/-- Stacks from which a step can reach the `sus4` wait without a `home` frame returning at H. -/
def sus4w_Z (s : List Fr) : Prop :=
  s = [.sus2, .mainLoop] ∨ s = [.sus3, .mainLoop] ∨ s = [.sus4, .mainLoop] ∨
    ∃ x, s = [.scan x false true, .sus3, .mainLoop]

/-- What one frame result says about the Suspend stacks (control result, atomic result, end). -/
def sus4w_SR (v : NView) (f : Fr) (m : Mem) : Res → Prop
  | .ctl m2 =>
    (sus4w_Reg m2.stk → sus4w_Reg (f :: m.stk) ∧ m2.dang1 = m.dang1 ∧ m2.sr1 = m.sr1) ∧
    (sus4w_Z m2.stk → m.trace = [] ∨ sus4w_Z (f :: m.stk)) ∧
    (m2.stk = [.sus0, .mainLoop] → m.trace = [] ∨ f :: m.stk = [.sus0, .mainLoop]) ∧
    m2.stk ≠ [.sus1, .mainLoop]
  | .act o a wf m' =>
    (m'.stk = [.sus4, .mainLoop] → f :: m.stk = [.sus4, .mainLoop] ∧ o = none ∧ a = .wait ∧
      wf = none :: (if m'.dang1 && !m'.sr1 && decide (0 < tok v (some 0)) then [some 0] else []) ∧
      m'.dang1 = m.dang1 ∧ m'.sr1 = m.sr1) ∧
    (sus4w_Reg m'.stk → m'.stk ≠ [.sus1, .mainLoop] → o = none ∧ sus4w_Reg (f :: m.stk)) ∧
    (m'.stk = [.sus1, .mainLoop] → f :: m.stk = [.sus0, .mainLoop] ∧ o = some (true, none) ∧
      a = .go (primP m')) ∧
    (m'.stk = [.sus2, .mainLoop] → f :: m.stk = [.sus1, .mainLoop]) ∧
    (m'.stk = [.sus0, .mainLoop] → f :: m.stk = [.sus0, .mainLoop] ∧ a = .wait) ∧
    m'.stk ≠ [.sus3, .mainLoop] ∧ (∀ x, m'.stk ≠ [.scan x false true, .sus3, .mainLoop])
  | .fin _ m' => m'.stk = [.mainLoop]

open TokensInterpreterHalts in
/-- One frame of group 0 (given `Good` stacks) satisfies the Suspend-stack relation `sus4w_SR`: the result of `step1` respects the `sus0`–`sus4` stack bookkeeping. -/
theorem sus4w_step0 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 0)
    (hg : Good (f :: m.stk)) : sus4w_SR v f m (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1] <;>
    repeat' split
  all_goals simp_all [sus4w_SR, sus4w_Reg, sus4w_Z, push]

open TokensInterpreterHalts in
/-- One frame of group 1 (given `Good` stacks) satisfies the Suspend-stack relation `sus4w_SR` for `step1`. -/
theorem sus4w_step1 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 1)
    (hg : Good (f :: m.stk)) : sus4w_SR v f m (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, IsW, IsX, IsT, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1] <;>
    repeat' split
  all_goals simp_all [sus4w_SR, sus4w_Reg, sus4w_Z, push]

open TokensInterpreterHalts in
/-- One frame of group 2 (given `Good` stacks) satisfies the Suspend-stack relation `sus4w_SR` for `step1`. -/
theorem sus4w_step2 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 2)
    (hg : Good (f :: m.stk)) : sus4w_SR v f m (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx, IsC] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' split
  all_goals simp_all [sus4w_SR, sus4w_Reg, sus4w_Z, push]

open TokensInterpreterHalts in
/-- One frame of group 3 (given `Good` stacks) satisfies the Suspend-stack relation `sus4w_SR` for `step1`. -/
theorem sus4w_step3 (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grp f = 3)
    (hg : Good (f :: m.stk)) : sus4w_SR v f m (step1 N Δ v m f) := by
  cases f <;> simp only [grp] at hf <;> (try exact absurd hf (by decide)) <;>
    simp only [Good, Ctx] at hg <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
    simp only [step1, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' split
  all_goals simp_all [sus4w_SR, sus4w_Reg, sus4w_Z, push, addNode, addQuasi, primP]

open TokensInterpreterHalts in
/-- Every frame on a `Good` stack satisfies `sus4w_SR` for `step1`; the four frame groups are combined from `sus4w_step0`–`sus4w_step3`. -/
theorem sus4w_step (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hg : Good (f :: m.stk)) :
    sus4w_SR v f m (step1 N Δ v m f) := by
  have : grp f = 0 ∨ grp f = 1 ∨ grp f = 2 ∨ grp f = 3 := by
    cases f <;> simp [grp]
  rcases this with h | h | h | h
  · exact sus4w_step0 N Δ v m f h hg
  · exact sus4w_step1 N Δ v m f h hg
  · exact sus4w_step2 N Δ v m f h hg
  · exact sus4w_step3 N Δ v m f h hg

open TokensInterpreterHalts in
/-- A run of `exec` that stops (`ExecStops`) on a `Good` stack and returns `r` is a chain of control frames ending in one frame `f` that produces `r` atomically or finishes. The last frame's memory `m1` keeps the trace and pending port, and the `sus4w_Reg`, `sus4w_Z`, `sus0` and `sus1` stack facts of the end frame are transported back to the start stack. -/
theorem sus4w_exec (N Δ : ℕ) (v : NView) : ∀ (n : ℕ) (m : Mem), Good m.stk →
    ExecStops N Δ v n m → ∀ (r : Res), exec N Δ v n m = r →
    ∃ m1 f, Good (f :: m1.stk) ∧ step1 N Δ v m1 f = r ∧ (∀ m2, r ≠ .ctl m2) ∧
      m1.trace = m.trace ∧ m1.pending = m.pending ∧
      (sus4w_Reg (f :: m1.stk) → sus4w_Reg m.stk ∧ m1.dang1 = m.dang1 ∧ m1.sr1 = m.sr1) ∧
      (sus4w_Z (f :: m1.stk) → m.trace = [] ∨ sus4w_Z m.stk) ∧
      (f :: m1.stk = [.sus0, .mainLoop] → m.trace = [] ∨ m.stk = [.sus0, .mainLoop]) ∧
      (f :: m1.stk = [.sus1, .mainLoop] → m.stk = [.sus1, .mainLoop])
  | 0, _, _, hs, _, _ => hs.elim
  | n + 1, m, hg, hs, r, he => by
    rw [exec] at he
    rw [ExecStops] at hs
    split at hs
    · rename_i hstk; rw [hstk] at hg; exact hg.elim
    · rename_i fr rest hstk
      have hg' : Good (fr :: ({ m with stk := rest } : Mem).stk) := hstk ▸ hg
      rw [hstk] at he
      dsimp only at he
      have key := sus4w_step N Δ v { m with stk := rest } fr hg'
      have tp := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
      have gs := good_step N Δ v { m with stk := rest } fr hg'
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m2 | ⟨g, m'⟩
      · rw [h1] at he
        subst he
        refine ⟨{ m with stk := rest }, fr, hg', h1, fun _ h => Res.noConfusion h, rfl, rfl,
          fun h => ⟨by rw [hstk]; exact h, rfl, rfl⟩, fun h => Or.inr (by rw [hstk]; exact h),
          fun h => Or.inr (by rw [hstk]; exact h), fun h => by rw [hstk]; exact h⟩
      · rw [h1] at he hs key tp gs
        obtain ⟨m1, f1, hg1, hst1, hnc, ht, hp, hreg, hz, hz0, h1s⟩ :=
          sus4w_exec N Δ v n m2 gs hs r he
        simp only [sus4w_SR] at key
        simp only [TokensProtocolTraceSound.SR, TokensInterpreterHalts.resMem] at tp gs
        refine ⟨m1, f1, hg1, hst1, hnc, ht.trans tp.1, hp.trans tp.2, ?_, ?_, ?_, ?_⟩
        · intro h
          obtain ⟨h2, hd, hs'⟩ := hreg h
          obtain ⟨h3, hd', hs''⟩ := key.1 h2
          exact ⟨by rw [hstk]; exact h3, hd.trans hd', hs'.trans hs''⟩
        · intro h
          rcases hz h with h2 | h2
          · left; rw [← h2, tp.1]
          · rcases key.2.1 h2 with h3 | h3
            · left; exact h3
            · right; rw [hstk]; exact h3
        · intro h
          rcases hz0 h with h2 | h2
          · left; rw [← h2, tp.1]
          · rcases key.2.2.1 h2 with h3 | h3
            · left; exact h3
            · right; rw [hstk]; exact h3
        · intro h; exact absurd (h1s h) key.2.2.2
      · rw [h1] at he
        subst he
        refine ⟨{ m with stk := rest }, fr, hg', h1, fun _ h => Res.noConfusion h, rfl, rfl,
          fun h => ⟨by rw [hstk]; exact h, rfl, rfl⟩, fun h => Or.inr (by rw [hstk]; exact h),
          fun h => Or.inr (by rw [hstk]; exact h), fun h => by rw [hstk]; exact h⟩

/-! ## Graph facts -/

/-- In a 2-connected simple graph every node has at least two ports. -/
theorem sus4w_two_le_degree (w : GraphInst) (x : Fin w.n) : 2 ≤ w.G.degree x :=
  Shared.DegreeTwoLe.degree_two_le w x

/-- Waiting leaves the agent `.here`. -/
theorem sus4w_afterAct_wait {w : GraphInst} (y : Fin w.n) :
    afterAct (net w.G) y (.wait : MobilityMatters.Papers.BlackHoleModel.Action w.D) = .here := rfl

/-- Going through a valid port `q` (below the degree) puts the agent in transit on `q`. -/
theorem sus4w_afterAct_go {w : GraphInst} (y : Fin w.n) (q : Fin w.D) (hq : q.val < w.G.degree y) :
    afterAct (net w.G) y (.go q) = .transit q := by
  simp [afterAct, net, hq]

/-- If an action leaves the agent in transit on port `p`, then `p` is a valid port (below the degree) of the node. -/
theorem sus4w_afterAct_transit {w : GraphInst} (y : Fin w.n) (a : Action w.D) (p : Fin w.D)
    (h : afterAct (net w.G) y a = .transit p) : p.val < w.G.degree y := by
  cases a with
  | wait => simp [afterAct] at h
  | stop o => simp [afterAct] at h
  | go q =>
    unfold afterAct at h
    dsimp only at h
    split_ifs at h with hq
    cases h; exact hq

/-- Transit ports and entry ports are valid ports of the agent's node (any protocol). -/
theorem sus4w_valid (w : GraphInst) {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c : Configuration w k} (h : Reachable b P c) : ∀ j,
    (∀ q, c.agents.status j = .transit q → q.val < w.G.degree (c.agents.pos j)) ∧
    (∀ e, c.agents.entry j = some e → e.val < w.G.degree (c.agents.pos j)) := by
  induction h with
  | initial => intro j; simp [initial]
  | @next c0 d0 i death _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r _ _ _ =>
      intro j
      obtain ⟨_, h2, h3, h4⟩ := TokensProtocolTraceSound.compute_fields c0 i r
        ((P.rule (c0.agents.state i) (localView c0 i)))
      rw [h2, h3, h4]
      refine ⟨fun q hq => ?_, (ih j).2⟩
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hq
        exact sus4w_afterAct_transit _ _ _ hq
      · rw [Function.update_of_ne hji] at hq
        exact (ih j).1 q hq
    | arrival _ p tail transit _ safe r _ _ =>
      intro j
      obtain ⟨_, h2, h3, h4⟩ := TokensProtocolTraceSound.compute_fields (delivered c0 b i p) i r
        ((P.rule ((delivered c0 b i p).agents.state i) (localView (delivered c0 b i p) i)))
      rw [h2, h3, h4]
      have hp := (ih i).1 p transit
      by_cases hji : j = i
      · subst hji
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · rw [Function.update_self] at hq
          exact sus4w_afterAct_transit _ _ _ hq
        · simp only [delivered, arriveStep, net, safe, ite_false, Function.update_self] at he ⊢
          cases he
          exact w.G.rev_valid _ _ hp
      · refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · rw [Function.update_of_ne hji] at hq
          simp only [delivered, arriveStep, net, safe, ite_false, Function.update_of_ne hji] at hq ⊢
          exact (ih j).1 q hq
        · simp only [delivered, arriveStep, net, safe, ite_false, Function.update_of_ne hji] at he ⊢
          exact (ih j).2 e he
    | death _ p tail _ _ black =>
      intro j
      by_cases hji : j = i
      · subst hji
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · simp [destroy, delivered, arriveStep, net, black] at hq
        · simp only [destroy, delivered, arriveStep, net, black, ite_true] at he ⊢
          exact (ih j).2 e he
      · simp only [destroy, delivered, arriveStep, net, black, ite_true,
          Function.update_of_ne hji]
        exact ih j

/-! ## Arrival bookkeeping, R4 trigger, concrete frames -/

theorem sus4w_arrive_none (u : NView) (m : Mem) (h : m.pending = none) : arrive u m = m := by
  unfold arrive; rw [h]

/-- Arriving through entry port `e` with pending port `p` and an empty trace gives the trace `[(p, e)]`. -/
theorem sus4w_arrive_nil (u : NView) (m : Mem) (p e : ℕ) (hp : m.pending = some p)
    (he : u.entry = some e) (ht : m.trace = []) : (arrive u m).trace = [(p, e)] := by
  simp [arrive, hp, he, ht]

/-- Arriving with trace `[(q, e)]` and pending port `e` (the port that was just entered) empties the trace: the agent is back at H. -/
theorem sus4w_arrive_back (u : NView) (m : Mem) (q e e' : ℕ) (hp : m.pending = some e)
    (he : u.entry = some e') (ht : m.trace = [(q, e)]) : (arrive u m).trace = [] := by
  simp [arrive, hp, he, ht]

/-- R4 either leaves the memory unchanged or replaces the stack by `[r4go _, r4fin]`. -/
theorem sus4w_r4auto_cases (u : NView) (m : Mem) :
    r4auto u m = m ∨ (r4auto u m).stk = [.r4go (hasWake m.stk), .r4fin] := by
  unfold r4auto; split
  · right; rfl
  · left; rfl

/-- R4 does nothing when the trace is non-empty (the agent is not at H). -/
theorem sus4w_r4auto_trace (u : NView) (m : Mem) (h : m.trace ≠ []) : r4auto u m = m := by
  unfold r4auto
  have : m.trace.isEmpty = false := by simpa [List.isEmpty_iff] using h
  simp [this]

/-- If the trace is empty, `Sr1` is remembered dangerous and not known safe, R4 is not inhibited on the stack and R4 leaves the memory unchanged, then port #1 (port `0`) holds a token. -/
theorem sus4w_r4auto_tok (u : NView) (m : Mem) (ht : m.trace = []) (hd : m.dang1 = true)
    (hs : m.sr1 = false) (hi : inhibit m.stk = false) (hr : r4auto u m = m) :
    0 < tok u (some 0) := by
  by_contra h0
  have h0' : tok u (some 0) = 0 := by omega
  have hst := congrArg Mem.stk hr
  simp [r4auto, ht, hd, hs, hi, h0'] at hst
  have := congrArg List.length hst
  have hg : m.stk.length = 2 := by rw [← hst]; rfl
  rw [← hst] at hi
  simp [inhibit] at hi

open TokensInterpreterHalts in
/-- On a `Good` Suspend stack (`sus4w_Reg`), R4 is not inhibited and the stack is not an `[r4go _, r4fin]` stack. -/
theorem sus4w_reg_inhibit (s : List Fr) (hg : Good s) (hr : sus4w_Reg s) :
    inhibit s = false ∧ ∀ wk, s ≠ [.r4go wk, .r4fin] := by
  rcases s with _ | ⟨f, r⟩
  · exact hg.elim
  · cases f <;> simp only [Good, Ctx, HomeCtx, RouteCtx, IsW, IsX, IsT, IsC] at hg <;>
      (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;>
      simp_all [sus4w_Reg, inhibit]

/-- From stack `[sus1, mainLoop]`, `exec` for 256 frames returns an atomic result with no operation, the move back along `backP`, and next stack `[sus2, mainLoop]`. -/
theorem sus4w_exec_sus1 (N Δ : ℕ) (u : NView) (m : Mem) (hs : m.stk = [.sus1, .mainLoop])
    {o a wf m'} (h : exec N Δ u 256 m = .act o a wf m') :
    o = none ∧ a = .go (backP m) ∧ m'.stk = [.sus2, .mainLoop] := by
  rw [show (256 : ℕ) = 255 + 1 from rfl, exec, hs] at h
  simp only [step1] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- From stack `[sus4, mainLoop]` with empty trace, no pending port and empty hand, an atomic result of `exec` after R4 has no operation (`o = none`). -/
theorem sus4w_exec_sus4 (N Δ : ℕ) (u : NView) (m0 : Mem) (hs : m0.stk = [.sus4, .mainLoop])
    (ht : m0.trace = []) (hp : m0.pending = none) (hc : u.carried = 0) {o a wf m'}
    (h : exec N Δ u 256 (r4auto u (arrive u m0)) = .act o a wf m') : o = none := by
  rw [sus4w_arrive_none u m0 hp, show (256 : ℕ) = 253 + 1 + 1 + 1 from rfl] at h
  unfold r4auto at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hcond
    rw [exec] at h
    simp only [step1, hc, hcond.1.1.2, and_self, ite_true, push] at h
    rw [exec] at h
    simp only [List.cons_append, List.nil_append, step1, ht] at h
    rw [exec] at h
    simp only [step1] at h
    cases h; rfl
  · rw [exec] at h
    simp only [hs, step1] at h
    by_cases h0 : tok u none = 0
    · simp only [h0, ite_true, push] at h
      rw [exec] at h
      simp only [List.cons_append, List.nil_append, step1, hc, h0, lt_self_iff_false,
        ite_false] at h
      cases h; rfl
    · simp only [h0, ite_false] at h
      cases h; rfl

/-- The core reply of an atomic frame result. -/
noncomputable def sus4w_coreOf (o : Option (Bool × Option ℕ)) (a : GAct) (wf : List (Option ℕ)) (m' : Mem)
    (d : ℕ) : CReply :=
  match a with
  | .wait => ⟨o, Encodable.encode m', .wait, wf, none⟩
  | .go p => if p < d then ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩
    else ⟨o, Encodable.encode m', .wait, wf, none⟩

/-- When the decoded memory runs to an atomic result, `coreRule` is `sus4w_coreOf` of that result. -/
theorem sus4w_core_act (N Δ s : ℕ) (u : NView) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) {o a wf m'}
    (hR : exec N Δ u 256 (r4auto u (arrive u m0)) = .act o a wf m') :
    coreRule N Δ s u = sus4w_coreOf o a wf m' u.degree := by
  unfold coreRule
  rw [hd]
  dsimp only
  rw [hR]
  cases a <;> rfl

/-- The protocol's rule on an atomic result: if the operation is not legal (`opOK` false) the guard keeps the state, no operation, and waits; if legal, the rule's operation and waiting set come from the result, and the new state decodes to a memory with the same stack, trace, `dang1` and `sr1` as `m'`. A `.wait` keeps `m'`, and a `.go p` with `p` below the degree sets pending `p` and moves on port `p`. -/
theorem sus4w_rule_act (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hv : v.degree ≤ w.D)
    (m0 : Mem) (hd : Encodable.decode (α := Mem) s = some m0) {o a wf m'}
    (hR : exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
      .act o a wf m') :
    (opOK v (convOp w.D o) = false → ((dobrevProtocol w).rule s v).state = s ∧
       ((dobrevProtocol w).rule s v).operation = none ∧
       ((dobrevProtocol w).rule s v).action = .wait) ∧
    (opOK v (convOp w.D o) = true → ((dobrevProtocol w).rule s v).operation = convOp w.D o ∧
       ((dobrevProtocol w).rule s v).waitFor = (wf.filterMap (convPlace w.D)).toFinset ∧
       ∃ m'' : Mem, ((dobrevProtocol w).rule s v).state = Encodable.encode m'' ∧
         m''.stk = m'.stk ∧ m''.trace = m'.trace ∧ m''.dang1 = m'.dang1 ∧ m''.sr1 = m'.sr1 ∧
         (a = .wait → m'' = m' ∧ ((dobrevProtocol w).rule s v).action = .wait) ∧
         (∀ p, a = .go p → p < v.degree → m''.pending = some p ∧
           ∃ hp : p < w.D, ((dobrevProtocol w).rule s v).action = .go ⟨p, hp⟩)) := by
  have hc := sus4w_core_act w.n (delta w) s (forget v) m0 hd hR
  have hrule : (dobrevProtocol w).rule s v =
      ⟨(guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).operation,
       (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).state,
       (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).action,
       (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).waitFor,
       (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).output.map
         (toMapOutput w)⟩ := rfl
  rw [hrule, hc]
  cases a with
  | wait =>
    simp only [sus4w_coreOf]
    refine ⟨fun hok => ?_, fun hok => ?_⟩
    · simp [TokensProtocolImplementation.guard, decorate, hok, holdReply]
    · simp only [TokensProtocolImplementation.guard, decorate, hok, ite_true]
      refine ⟨?_, ?_, m', ?_⟩ <;> simp
  | go q =>
    have hfd : (forget v).degree = v.degree := rfl
    simp only [sus4w_coreOf]
    by_cases hq : q < v.degree
    · have hqD : q < w.D := lt_of_lt_of_le hq hv
      simp only [hfd, hq, ite_true]
      refine ⟨fun hok => ?_, fun hok => ?_⟩
      · simp [TokensProtocolImplementation.guard, decorate, hok, holdReply]
      · simp only [TokensProtocolImplementation.guard, decorate, hok, ite_true]
        refine ⟨?_, ?_, { m' with pending := some q }, ?_⟩ <;> simp [hqD]
    · simp only [hfd, hq, ite_false]
      refine ⟨fun hok => ?_, fun hok => ?_⟩
      · simp [TokensProtocolImplementation.guard, decorate, hok, holdReply]
      · simp only [TokensProtocolImplementation.guard, decorate, hok, ite_true]
        refine ⟨?_, ?_, m', ?_⟩ <;> simp_all

/-- When the run finishes (`.fin`), the rule's new state is the encoding of the final memory `m'`. -/
theorem sus4w_rule_fin (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (m0 : Mem) (hd : Encodable.decode (α := Mem) s = some m0) {g m'}
    (hR : exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
      .fin g m') :
    ((dobrevProtocol w).rule s v).state = Encodable.encode m' := by
  show (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).state = _
  have hc : coreRule w.n (delta w) s (forget v) = ⟨none, Encodable.encode m', .stop, [], some g⟩ := by
    unfold coreRule
    rw [hd]
    dsimp only
    rw [hR]
  rw [hc]
  simp [TokensProtocolImplementation.guard, decorate, convOp, opOK]

/-- `compute` updates the waiting set of agent `i` to the reply's `waitFor` and leaves the others unchanged. -/
theorem sus4w_compute_waitFor {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).waitFor = Function.update c.waitFor i a.waitFor :=
  compute_waitFor c i r a

/-- Choosing with no operation leaves the resources unchanged. -/
theorem sus4w_chosen_none {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    (h : Chosen r0 r i x none) : r = r0 := h

/-- After a put operation `some (true, p)` the agent's hand is empty (carry `0`). -/
theorem sus4w_chosen_put {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {p : Place w.D} (h : Chosen r0 r i x (some (true, p))) : r.carry i = 0 := by
  obtain ⟨_, _, rfl⟩ := h
  simp [replace]

/-! ## The per-agent invariant of the Suspend phase -/

/-- What an agent's decoded memory says in the Suspend phase (Alg. 6, p. 37): after the H put
(`sus1`–`sus4`) its hand is empty; `sus0`, `sus1`, `sus2` and `sus4` carry the trace that brings
it back to H; in `sus4` it waits at H on the centre and, if uninformed, on port #1. -/
def sus4w_Inv (w : GraphInst) {k : ℕ} (c : Configuration w k) (a : Fin k) : Prop :=
  ∀ m : Mem, Encodable.decode (α := Mem) (c.agents.state a) = some m →
    (m.stk = [.sus0, .mainLoop] → m.trace = [] ∧ m.pending = none) ∧
    (m.stk = [.sus1, .mainLoop] → m.trace = [] ∧ (∃ p, m.pending = some p) ∧
      c.agents.status a ≠ .here) ∧
    (m.stk = [.sus2, .mainLoop] → (∃ p e, m.trace = [(p, e)] ∧ m.pending = some e) ∧
      (c.agents.status a = .here → c.agents.entry a ≠ none)) ∧
    (sus4w_Reg m.stk → c.resources.carry a = 0) ∧
    m.stk ≠ [.sus3, .mainLoop] ∧ (∀ x, m.stk ≠ [.scan x false true, .sus3, .mainLoop]) ∧
    (m.stk = [.sus4, .mainLoop] → m.trace = [] ∧ m.pending = none ∧ c.agents.status a = .here ∧
      (m.dang1 = true → m.sr1 = false → ∃ q : Fin w.D, q.val = 0 ∧ some q ∈ c.waitFor a))

/-- The invariant `sus4w_Inv` of agent `a` transfers between configurations that agree on `a`'s state, status, entry, carry and waiting set. -/
theorem sus4w_transfer (w : GraphInst) {k : ℕ} {c d : Configuration w k} (a : Fin k)
    (hs : d.agents.state a = c.agents.state a) (ht : d.agents.status a = c.agents.status a)
    (he : d.agents.entry a = c.agents.entry a) (hc : d.resources.carry a = c.resources.carry a)
    (hw : d.waitFor a = c.waitFor a) (h : sus4w_Inv w c a) : sus4w_Inv w d a := by
  intro m hm
  rw [hs] at hm
  rw [ht, he, hc, hw]
  exact h m hm

open TokensInterpreterHalts in
/-- One computational step of the agent itself keeps the invariant. -/
theorem sus4w_own (w : GraphInst) {k : ℕ} (c0 : Configuration w k) (a : Fin k) (r : Resources w k)
    (hch : Chosen c0.resources r a (c0.agents.pos a)
      ((dobrevProtocol w).rule (c0.agents.state a) (localView c0 a)).operation)
    (hdeg : 2 ≤ w.G.degree (c0.agents.pos a))
    (hent : ∀ e, c0.agents.entry a = some e → e.val < w.G.degree (c0.agents.pos a))
    (m0 : Mem) (hd : Encodable.decode (α := Mem) (c0.agents.state a) = some m0)
    (hgood : Good m0.stk)
    (H0 : m0.stk = [.sus0, .mainLoop] → m0.trace = [] ∧ m0.pending = none)
    (H1 : m0.stk = [.sus1, .mainLoop] → m0.trace = [] ∧ (∃ p, m0.pending = some p) ∧
      c0.agents.entry a ≠ none)
    (H2 : m0.stk = [.sus2, .mainLoop] → (∃ p e, m0.trace = [(p, e)] ∧ m0.pending = some e) ∧
      c0.agents.entry a ≠ none)
    (H3 : sus4w_Reg m0.stk → c0.resources.carry a = 0)
    (H4 : m0.stk ≠ [.sus3, .mainLoop] ∧ ∀ x, m0.stk ≠ [.scan x false true, .sus3, .mainLoop])
    (H5 : m0.stk = [.sus4, .mainLoop] → m0.trace = [] ∧ m0.pending = none) :
    sus4w_Inv w (compute c0 a r ((dobrevProtocol w).rule (c0.agents.state a) (localView c0 a))) a := by
  set v := localView c0 a with hv
  set rep := (dobrevProtocol w).rule (c0.agents.state a) v with hrep
  set u := forget v with hu
  set X := arrive u m0 with hX
  set M := r4auto u X with hM
  obtain ⟨hst, hen, _, hstat⟩ := TokensProtocolTraceSound.compute_fields c0 a r rep
  have hwf := sus4w_compute_waitFor c0 a r rep
  have hvD : v.degree ≤ w.D := w.G.degree_le _
  have hvdeg : v.degree = w.G.degree (c0.agents.pos a) := rfl
  have hcar : u.carried = c0.resources.carry a := rfl
  have hue : u.entry = (c0.agents.entry a).map Fin.val := rfl
  have hXs : X.stk = m0.stk := arrive_stk u m0
  have hMg : Good M.stk := good_r4auto u X (by rw [hXs]; exact hgood)
  have hES : ExecStops w.n (delta w) u 256 M := stops_of_good w.n (delta w) u m0 hgood
  have hMp : M.pending = none := by
    rw [(TokensProtocolTraceSound.r4auto_tp u X).2]
    exact TokensProtocolTraceSound.arrive_pending u m0
  have hMt : M.trace = X.trace := (TokensProtocolTraceSound.r4auto_tp u X).1
  have hMX : ∀ (_ : ∀ wk, M.stk ≠ [.r4go wk, .r4fin]), M = X := by
    intro hne
    rcases sus4w_r4auto_cases u X with h | h
    · exact h
    · exact absurd h (hne _)
  -- the trace back to H is empty at the start of the step for the `sus4` sources
  have hZ : sus4w_Z m0.stk → X.trace = [] := by
    intro hz
    rcases hz with h | h | h | ⟨x, h⟩
    · obtain ⟨⟨p, e, ht, hp⟩, hne⟩ := H2 h
      obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hne
      exact sus4w_arrive_back u m0 p e e'.val hp (by rw [hue, he']; rfl) ht
    · exact absurd h H4.1
    · obtain ⟨ht, hp⟩ := H5 h
      rw [hX, sus4w_arrive_none u m0 hp]; exact ht
    · exact absurd h (H4.2 x)
  have hZ0 : m0.stk = [.sus0, .mainLoop] → X.trace = [] := by
    intro h
    obtain ⟨ht, hp⟩ := H0 h
    rw [hX, sus4w_arrive_none u m0 hp]; exact ht
  -- the agent's status, entry, carry and waiting set after the step
  have hstat' : (compute c0 a r rep).agents.status a =
      afterAct (net w.G) (c0.agents.pos a) rep.action := by rw [hstat, Function.update_self]
  have hen' : (compute c0 a r rep).agents.entry a = c0.agents.entry a := by rw [hen]
  have hcar' : (compute c0 a r rep).resources.carry a = r.carry a := by rw [compute_resources]
  have hwf' : (compute c0 a r rep).waitFor a = rep.waitFor := by rw [hwf, Function.update_self]
  intro m hm
  rw [hst, Function.update_self] at hm
  rw [hstat', hen', hcar', hwf']
  rcases hR : exec w.n (delta w) u 256 M with ⟨o, act, wf, m'⟩ | m2 | ⟨g, m'⟩
  · obtain ⟨m1, f, hg1, hst1, -, ht1, hp1, hreg, hz, hz0, hs1⟩ :=
      sus4w_exec w.n (delta w) u 256 M hMg hES _ hR
    have key := sus4w_step w.n (delta w) u m1 f hg1
    rw [hst1] at key
    simp only [sus4w_SR] at key
    obtain ⟨K4, KR, K1, K2, K0, K3a, K3b⟩ := key
    have tp := TokensProtocolTraceSound.step1_tp w.n (delta w) u m1 f
    rw [hst1] at tp
    simp only [TokensProtocolTraceSound.SR] at tp
    obtain ⟨Hfire, Hpass⟩ := sus4w_rule_act w (c0.agents.state a) v hvD m0 hd hR
    by_cases hok : opOK v (convOp w.D o) = true
    · obtain ⟨hop, hwfe, m'', hst'', hs'', ht'', hd'', hsr'', hwait, hgo⟩ := Hpass hok
      rw [hst'', Encodable.encodek] at hm
      cases hm
      -- the sus0 chain: the trace is empty at the start
      have hT0 : f :: m1.stk = [.sus0, .mainLoop] → M.trace = [] := by
        intro h
        rcases hz0 h with h2 | h2
        · exact h2
        · have hMX' := hMX (by intro wk; rw [h2]; simp)
          rw [hMt]
          apply hZ0
          rw [← hXs, ← hMX']; exact h2
      refine ⟨?_, ?_, ?_, ?_, by rw [hs'']; exact K3a, fun x => by rw [hs'']; exact K3b x, ?_⟩
      · -- sus0
        intro h
        obtain ⟨hf0, hw0⟩ := K0 (by rw [← hs'']; exact h)
        obtain ⟨rfl, _⟩ := hwait hw0
        exact ⟨by rw [tp.1, ht1]; exact hT0 hf0, by rw [tp.2, hp1, hMp]⟩
      · -- sus1
        intro h
        obtain ⟨hf0, ho, ha⟩ := K1 (by rw [← hs'']; exact h)
        have hpl : primP m' < v.degree := by
          have : primP m' ≤ 1 := by unfold primP; split <;> omega
          omega
        obtain ⟨hpend, hp, hact⟩ := hgo _ ha hpl
        refine ⟨by rw [ht'', tp.1, ht1]; exact hT0 hf0, ⟨_, hpend⟩, ?_⟩
        rw [hact, sus4w_afterAct_go _ _ (by rw [← hvdeg]; exact hpl)]
        simp
      · -- sus2
        intro h
        have hf1 := K2 (by rw [← hs'']; exact h)
        have hM1 := hs1 hf1
        have hMX' := hMX (by intro wk; rw [hM1]; simp)
        have h0 : m0.stk = [.sus1, .mainLoop] := by rw [← hXs, ← hMX']; exact hM1
        obtain ⟨ht0, ⟨p, hp0⟩, hne⟩ := H1 h0
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
        have hXt : X.trace = [(p, e.val)] :=
          sus4w_arrive_nil u m0 p e.val hp0 (by rw [hue, he]; rfl) ht0
        have hm1t : m1.trace = [(p, e.val)] := by rw [ht1, hMt, hXt]
        obtain ⟨hff, hm1s⟩ := List.cons.inj hf1
        subst hff
        simp only [step1] at hst1
        cases hst1
        have hb : backP m1 = e.val := by simp [backP, hm1t]
        rw [hb] at hgo
        obtain ⟨hpend, _⟩ := hgo e.val rfl (by rw [hvdeg]; exact hent e he)
        refine ⟨⟨p, e.val, ?_, hpend⟩, fun _ => by rw [he]; simp⟩
        rw [ht'']
        exact hm1t
      · -- empty hand
        intro h
        by_cases h1 : m'.stk = [.sus1, .mainLoop]
        · obtain ⟨_, ho, _⟩ := K1 h1
          rw [hop, ho] at hch
          exact sus4w_chosen_put hch
        · obtain ⟨ho, hr⟩ := KR (by rw [← hs'']; exact h) h1
          obtain ⟨hrM, _, _⟩ := hreg hr
          have hMX' := hMX (sus4w_reg_inhibit M.stk hMg hrM).2
          have h0 : sus4w_Reg m0.stk := by rw [← hXs, ← hMX']; exact hrM
          rw [hop, ho] at hch
          rw [sus4w_chosen_none hch]
          exact H3 h0
      · -- sus4
        intro h
        obtain ⟨hf4, ho, ha, hwfv, hd1, hs1'⟩ := K4 (by rw [← hs'']; exact h)
        obtain ⟨rfl, hact⟩ := hwait ha
        have hr4 : sus4w_Reg (f :: m1.stk) := by rw [hf4]; simp [sus4w_Reg]
        obtain ⟨hrM, hdM, hsM⟩ := hreg hr4
        have hinh := sus4w_reg_inhibit M.stk hMg hrM
        have hMX' := hMX hinh.2
        have hMtr : M.trace = [] := by
          rcases hz (by rw [hf4]; simp [sus4w_Z]) with h2 | h2
          · exact h2
          · rw [hMt]; apply hZ; rw [← hXs, ← hMX']; exact h2
        refine ⟨by rw [tp.1, ht1]; exact hMtr, by rw [tp.2, hp1, hMp], by
          rw [hact]; rfl, fun hdang hsr => ?_⟩
        have hMd : M.dang1 = true := by rw [← hdM, ← hd1]; exact hdang
        have hMs : M.sr1 = false := by rw [← hsM, ← hs1']; exact hsr
        have htok : 0 < tok u (some 0) := by
          have hXX : r4auto u X = X := hM.symm.trans hMX'
          exact sus4w_r4auto_tok u X (hMX' ▸ hMtr) (hMX' ▸ hMd) (hMX' ▸ hMs) (hMX' ▸ hinh.1) hXX
        have hD : 0 < w.D := by
          by_contra hD
          simp [hu, forget, tok, tokL, hD] at htok
        refine ⟨⟨0, hD⟩, rfl, ?_⟩
        rw [hwfe, hwfv]
        simp [hdang, hsr, htok, convPlace, hD]
    · -- the guard fires: the old memory is kept
      have hok' : opOK v (convOp w.D o) = false := by simpa using hok
      obtain ⟨hst0, hop0, hact0⟩ := Hfire hok'
      rw [hst0, hd] at hm
      cases hm
      have hono : o ≠ none := by
        rintro rfl
        exact hok rfl
      rw [hop0] at hch
      have hr0 := sus4w_chosen_none hch
      refine ⟨H0, fun h => ?_, fun h => ⟨(H2 h).1, fun _ => (H2 h).2⟩, fun h => by rw [hr0]; exact H3 h,
        H4.1, H4.2, fun h => ?_⟩
      · exfalso
        obtain ⟨ht0, ⟨p, hp0⟩, hne⟩ := H1 h
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
        have hXt : X.trace = [(p, e.val)] :=
          sus4w_arrive_nil u m0 p e.val hp0 (by rw [hue, he]; rfl) ht0
        have hMX' : M = X := sus4w_r4auto_trace u X (by rw [hXt]; simp)
        have hMs : M.stk = [.sus1, .mainLoop] := by rw [hMX', hXs]; exact h
        exact hono (sus4w_exec_sus1 w.n (delta w) u M hMs hR).1
      · exfalso
        obtain ⟨ht0, hp0⟩ := H5 h
        have hc0 : u.carried = 0 := by rw [hcar]; exact H3 (by rw [h]; simp [sus4w_Reg])
        exact hono (sus4w_exec_sus4 w.n (delta w) u m0 h ht0 hp0 hc0 hR)
  · obtain ⟨_, _, _, _, hnc, _⟩ := sus4w_exec w.n (delta w) u 256 M hMg hES _ hR
    exact absurd rfl (hnc m2)
  · obtain ⟨m1, f, hg1, hst1, -, -⟩ := sus4w_exec w.n (delta w) u 256 M hMg hES _ hR
    have key := sus4w_step w.n (delta w) u m1 f hg1
    rw [hst1] at key
    simp only [sus4w_SR] at key
    rw [sus4w_rule_fin w (c0.agents.state a) v m0 hd hR, Encodable.encodek] at hm
    cases hm
    rw [key]
    simp [sus4w_Reg]

/-- A coded state is the encoding of some memory, so it decodes. -/
theorem sus4w_decode {s : ℕ} (hs : Coded s) : ∃ m0 : Mem, Encodable.decode (α := Mem) s = some m0 := by
  obtain ⟨m, rfl⟩ := hs
  exact ⟨m, Encodable.encodek m⟩

/-- **The invariant holds on every reachable configuration.** -/
theorem sus4w_inv (w : GraphInst) (b : Fin w.n) {c : Configuration w (delta w + 1)}
    (h : Reachable b (dobrevProtocol w) c) : ∀ a, sus4w_Inv w c a := by
  induction h with
  | initial =>
    intro a m hm
    have h0 : (initial w (delta w + 1) (dobrevProtocol w)).agents.state a = Encodable.encode mem0 := rfl
    rw [h0, Encodable.encodek] at hm
    cases hm
    simp [mem0, sus4w_Reg]
  | @next c d i death hc hs ih =>
    have hcoded := dobrev_states_coded w b hc
    have hgood := TokensInterpreterHalts.dobrev_states_good w b hc
    have hval := sus4w_valid w hc
    cases hs with
    | delay => exact ih
    | node _ r en hch hchg =>
      intro a
      obtain ⟨hst, hen, _, hstat⟩ := TokensProtocolTraceSound.compute_fields c i r
        ((dobrevProtocol w).rule (c.agents.state i) (localView c i))
      by_cases hai : a = i
      · subst hai
        obtain ⟨m0, hm0⟩ := sus4w_decode (hcoded a)
        obtain ⟨I0, I1, I2, I3, I4a, I4b, I5⟩ := ih a m0 hm0
        have hhere : c.agents.status a = .here := en.1
        exact sus4w_own w c a r hch (sus4w_two_le_degree w _) (hval a).2 m0 hm0
          (hgood a m0 hm0) I0 (fun h => absurd hhere (I1 h).2.2)
          (fun h => ⟨(I2 h).1, (I2 h).2 hhere⟩) I3 ⟨I4a, I4b⟩
          (fun h => ⟨(I5 h).1, (I5 h).2.1⟩)
      · refine sus4w_transfer w a ?_ ?_ ?_ ?_ ?_ (ih a)
        · rw [hst, Function.update_of_ne hai]
        · rw [hstat, Function.update_of_ne hai]
        · rw [hen]
        · rw [compute_resources]
          exact (tokenChange_projects hchg).2.2 a hai
        · rw [sus4w_compute_waitFor, Function.update_of_ne hai]
    | arrival _ p tail transit fifo safe r hch hchg =>
      intro a
      obtain ⟨hst, hen, _, hstat⟩ := TokensProtocolTraceSound.compute_fields
        (delivered c b i p) i r
        ((dobrevProtocol w).rule ((delivered c b i p).agents.state i)
          (localView (delivered c b i p) i))
      by_cases hai : a = i
      · subst hai
        have hpos := delivered_pos c b a p safe
        have hdst : (delivered c b a p).agents.state a = c.agents.state a := by
          rw [delivered_state]
        have hden : (delivered c b a p).agents.entry a = some (w.G.rev (c.agents.pos a) p) := by
          simp [delivered, arriveStep, net, safe]
        obtain ⟨m0, hm0⟩ := sus4w_decode (hcoded a)
        obtain ⟨I0, I1, I2, I3, I4a, I4b, I5⟩ := ih a m0 hm0
        have hp := (hval a).1 p transit
        rw [← hpos] at hch
        refine sus4w_own w (delivered c b a p) a r hch (sus4w_two_le_degree w _) ?_ m0
          (by rw [hdst]; exact hm0) (hgood a m0 hm0) I0
          (fun h => ⟨(I1 h).1, (I1 h).2.1, by rw [hden]; simp⟩)
          (fun h => ⟨(I2 h).1, by rw [hden]; simp⟩) I3 ⟨I4a, I4b⟩ ?_
        · intro e he
          rw [hden] at he
          cases he
          rw [hpos]
          exact w.G.rev_valid _ _ hp
        · intro h
          have := (I5 h).2.2.1
          rw [transit] at this
          exact absurd this (by simp)
      · have hds : (delivered c b i p).agents.status a = c.agents.status a := by
          simp [delivered, arriveStep, net, safe, Function.update_of_ne hai]
        have hde : (delivered c b i p).agents.entry a = c.agents.entry a := by
          simp [delivered, arriveStep, net, safe, Function.update_of_ne hai]
        refine sus4w_transfer w a ?_ ?_ ?_ ?_ ?_ (ih a)
        · rw [hst, Function.update_of_ne hai, delivered_state]
        · rw [hstat, Function.update_of_ne hai, hds]
        · rw [hen, hde]
        · rw [compute_resources]
          exact (tokenChange_projects hchg).2.2 a hai
        · rw [sus4w_compute_waitFor, Function.update_of_ne hai]
          rfl
    | death _ p tail transit fifo black =>
      intro a
      by_cases haj : a = i
      · subst haj
        intro m hm
        have hm' : Encodable.decode (α := Mem) (c.agents.state a) = some m := by
          rw [← hm]
          show _ = Encodable.decode ((delivered c b a p).agents.state a)
          rw [delivered_state]
        obtain ⟨I0, I1, I2, I3, I4a, I4b, I5⟩ := ih a m hm'
        have hdead : (destroy c b a p).agents.status a = .dead := by
          simp [destroy, delivered, arriveStep, net, black]
        have hcar : (destroy c b a p).resources.carry a = 0 := by
          simp [destroy]
        refine ⟨I0, fun h => ⟨(I1 h).1, (I1 h).2.1, by rw [hdead]; simp⟩,
          fun h => ⟨(I2 h).1, fun hh => by rw [hdead] at hh; exact absurd hh (by simp)⟩,
          fun _ => hcar, I4a, I4b, fun h => ?_⟩
        have := (I5 h).2.2.1
        rw [transit] at this
        exact absurd this (by simp)
      · refine sus4w_transfer w a ?_ ?_ ?_ ?_ ?_ (ih a)
        · show (delivered c b i p).agents.state a = _
          rw [delivered_state]
        · simp [destroy, delivered, arriveStep, net, black, Function.update_of_ne haj]
        · simp [destroy, delivered, arriveStep, net, black]
        · simp [destroy, Function.update_of_ne haj]
        · rfl

/-- (R4 p. 35, Alg. 6 p. 37; Lemma 16 proof p. 43, par. 3.) In every reachable configuration, an agent
whose decoded memory has top frame `sus4`, remembers `Sr1` as dangerous (`dang1`) and does not know it
is safe (`sr1 = false`) is awake or waits on port `#1` (port `0`) of its node. -/
theorem dobrev_sus4_waits_port0 (w : GraphInst) (b : Fin w.n)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c)
    {a : Fin (delta w + 1)} {m : Mem}
    (hdec : Encodable.decode (α := Mem) (c.agents.state a) = some m)
    (hhead : m.stk.head? = some Fr.sus4) (hd : m.dang1 = true) (hs : m.sr1 = false) :
    c.awake a ∨ ∃ q : Fin w.D, q.val = 0 ∧ some q ∈ c.waitFor a := by
  have I := sus4w_inv w b h a m hdec
  have hg := TokensInterpreterHalts.dobrev_states_good w b h a m hdec
  have hstk : m.stk = [.sus4, .mainLoop] := by
    rcases hm : m.stk with _ | ⟨f, r⟩
    · simp [hm] at hhead
    · simp only [hm, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [hm] at hg
      simp only [TokensInterpreterHalts.Good, TokensInterpreterHalts.Ctx] at hg
      rw [hg]
  exact Or.inr ((I.2.2.2.2.2.2 hstk).2.2.2 hd hs)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
