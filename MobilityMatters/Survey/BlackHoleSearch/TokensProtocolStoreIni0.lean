module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome

@[expose] public section

/-!
# Dobrev token protocol: Initialize runs at the homebase (hub #3341 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013): Alg. 2 Initialize (p. 33): the agent starts at H and checks links #1, #2 of H; in the
implementation `ini0` is pushed only initially, by its own wait, and by `ini1` after an aborted
cautious step at H.
`RunsInReply` (TokensProtocolWaitsHome): in a node or arrival reply of agent `i` on a reachable
configuration, the frame interpreter runs frame `fr` on memory `m1`.

| source | Lean name | status |
|---|---|---|
| p. 33: `ini0` runs only at H | `dobrev_ini0_at_home` | PROVED |
| (helper) Initialize stack shape: `ini0`/`ini1` only at the bottom, `cs0` only right above `ini1`, the other frames of the block between | `iniF`, `isIni0`, `isIni1`, `isCs0`, `midF`, `ph1`, `ph`, `tTop`, `aTop` | DEFINED |
| (helper) invariant: `ini0` or `cs0` on top, or `abort` set, during Initialize ⇒ trace empty | `JI`, `FreeI`, `SRI`, `resMI` (DEFINED); `JI_of_free`, `ph1_ph`, `free_of_ph1`, `SRI_of_any`, `step1_free`, `step1_ph`, `step1_JI`, `JI_rest`, `exec_JI`, `runs_ini0_trace` | PROVED |
| (helper) the invariant on every reachable configuration and in every reply context | `AJ`, `InvI` (DEFINED); `arrive_JI`, `r4auto_JI`, `free_pending`, `rule_JI`, `inv_computeI`, `inv_deliveredI`, `inv_stepI`, `inv_reachableI`, `ctx_invI` | PROVED |

Proof: `ini0` and `ini1` are pushed only by `ini0` and `ini1`, so during Initialize the stack is
`[ini0]`, `[cs0 x b, ini1 y]` or `f₁ :: … :: fₖ :: [ini1 y]` with the `fᵢ` among `cs1 cs2 cs3 home
route wk0 wk1 grab0–grab3` (`ph`). With `ini0` or `cs0` on top, or with `abort` set (then the stack
is `[ini1 y]`), the trace is empty: `ini0` and `cs0` re-push themselves only on a wait, `ini0`
pushes `cs0` on an empty trace, `cs0` sets `abort` only with the trace empty, and `ini1` pushes
`ini0` only when `abort` is set. A move leaves none of these exposed (`FreeI`), so `arrive` keeps
the invariant. When `Runs` reaches `ini0` the trace is therefore empty, and an empty trace read back
from the agent's node gives H (`TokensProtocolTraceSound`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreIni0
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation TokensProtocolWaitsHome

/-- The Initialize frames `ini0`, `ini1`. -/
def iniF : Fr → Bool
  | .ini0 => true
  | .ini1 _ => true
  | _ => false

/-- The frame `ini0` (Alg. 2, the check of links #1, #2 of H). -/
def isIni0 : Fr → Bool
  | .ini0 => true
  | _ => false

/-- A frame `ini1 x` (the continuation of Initialize after the cautious step on link `x`). -/
def isIni1 : Fr → Bool
  | .ini1 _ => true
  | _ => false

/-- A frame `cs0 l ini` (the start of a cautious step on port `l`). -/
def isCs0 : Fr → Bool
  | .cs0 _ _ => true
  | _ => false

/-- Frames allowed strictly above `ini1` in a `ph1` stack: the later parts of the cautious step
(`cs1`, `cs2`, `cs3`), the return frames `home`, `route`, Wake-Up (`wk0`, `wk1`) and Grab-Token
(`grab0`–`grab3`). `cs0` is not among them: by `ph` it sits only directly on `ini1`. -/
def midF : Fr → Bool
  | .cs1 _ _ => true
  | .cs2 _ _ => true
  | .cs3 _ => true
  | .home => true
  | .route _ => true
  | .wk0 => true
  | .wk1 => true
  | .grab0 => true
  | .grab1 => true
  | .grab2 => true
  | .grab3 => true
  | _ => false

/-- Frames among `midF` ending in a single `ini1` at the bottom. -/
def ph1 : List Fr → Bool
  | [] => false
  | f :: s => if isIni1 f then s.isEmpty else midF f && ph1 s

/-- `[ini0]`, `[cs0 x b, ini1 y]`, or a `ph1` stack. -/
def ph : List Fr → Bool
  | [] => false
  | f :: s => if isIni0 f then s.isEmpty else if isCs0 f then
      (match s with | [g] => isIni1 g | _ => false) else ph1 (f :: s)

/-- The top frame is `ini0` or `cs0`: the frames that need an empty trace in `JI`.
`false` on the empty stack. -/
def tTop : List Fr → Bool
  | [] => false
  | f :: _ => isIni0 f || isCs0 f

/-- The top frame is `ini1` (the only top allowed in `JI` while `abort` is set).
`false` on the empty stack. -/
def aTop : List Fr → Bool
  | [] => false
  | f :: _ => isIni1 f

/-- The invariant: outside Initialize nothing; during Initialize the shape `ph`, and with `ini0`
or `cs0` on top, or with `abort` set (then `ini1` on top), the trace is empty. -/
def JI (m : Mem) : Prop :=
  m.stk.any iniF = false ∨
    (ph m.stk = true ∧ (tTop m.stk = true → m.trace = []) ∧
      (m.abort = true → aTop m.stk = true ∧ m.trace = []))

/-- Nothing of the invariant depends on the trace. -/
def FreeI (m : Mem) : Prop :=
  m.stk.any iniF = false ∨ (ph m.stk = true ∧ tTop m.stk = false ∧ m.abort = false)

/-- A memory free of trace conditions (`FreeI`) satisfies the invariant `JI`. -/
theorem JI_of_free {m : Mem} (h : FreeI m) : JI m := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, ⟨(fun h => by rw [h2] at h; cases h), (fun h => by rw [h3] at h; cases h)⟩⟩

/-- A `ph1` stack is a `ph` stack with neither `ini0` nor `cs0` on top. -/
theorem ph1_ph (s : List Fr) (h : ph1 s = true) : ph s = true ∧ tTop s = false := by
  cases s with
  | nil => simp [ph1] at h
  | cons f s =>
    cases f <;> simp_all [ph1, ph, tTop, isIni0, isIni1, isCs0, midF]

/-- A memory whose stack is a `ph1` stack and with `abort` clear satisfies `JI` and `FreeI`. -/
theorem free_of_ph1 (m : Mem) (h : ph1 m.stk = true) (ha : m.abort = false) :
    JI m ∧ FreeI m := by
  have := ph1_ph _ h
  have hf : FreeI m := Or.inr ⟨this.1, this.2, ha⟩
  exact ⟨JI_of_free hf, hf⟩

/-- What one frame (or `exec`) guarantees. -/
def SRI : Res → Prop
  | .act _ a _ m' => JI m' ∧ (∀ p, a = .go p → FreeI m')
  | .ctl m' => JI m'
  | .fin _ _ => True

/-- The memory carried by a result (`act`, `ctl` or `fin`). -/
def resMI : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- If the memory of a result holds no `ini0`/`ini1` frame (outside Initialize), `SRI` holds. -/
theorem SRI_of_any (r : Res) (h : (resMI r).stk.any iniF = false) : SRI r := by
  cases r <;> simp only [resMI] at h <;> simp only [SRI]
  · exact ⟨Or.inl h, fun _ _ => Or.inl h⟩
  · exact Or.inl h

set_option maxHeartbeats 1000000 in
/-- Outside Initialize: a frame other than `ini0`/`ini1`, run on a stack with no `ini0`/`ini1`,
returns a memory with no `ini0`/`ini1`, hence satisfies `SRI`. -/
theorem step1_free (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : iniF fr = false)
    (hm : m.stk.any iniF = false) : SRI (step1 N Δ v m fr) := by
  apply SRI_of_any
  cases fr <;> simp only [iniF] at hfr <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [resMI, push, iniF, addNode, addQuasi]

set_option maxHeartbeats 1000000 in
/-- During Initialize: if `fr :: m.stk` has the shape `ph`, its trace is empty when `ini0` or `cs0`
is on top, and `abort` set forces `ini1` on top with the trace empty, then `step1 … m fr` satisfies
`SRI`. Cases `ini0` (wait, or push `cs0 x true, ini1 x` with the trace empty), `ini1 y` (on
`abort` push `ini0`, else move with `mainLoop`), `cs0` (wait, set `abort` with the trace empty, or
move into `cs1`), and the `midF` frames (via `free_of_ph1`). -/
theorem step1_ph (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hph : ph (fr :: m.stk) = true)
    (ht : tTop (fr :: m.stk) = true → m.trace = [])
    (ha : m.abort = true → aTop (fr :: m.stk) = true ∧ m.trace = []) :
    SRI (step1 N Δ v m fr) := by
  cases fr
  case ini0 =>
    simp only [ph, isIni0, ite_true, List.isEmpty_iff] at hph
    simp only [tTop, isIni0, Bool.true_or, forall_const] at ht
    have ha' : m.abort = false := by
      cases h : m.abort
      · rfl
      · have := (ha h).1; simp [aTop, isIni1] at this
    simp only [step1]
    (repeat' split) <;> simp_all [SRI, JI, push, ph, tTop, aTop, isIni0, isIni1, isCs0, iniF]
  case ini1 y =>
    simp only [ph, isIni0, isCs0, ph1, isIni1, ite_true, ite_false, List.isEmpty_iff,
      Bool.false_eq_true] at hph
    simp only [step1]
    split
    · next hab =>
      have := (ha hab).2
      simp_all [SRI, JI, push, ph, tTop, aTop, isIni0, isIni1, isCs0, iniF]
    · simp_all [SRI, JI, FreeI, push, iniF]
  case cs0 l ini =>
    simp only [ph, isIni0, isCs0, ite_true, ite_false, Bool.false_eq_true] at hph
    simp only [tTop, isIni0, isCs0, Bool.or_true, forall_const] at ht
    have ha' : m.abort = false := by
      cases h : m.abort
      · rfl
      · have := (ha h).1; simp [aTop, isIni1] at this
    obtain ⟨y, hy⟩ : ∃ y, m.stk = [.ini1 y] := by
      rcases hs : m.stk with _ | ⟨g, _ | ⟨g', s⟩⟩ <;> rw [hs] at hph <;> simp at hph
      cases g <;> simp [isIni1] at hph
      exact ⟨_, rfl⟩
    simp only [step1]
    (repeat' split) <;>
      simp_all [SRI, JI, FreeI, push, ph, ph1, tTop, aTop, isIni0, isIni1, isCs0, iniF, midF]
  all_goals simp [ph, isIni0, isCs0, ph1, isIni1, midF] at hph
  all_goals (
    have ha' : m.abort = false := by
      cases h : m.abort
      · rfl
      · have := (ha h).1; simp [aTop, isIni1] at this
    have hr := free_of_ph1 m hph ha'
    simp only [step1]; (repeat' split) <;>
      simp_all [SRI, JI, FreeI, push, ph, ph1, tTop, aTop, isIni0, isIni1, isCs0, iniF, midF])

/-- One frame keeps the invariant: if the memory with `fr` pushed back satisfies `JI`, then
`step1 N Δ v m fr` satisfies `SRI` (combines `step1_free` and `step1_ph`). -/
theorem step1_JI (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : JI { m with stk := fr :: m.stk }) :
    SRI (step1 N Δ v m fr) := by
  rcases h with h | ⟨h1, h2, h3⟩
  · simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact step1_free N Δ v m fr h.1 h.2
  · exact step1_ph N Δ v m fr h1 h2 h3

/-- Popping the top frame `fr` and pushing it back returns `m`, so `JI m` gives the hypothesis
of `step1_JI` for the popped memory. -/
theorem JI_rest {m : Mem} {fr : Fr} {rest : List Fr} (h : JI m) (hs : m.stk = fr :: rest) :
    JI { ({ m with stk := rest } : Mem) with stk := fr :: ({ m with stk := rest } : Mem).stk } := by
  have : ({ ({ m with stk := rest } : Mem) with stk := fr :: rest } : Mem) = m := by
    cases m; simp_all
  simpa only [this] using h

/-- The interpreter keeps the invariant: from a memory with `JI`, `exec` with any fuel returns a
result satisfying `SRI` (induction on the fuel, through `step1_JI` on control frames). -/
theorem exec_JI (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), JI m → SRI (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec, SRI]
    exact ⟨h, fun p hp => by cases hp⟩
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨h, fun p hp => by cases hp⟩
    · have key := step1_JI N Δ v { m with stk := rest } fr (JI_rest h hs)
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at key; exact key
      · rw [h1] at key; exact exec_JI N Δ v f m' key
      · trivial

/-- When `Runs` reaches `ini0` from a memory with the invariant, its trace is empty. -/
theorem runs_ini0_trace {N Δ : ℕ} {v : NView} {f : ℕ} {m m1 : Mem} {fr : Fr}
    (h : Runs N Δ v f m m1 fr) : JI m → fr = .ini0 → m.trace = [] := by
  induction h with
  | top hs =>
    intro hj hf
    subst hf
    rcases hj with hj | ⟨_, ht, _⟩
    · rw [hs] at hj; simp [iniF] at hj
    · rw [hs] at ht; exact ht (by simp [tTop, isIni0])
  | @ctl f m m' m1 fr fr1 rest hs hc hr ih =>
    intro hj hf
    have key := step1_JI N Δ v { m with stk := rest } fr (JI_rest hj hs)
    rw [hc] at key
    have htp := TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
    rw [hc] at htp
    exact htp.1.symm.trans (ih key hf)

/-! ## The invariant on reachable configurations -/

/-- Arrival bookkeeping keeps `JI`: without a pending move `arrive` does nothing; with one, the
memory is `FreeI` by hypothesis and `arrive` changes neither the stack nor `abort`. -/
theorem arrive_JI (u : NView) (m : Mem) (h : JI m) (hp : m.pending ≠ none → FreeI m) :
    JI (arrive u m) := by
  cases hpm : m.pending with
  | none => simp only [arrive, hpm]; exact h
  | some p =>
    have hf := hp (by simp [hpm])
    have hs : (arrive u m).stk = m.stk ∧ (arrive u m).abort = m.abort := by
      simp only [arrive, hpm]; split <;> simp
    apply JI_of_free
    unfold FreeI at hf ⊢
    rw [hs.1, hs.2]
    exact hf

/-- The R4 trigger keeps `JI`: it either leaves the memory unchanged or replaces the stack by
`[r4go _, r4fin]`, which holds no `ini0`/`ini1`. -/
theorem r4auto_JI (u : NView) (m : Mem) (h : JI m) : JI (r4auto u m) := by
  unfold r4auto
  split
  · exact Or.inl (by simp [iniF])
  · exact h

/-- `FreeI` does not depend on `pending`: recording a move keeps it. -/
theorem free_pending (m : Mem) (p : ℕ) (h : FreeI m) : FreeI { m with pending := some p } := h

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- Per-agent invariant, by status: at a node (`here`) the stored state decodes to a memory with
`JI`, and `FreeI` when a move is pending; in transit the stored memory is `FreeI`; nothing is
required of `done` or `dead` agents. -/
def AJ {D : ℕ} (st : Status D) (s : ℕ) : Prop :=
  match st with
  | .here => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ JI m ∧
      (m.pending ≠ none → FreeI m)
  | .transit _ => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ FreeI m
  | .done _ => True
  | .dead => True

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- One reply of `dobrevProtocol w` keeps the per-agent invariant: from a `here` state with `AJ`
at node `x` (view degree = degree of `x`), the new state satisfies `AJ` for the status after the
reply's action. The guard either passes the core reply (`arrive_JI`, `r4auto_JI`, `exec_JI`; a
move through a valid port stores a `FreeI` memory with `pending` set) or fires and keeps the
state (`guard_fires_keeps_state`). -/
theorem rule_JI (w : GraphInst) (s : ℕ) (x : Fin w.n) (v : LocalView w.D)
    (hdeg : v.degree = w.G.degree x) (h : AJ (D := w.D) .here s) :
    AJ (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state := by
  obtain ⟨m0, hdec, hsok, hpend⟩ := h
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have ha3 := arrive_JI (forget v) m0 hsok hpend
    have ha1 := TokensProtocolTraceSound.arrive_pending (forget v) m0
    have hb3 := r4auto_JI (forget v) _ ha3
    have hb2 := (TokensProtocolTraceSound.r4auto_tp (forget v) (arrive (forget v) m0)).2
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at hb2 hb3
    have hpd1 : m1.pending = none := hb2.trans ha1
    have hE := exec_JI w.n (delta w) (forget v) 256 m1 hb3
    have hpE := TokensProtocolTraceSound.exec_tp w.n (delta w) (forget v) 256 m1
    rcases hx : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE hpE
      obtain ⟨hsok', hgo⟩ := hE
      obtain ⟨_, hpp⟩ := hpE
      have hpd' : m'.pending = none := hpp.trans hpd1
      cases a with
      | wait =>
        simp only [decorate, afterAct, AJ]
        exact ⟨m', Encodable.encodek m', hsok', fun h => absurd hpd' h⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hpD : p < w.D := lt_of_lt_of_le (hfd ▸ hp) (w.G.degree_le x)
          have hpx : p < w.G.degree x := hfd ▸ hp
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, AJ]
          exact ⟨_, Encodable.encodek _, free_pending m' p (hgo p rfl)⟩
        · simp only [hp, ite_false, decorate, afterAct, AJ]
          exact ⟨m', Encodable.encodek m', hsok', fun h => absurd hpd' h⟩
    · rw [hx] at hE hpE
      obtain ⟨_, hpp⟩ := hpE
      have hpd' : m'.pending = none := hpp.trans hpd1
      simp only [decorate, afterAct, AJ]
      exact ⟨m', Encodable.encodek m', hE, fun h => absurd hpd' h⟩
    · simp only [decorate, afterAct, AJ]
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AJ]
    exact ⟨m0, hdec, hsok, hpend⟩

/-- The invariant: every agent satisfies `AJ`. -/
def InvI {w : GraphInst} {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, AJ (c.agents.status j) (c.agents.state j)

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- A computational step keeps `InvI` when the acting agent's new status and state satisfy `AJ`;
the other agents are unchanged. -/
theorem inv_computeI {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : InvI c)
    (hi : AJ (afterAct (net w.G) (c.agents.pos i) a.action) a.state) :
    InvI (compute c i r a) := by
  obtain ⟨h1, h4⟩ := compute_fields c i r a
  intro j
  rw [h1, h4]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

/-- Delivering agent `i`, in transit on port `p`, at the head of a safe link keeps `InvI`: its
`FreeI` memory becomes a `here` memory with `JI` (`JI_of_free`). -/
theorem inv_deliveredI {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b)
    (transit : c.agents.status i = .transit p) (hc : InvI c) : InvI (delivered c b i p) := by
  obtain ⟨-, -, hst, hsta⟩ := delivered_fields c b i p safe
  intro j
  rw [hst, hsta]
  by_cases hj : j = i
  · subst hj
    have hi := hc j
    rw [transit] at hi
    obtain ⟨m, hdec, hf⟩ := hi
    simp only [Function.update_self, AJ]
    exact ⟨m, hdec, JI_of_free hf, fun _ => hf⟩
  · simp only [Function.update_of_ne hj]
    exact hc j

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- Every step of `dobrevProtocol w` (delay, node step, arrival on a safe link, death in the black
hole `b`) keeps `InvI`. -/
theorem inv_stepI (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocol w) c d i death) (hc : InvI c) : InvI d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_computeI c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact rule_JI w _ _ (localView c i) rfl hi
  | arrival _ p tail transit _ safe r _ _ =>
    have hd := inv_deliveredI c b i p safe transit hc
    obtain ⟨-, -, hst, -⟩ := delivered_fields c b i p safe
    apply inv_computeI _ i r _ hd
    have hi := hd i
    rw [hst, Function.update_self] at hi
    exact rule_JI w _ _ (localView (delivered c b i p) i) rfl hi
  | death _ p tail transit _ black =>
    intro j
    by_cases hj : j = i
    · subst hj
      have : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [this]
      simp only [AJ]
    · have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [e1]
      simp only [Function.update_of_ne hj]
      exact hc j

/-- **`InvI` on every reachable configuration.** Initially each agent holds `mem0` (stack `[ini0]`,
empty trace, `abort` clear, nothing pending); `inv_stepI` gives the steps. -/
theorem inv_reachableI (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : InvI c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AJ, dobrevProtocol, ofGeneric]
    refine ⟨mem0, Encodable.encodek mem0, Or.inr ⟨by decide, fun _ => rfl, fun h => ?_⟩,
      fun h => absurd rfl h⟩
    exact absurd h (by decide)
  | next _ hs ih => exact inv_stepI w b hs ih

/-- In every reply context (`ReplyCtx`: an enabled agent of a reachable configuration, or one
delivered over a safe link) the configuration satisfies `InvI`. -/
theorem ctx_invI (w : GraphInst) (b : Fin w.n) {c' : Configuration w (delta w + 1)}
    {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) : InvI c' := by
  obtain ⟨c, hc, ⟨rfl, _⟩ | ⟨q, tail, htr, _, hsafe, rfl⟩⟩ := h
  · exact inv_reachableI w b hc
  · exact inv_deliveredI c b i q hsafe htr (inv_reachableI w b hc)

/-- **Initialize at H (p. 33).** When `ini0` runs in a reply, the agent stands at the homebase. -/
theorem dobrev_ini0_at_home (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {m1 : Mem}
    (h : RunsInReply w b c' i m1 .ini0) : c'.agents.pos i = w.h := by
  obtain ⟨hctx, m0, hdec, hruns⟩ := h
  obtain ⟨hst, -, htb⟩ := ctx_facts w b hb hctx
  have hi := ctx_invI w b hctx i
  rw [hst] at hi
  obtain ⟨m, hdm, hj, hpend⟩ := hi
  have hmm : m = m0 := Option.some.inj (hdm.symm.trans hdec)
  rw [hmm] at hj hpend
  have hok := r4auto_JI (forget (localView c' i)) _ (arrive_JI (forget (localView c' i)) m0 hj hpend)
  have h0 := runs_ini0_trace hruns hok rfl
  rw [(TokensProtocolTraceSound.r4auto_tp _ _).1] at h0
  have htr := htb m0 hdec
  rw [h0] at htr
  exact htr

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolStoreIni0
