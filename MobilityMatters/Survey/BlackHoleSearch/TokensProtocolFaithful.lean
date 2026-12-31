module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRegression
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolReplay
public import MobilityMatters.Survey.BlackHoleSearch.Shared.CrouteSound

@[expose] public section

/-!
# The Dobrev token protocol with the paper-ward R4 repairs only, and its deadlock (#17 Route F-2)

Source: S. Dobrev, P. Flocchini, R. Královič, N. Santoro, *Exploring an unknown dangerous graph
using tokens*, TCS 472 (2013) 28–45 [Dobrev2013Tokens], §3 pp. 32–37 (Alg. 1–7, rules R1–R4),
Theorem 1 p. 37/44. Strategy: `builds/coordinator-review/strategy-17-10dec.md` §2.2 and §4
(Route F, user decision 11 Dec 2026).

`dobrevProtocolF` is the accepted `TokensProtocolImplementation.dobrevProtocol` (hub #16, #3112)
with exactly two changes, both toward the paper. Nothing else is copied or changed: `step1F`
falls through to the accepted `step1` on every other frame.

* **R-A** (p. 35, R4 item 4 and p. 36 Alg. 5 l. 5: once R4 fires, the agent works with the
  knowledge of both storerooms). In `step1F (.r4go wake)` both branches push
  `{ m with sr1 := true, sr2 := true }` (the test choosing R4 item 1 still reads the old `sr1`,
  and `route [1]` still goes explicitly to Sr2), and the R4 entry of `grab3` sets
  `sr1 := true, sr2 := true` as well. So `r4grab`/`grab*` and `r4wake`/`wk*` use Sr1 as primary
  storeroom, as pp. 35 and 39 require. In the accepted protocol the knowledge was updated only
  in `r4fin`, after Grab-Token and Wake-Up.
* **R-6'** (p. 35: R4 fires "anytime" except Verify l. 20, Grab-Token, β of Verify). In
  `inhibitF`, the frame `.ini1 _` is replaced by `.cs0 _ true`: R4 stays inhibited before and
  during Initialize's cautious step (`ini0`, `cs0 _ true`, `cs1`, `cs2`) but may fire at H once
  `cs2` has recorded the storeroom (Alg. 2 l. 6 then returns to H, where p. 35 lets R4 fire).

R-B (safe-edge candidates in `exStart`) and R-C (skip R4 item 1 while the own token is in H)
of the strategy are **not** applied: R-B is not in the paper, R-C is a deviation from it.

## Deviation table of the faithful variant (compare `TokensProtocolImplementation`, items 1–10)

Items 1–5 and 7–10 of `TokensProtocolImplementation` hold unchanged for `dobrevProtocolF`
(guard as a wait, `Kb` for `K`, the longer β, Alg. 3 l. 14 applied at `v`, abandoned cautious
step, conjunctive waits, termination/fuel conventions, `toMapOutput`, discrepancy recovery of
#3112). Item 6 is narrowed:

6'. R4 is not applied while Initialize has not finished its cautious step (`ini0`, `cs0 _ true`,
   `cs1`, `cs2`), while the agent's token is on a link (`cs1`, `cs2`), or inside R4 (`r4go`,
   `r4take`, `r4grab`, `r4wake`, `r4fin`); besides these, only the paper's exclusions (Verify
   l. 20 and its β traversals `vFwd`/`vBack`, Grab-Token `grab0`–`grab3`). R4 resets the map to
   H (the paper's simplification, p. 35). R4's storeroom knowledge is set when R4 fires (R-A).

## Source → Lean name → status

| Source | Lean | Status |
| --- | --- | --- |
| Alg. 1–7, R1–R4 (pp. 32–37) with R-A and R-6' | `inhibitF`, `step1F`, `execF`, `r4autoF`, `coreRuleF`, `genRuleF`, `dobrevProtocolF`, `dobrevProtocolF_uniform` | DEFINED; uniformity PROVED (`rfl`) |
| #3272 run (214 events, 6 nodes, Δ = 3, 4 agents, black hole 5) | `replay2`, `replay2_reach`, `replay3`, `replay3_exec`, `cInst`, `sched`, `run_checked` | PROVED (one `cbv` evaluation of the replay; every replayed event is a native `TokenPlaces.Step` of `dobrevProtocolF`) |
| the run ends stuck: no agent enabled or in transit, agent O (= 2) waits at H | `stuck_config` | PROVED |
| Theorem 1 (p. 37, proof p. 44) for the faithful protocol in the native semantics | `dobrevProtocolF_not_solvesNative : ¬ ∀ w, SolvesNative w (dobrevProtocolF w)` | PROVED (refutation): the replay extended by delays is a `Scheduler` execution in which agent 2 is never done, so no configuration is `Solved` |

The paper-level reading of the run (each event against Alg. 1–7 and R1–R4) is the audit note of
hub task #3354. In short: agent O is suspended (Alg. 1 l. 11; at Alg. 6 l. 2 it finds V's Verify token in Sr2 and returns),
R4 fires on O's return to H (p. 35 has no Suspend exception), R4 item 1 lets the empty-handed O
take a token from Sr2, O restarts, its own Suspend token stays in H, and every live agent ends
waiting on the centre of H.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolRegression TokensProtocolReplay

/-! ## The protocol with R-A and R-6' -/

/-- Frames during which rule R4 is not applied (R-6': `.ini1 _` of the accepted `inhibit` is
replaced by `.cs0 _ true`). -/
def inhibitF (stk : List Fr) : Bool :=
  stk.any fun f => match f with
    | .grab0 | .grab1 | .grab2 | .grab3 | .vFwd _ | .vBack _ | .cs1 _ _ | .cs2 _ _
    | .ini0 | .cs0 _ true | .r4go _ | .r4take | .r4grab _ | .r4wake _ | .r4fin => true
    | _ => false

/-- One frame (R-A in `grab3` and `r4go`; every other frame is the accepted `step1`). -/
def step1F (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) : Res :=
  match f with
  | .grab3 =>
    if 0 < tok v none then
      let known := if 1 - primP m = 0 then m.sr1 else m.sr2
      if known || m.stk.contains Fr.r4fin then .act (some (false, none)) .wait [] m
      else .act (some (false, none)) .wait []
        { m with sr1 := true, sr2 := true, stk := [.r4wake (hasWake m.stk), .r4fin] }
    else .act none (.go (backP m)) [] (push m [.grab0])
  | .r4go wake =>
    if v.carried = 0 ∧ m.sr1 = false then
      .ctl (push { m with sr1 := true, sr2 := true }
        [.home, .route [1], .r4take, .home, .r4grab wake])
    else .ctl (push { m with sr1 := true, sr2 := true } [.home, .r4grab wake])
  | f => step1 N Δ v m f

/-- Run control frames until an atomic computational step (bounded by `fuel`). -/
def execF (N Δ : ℕ) (v : NView) : ℕ → Mem → Res
  | 0, m => .act none .wait [] m
  | f + 1, m =>
    match m.stk with
    | [] => .act none .wait [] m
    | fr :: rest =>
      match step1F N Δ v { m with stk := rest } fr with
      | .ctl m' => execF N Δ v f m'
      | r => r

/-- Rule R4, automatic trigger (p. 35), with the narrowed inhibition `inhibitF`. -/
def r4autoF (v : NView) (m : Mem) : Mem :=
  if m.trace.isEmpty && m.dang1 && !m.sr1 && decide (tok v (some 0) = 0) && !inhibitF m.stk then
    { m with stk := [.r4go (hasWake m.stk), .r4fin] }
  else m

/-- The core rule of `dobrevProtocolF` (as `coreRule`, with `execF` and `r4autoF`). -/
noncomputable def coreRuleF (N Δ : ℕ) (s : ℕ) (u : NView) : CReply :=
  match Encodable.decode (α := Mem) s with
  | none => ⟨none, s, .wait, [], none⟩
  | some m0 =>
    match execF N Δ u 256 (r4autoF u (arrive u m0)) with
    | .act o a wf m' =>
      match a with
      | .wait => ⟨o, Encodable.encode m', .wait, wf, none⟩
      | .go p =>
        if p < u.degree then ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩
        else ⟨o, Encodable.encode m', .wait, wf, none⟩
    | .fin g m' => ⟨none, Encodable.encode m', .stop, [], some g⟩
    | .ctl m' => ⟨none, Encodable.encode m', .wait, [], none⟩

/-- The generic rule behind the same legality guard as the accepted protocol. -/
noncomputable def genRuleF (N Δ D : ℕ) (s : ℕ) (v : LocalView D) : GReply D :=
  guard s v (decorate D (coreRuleF N Δ s (forget v)))

/-- **The paper-faithful Dobrev token protocol** (accepted protocol + R-A + R-6'). -/
noncomputable def dobrevProtocolF (w : GraphInst) : TokenPlaces.Protocol w :=
  ofGeneric w (genRuleF w.n (delta w) w.D)

/-- Uniformity, as `dobrevProtocol_uniform`. -/
theorem dobrevProtocolF_uniform (w : GraphInst) (s : ℕ) (v : LocalView w.D) :
    (dobrevProtocolF w).rule s v =
      let r := guard s v (decorate w.D (coreRuleF w.n (delta w) s (forget v)))
      ⟨r.operation, r.state, r.action, r.waitFor, r.output.map (toMapOutput w)⟩ := rfl

/-! ## Replay of native steps (from `ownscratch/lane8/HomeHolderCex3272.lean`, ported) -/

section Replay

variable {w : GraphInst} {k : ℕ}

/-- The initial snapshot `start2 w k` matches the initial configuration `initial w k (dobrevProtocolF w)`. -/
theorem matches2_initial : Matches2 (start2 w k) (initial w k (dobrevProtocolF w)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by funext j; simp [start2, initial],
    fun j => by simp [start2, initial, List.getD_eq_getElem?_getD]⟩

/-- The atomic step for agent `i` in snapshot `s`, at degree bound `Δ`: run `execF w.n Δ` (fuel `256`) on `r4autoF` applied to the arrived memory `s.base.mem i`, viewed through `forget (view s.base i)`. Return `some` of the resulting `Atom2` when the step is `.act` with action `.wait`, or `.go p` with `p < u.degree` (recording `pending := some p`); return `none` otherwise. -/
def instruction2 (Δ : ℕ) (s : Snap w k) (i : Fin k) : Option Atom2 :=
  let u := forget (view s.base i)
  match execF w.n Δ u 256 (r4autoF u (arrive u (s.base.mem i))) with
  | .act o .wait wf m => some ⟨o, .wait, wf, m⟩
  | .act o (.go p) wf m =>
    if p < u.degree then some ⟨o, .go p, wf, {m with pending := some p}⟩ else none
  | _ => none

/-- If `instruction2 Δ s i = some a`, then `coreRuleF w.n Δ` at the encoding of `s.base.mem i` and the forgotten view `forget (view s.base i)` equals `a.raw` applied to the encoding of `a.next`. -/
theorem instruction2_core {Δ : ℕ} {s : Snap w k} {i : Fin k} {a : Atom2}
    (h : instruction2 Δ s i = some a) :
    coreRuleF w.n Δ (Encodable.encode (s.base.mem i)) (forget (view s.base i)) =
      a.raw (Encodable.encode a.next) := by
  unfold instruction2 at h
  unfold coreRuleF
  rw [Encodable.encodek]
  dsimp only at h
  split at h
  · cases h
    simp_all [Atom2.raw]
  · split at h
    · cases h
      simp_all [Atom2.raw]
    · simp at h
  · simp at h

/-- One atomic step for agent `i` in snapshot `s` at degree bound `Δ`: take `instruction2 Δ s i`, and if its (decorated) operation passes `opOK` at `view s.base i`, return `some (applyAtom2 s i a)`; otherwise return `none`. -/
def atomic2 (Δ : ℕ) (s : Snap w k) (i : Fin k) : Option (Snap w k) := do
  let a ← instruction2 Δ s i
  if opOK (view s.base i) (decorate w.D (a.raw 0)).operation then some (applyAtom2 s i a)
  else none

/-- Soundness of `atomic2`: if `delta w = Δ`, `s` matches `c` (`hm : Matches2 s c`), and `atomic2 Δ s i = some t`, then there are new resources `r` and the reply `a` of `(dobrevProtocolF w).rule` at `c.agents.state i` and `localView c i`, such that `a.operation` is `Chosen` from `c.resources` to `r` at `i` and `c.agents.pos i`, `r` is a `TokenChange` for `i`, and `t` matches `compute c i r a`. -/
theorem atomic2_sound {Δ : ℕ} (hΔ : delta w = Δ) {s t : Snap w k} {c : Configuration w k}
    (i : Fin k) (hm : Matches2 s c) (h : atomic2 Δ s i = some t) :
    ∃ r, let a := (dobrevProtocolF w).rule (c.agents.state i) (localView c i)
      Chosen c.resources r i (c.agents.pos i) a.operation ∧
      TokenChange i (c.agents.pos i) c.resources r ∧ Matches2 t (compute c i r a) := by
  unfold atomic2 at h
  cases hi : instruction2 Δ s i with
  | none => simp [hi] at h
  | some a =>
    simp only [hi, Option.bind_eq_bind, Option.bind] at h
    let raw := decorate w.D (a.raw 0)
    have hok : opOK (view s.base i) raw.operation = true := by
      by_contra hn
      simp [raw, hn] at h
    have ht : applyAtom2 s i a = t := by simpa [raw, hok] using h
    subst t
    let reply : Reply w := ⟨raw.operation, Encodable.encode a.next, raw.action, raw.waitFor, none⟩
    have hrule : (dobrevProtocolF w).rule (c.agents.state i) (localView c i) = reply := by
      have hv : localView c i = view s.base i := by
        unfold localView view
        rw [hm.pos, hm.entry, hm.resources]
      rw [hm.state, hv, dobrevProtocolF_uniform]
      dsimp only
      rw [hΔ, instruction2_core hi, guard_passes]
      · rfl
      · exact hok
    obtain ⟨hc, ht⟩ := resources_legal s.base i raw.operation hok
    refine ⟨updateResources s.base i raw.operation, ?_⟩
    dsimp only
    rw [hrule]
    refine ⟨by simpa only [reply, hm.resources, hm.pos] using hc,
      by simpa only [hm.resources, hm.pos] using ht, ?_⟩
    have hmem : Function.update (fun j => Encodable.encode (s.base.mem j)) i
        (Encodable.encode a.next)
        = fun j => Encodable.encode (Function.update s.base.mem i a.next j) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
    have hwait : Function.update (fun j => (s.wait j).toFinset) i
        ((a.wf.filterMap (convPlace w.D)).toFinset)
        = fun j => (Function.update s.wait i (a.wf.filterMap (convPlace w.D)) j).toFinset := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (rw [compute_waitFor, hm.waitFor]; exact hwait)
      | (intro j
         rw [compute_awake]
         simp only [applyAtom2, getD_map_finRange]
         by_cases hji : j = i
         · subst hji; simp
         · rw [Function.update_of_ne hji]
           simp only [hji, ite_false, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
           rw [enabled_iff hm j, hm.waitFor, hm.pos]
           simp [List.mem_toFinset, raw])
      | (cases he : (decorate w.D (a.raw 0)).action <;>
          simp [compute, applyAtom2, reply, raw, he, actStep, hm.pos, hm.entry, hm.status,
            hm.state, hm.queue, hmem, net]
         all_goals (split <;> rfl))

/-- One event; deaths are not replayed (`none`). -/
def tick2 (Δ : ℕ) (b : Fin w.n) (s : Snap w k) (i : Fin k) : Option (Snap w k) :=
  match s.base.status i with
  | .here => if enabledB s i then atomic2 Δ s i else none
  | .transit p =>
    match s.base.queue (s.base.pos i, p) with
    | [] => none
    | j :: _ =>
      if j = i then
        if w.G.nbr (s.base.pos i) p = b then none else atomic2 Δ (land2 s i p) i
      else none
  | _ => none

/-- Soundness of one replayed event: if `delta w = Δ`, `s` matches `c`, and `tick2 Δ b s i = some t`, then there is a configuration `d` reached from `c` by a `Step b (dobrevProtocolF w) c d i false` (a node step when `i` was `.here`, an arrival step when `i` was in transit), and `t` matches `d`. -/
theorem tick2_sound {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} {s t : Snap w k}
    {c : Configuration w k} {i : Fin k} (hm : Matches2 s c) (h : tick2 Δ b s i = some t) :
    ∃ d, Step b (dobrevProtocolF w) c d i false ∧ Matches2 t d := by
  unfold tick2 at h
  cases hs : s.base.status i with
  | here =>
    by_cases he : enabledB s i = true
    · have hu : atomic2 Δ s i = some t := by simpa [hs, he] using h
      have enabled : Enabled c i := (enabled_iff hm i).2 he
      obtain ⟨r, hc, ht, hh⟩ := atomic2_sound hΔ i hm hu
      exact ⟨_, Step.node c i r enabled hc ht, hh⟩
    · simp [hs, he] at h
  | transit p =>
    have ht : c.agents.status i = .transit p := (congrFun hm.status i).trans hs
    cases hq : s.base.queue (s.base.pos i, p) with
    | nil => simp [hs, hq] at h
    | cons j rest =>
      by_cases hj : j = i
      · subst j
        have hqueue : c.queue (c.agents.pos i, p) = i :: rest := by
          simpa only [hm.queue, hm.pos] using hq
        by_cases hb : w.G.nbr (s.base.pos i) p = b
        · simp [hs, hq, hb] at h
        · have safe : w.G.nbr (c.agents.pos i) p ≠ b := by
            rw [hm.pos]
            exact hb
          have hu : atomic2 Δ (land2 s i p) i = some t := by simpa [hs, hq, hb] using h
          obtain ⟨r, hc, hchange, hh⟩ := atomic2_sound hΔ i (land2_matches hm i p hb) hu
          have hp := delivered_pos c b i p safe
          rw [hp] at hc hchange
          exact ⟨_, Step.arrival c i p rest ht hqueue safe r hc hchange, hh⟩
      · simp [hs, hq, hj] at h
  | done _ => simp [hs] at h
  | dead => simp [hs] at h

/-- Replay the agent schedule `sel` (at degree bound `Δ`, black hole `b`) starting from snapshot `s`: apply `tick2` for each agent in order, returning `some` of the final snapshot if every event succeeds and `none` as soon as one fails (`tick2` returns `none`). -/
def replay2 (Δ : ℕ) (b : Fin w.n) : List (Fin k) → Snap w k → Option (Snap w k)
  | [], s => some s
  | i :: rest, s =>
    match tick2 Δ b s i with
    | none => none
    | some t => replay2 Δ b rest t

/-- A successful replay reaches a reachable configuration: if `delta w = Δ`, `s` matches `c`, `c` is `Reachable b (dobrevProtocolF w)`, and `replay2 Δ b sel s = some s'`, then there is a `d` that is `Reachable b (dobrevProtocolF w)` with `s'` matching `d`. -/
theorem replay2_reach {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} :
    ∀ (sel : List (Fin k)) {s s' : Snap w k} {c : Configuration w k},
      Matches2 s c → Reachable b (dobrevProtocolF w) c → replay2 Δ b sel s = some s' →
      ∃ d, Reachable b (dobrevProtocolF w) d ∧ Matches2 s' d
  | [], s, s', c, hm, hr, h => by
    simp only [replay2, Option.some.injEq] at h
    subst h
    exact ⟨c, hr, hm⟩
  | i :: rest, s, s', c, hm, hr, h => by
    simp only [replay2] at h
    cases htk : tick2 Δ b s i with
    | none => simp [htk] at h
    | some t =>
      rw [htk] at h
      obtain ⟨d, hstep, hd⟩ := tick2_sound hΔ hm htk
      exact replay2_reach hΔ rest hd (Reachable.next hr hstep) h

end Replay

/-! ## A checked replay: the run as the prefix of a `Scheduler` execution -/

section Checked

variable {w : GraphInst} {k : ℕ}

/-- A replayed event selects an agent that is enabled or in transit. -/
theorem tick2_sel {Δ : ℕ} {b : Fin w.n} {s t : Snap w k} {c : Configuration w k} {i : Fin k}
    (hm : Matches2 s c) (h : tick2 Δ b s i = some t) :
    Enabled c i ∨ ∃ q, c.agents.status i = .transit q := by
  unfold tick2 at h
  cases hs : s.base.status i with
  | here =>
    by_cases he : enabledB s i = true
    · exact Or.inl ((enabled_iff hm i).2 he)
    · simp [hs, he] at h
  | transit p => exact Or.inr ⟨p, (congrFun hm.status i).trans hs⟩
  | done _ => simp [hs] at h
  | dead => simp [hs] at h

/-- Before the event of agent `i` (with `rest` still to come): every agent that is enabled or
in transit is selected now or later, and agent `j0` is at a node or in transit. -/
def pendingOK (s : Snap w k) (i : Fin k) (rest : List (Fin k)) (j0 : Fin k) : Bool :=
  (List.finRange k).all (fun j => !(enabledB s j || isTransit (s.base.status j)) ||
    decide (j = i) || decide (j ∈ rest)) &&
  (isHere (s.base.status j0) || isTransit (s.base.status j0))

/-- The replay that also checks `pendingOK` before every event. -/
def replay3 (Δ : ℕ) (b : Fin w.n) (j0 : Fin k) : List (Fin k) → Snap w k → Option (Snap w k)
  | [], s => some s
  | i :: rest, s =>
    if pendingOK s i rest j0 then
      match tick2 Δ b s i with
      | none => none
      | some t => replay3 Δ b j0 rest t
    else none

/-- If `s` matches `c` and `pendingOK s i rest j0 = true`, then in `c` agent `j0` is neither `.dead` nor `.done out` for any `out`: the second conjunct of `pendingOK` says `j0` is `.here` or in transit in `s`, which transfers through `hm`. -/
theorem pendingOK_j0 {s : Snap w k} {c : Configuration w k} {i : Fin k} {rest : List (Fin k)}
    {j0 : Fin k} (hm : Matches2 s c) (h : pendingOK s i rest j0 = true) :
    c.agents.status j0 ≠ .dead ∧ ∀ out, c.agents.status j0 ≠ .done out := by
  simp only [pendingOK, Bool.and_eq_true] at h
  have h2 := h.2
  rw [hm.status]
  constructor
  · intro hd
    rw [hd] at h2
    simp [isHere, isTransit] at h2
  · intro out hd
    rw [hd] at h2
    simp [isHere, isTransit] at h2

/-- If `s` matches `c` (`hm`) and `pendingOK s i rest j0 = true` (`h`), then every agent `j` that is
enabled in `c` or in transit in `c` (`hj`) is either the agent `i` about to move or occurs in the
remaining schedule `rest`: the first conjunct of `pendingOK` allows an enabled or in-transit agent
only at `i` or in `rest`. -/
theorem pendingOK_pend {s : Snap w k} {c : Configuration w k} {i : Fin k} {rest : List (Fin k)}
    {j0 : Fin k} (hm : Matches2 s c) (h : pendingOK s i rest j0 = true) (j : Fin k)
    (hj : Enabled c j ∨ ∃ q, c.agents.status j = .transit q) : j = i ∨ j ∈ rest := by
  simp only [pendingOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  have h1 := h.1 j
  have hb : (enabledB s j || isTransit (s.base.status j)) = true := by
    rcases hj with he | ⟨q, hq⟩
    · rw [(enabled_iff hm j).1 he]; rfl
    · rw [hm.status] at hq
      rw [hq]
      simp [isTransit]
  rw [hb] at h1
  simpa using h1

/-- A checked replay is the prefix of an execution: configurations `cs t` linked by native steps
of the selected agents, every selected agent enabled or in transit, every agent enabled or in
transit selected again before the end, and agent `j0` neither dead nor done before the end. -/
theorem replay3_exec {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} (j0 d0 : Fin k) :
    ∀ (sel : List (Fin k)) {s s' : Snap w k} {c : Configuration w k},
      Matches2 s c → replay3 Δ b j0 sel s = some s' →
      ∃ cs : ℕ → Configuration w k, cs 0 = c ∧ Matches2 s' (cs sel.length) ∧
        ∀ t < sel.length,
          Step b (dobrevProtocolF w) (cs t) (cs (t + 1)) (sel.getD t d0) false ∧
          (Enabled (cs t) (sel.getD t d0) ∨
            ∃ q, (cs t).agents.status (sel.getD t d0) = .transit q) ∧
          (∀ j, (Enabled (cs t) j ∨ ∃ q, (cs t).agents.status j = .transit q) →
            ∃ u, t ≤ u ∧ u < sel.length ∧ sel.getD u d0 = j) ∧
          (cs t).agents.status j0 ≠ .dead ∧ ∀ out, (cs t).agents.status j0 ≠ .done out
  | [], s, s', c, hm, h => by
    simp only [replay3, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => c, rfl, hm, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | i :: rest, s, s', c, hm, h => by
    simp only [replay3] at h
    by_cases hp : pendingOK s i rest j0 = true
    · simp only [hp, ↓reduceIte] at h
      cases htk : tick2 Δ b s i with
      | none => rw [htk] at h; exact absurd h (by simp)
      | some t =>
        rw [htk] at h
        obtain ⟨d, hstep, hd⟩ := tick2_sound hΔ hm htk
        have hsel := tick2_sel hm htk
        obtain ⟨cs', h0, hm', hall⟩ := replay3_exec hΔ j0 d0 rest hd h
        refine ⟨fun n => match n with | 0 => c | n + 1 => cs' n, rfl, hm', ?_⟩
        intro u hu
        cases u with
        | zero =>
          refine ⟨?_, hsel, ?_, pendingOK_j0 hm hp⟩
          · simpa [h0] using hstep
          · intro j hj
            rcases pendingOK_pend hm hp j hj with hji | hjr
            · exact ⟨0, le_rfl, by simp, by simp [hji]⟩
            · obtain ⟨n, hn, hnj⟩ := List.mem_iff_getElem.mp hjr
              refine ⟨n + 1, Nat.zero_le _, by simp [hn], ?_⟩
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, hnj]
        | succ u =>
          have hu' : u < rest.length := by simpa using hu
          obtain ⟨hs1, hs2, hs3, hs4⟩ := hall u hu'
          refine ⟨by simpa using hs1, by simpa using hs2, ?_, by simpa using hs4⟩
          intro j hj
          obtain ⟨v, hv1, hv2, hv3⟩ := hs3 j (by simpa using hj)
          exact ⟨v + 1, by omega, by simp [hv2], by simpa using hv3⟩
    · simp [hp] at h

end Checked


/-! ## The graph: H = 0, Sr1 = 1, Sr2 = 2, A = 3, B = 4, black hole 5 -/

/-- The degree of each node of the six-node graph, indexed by node: `![2, 3, 3, 3, 3, 2]`. The
port bound `3` in `cGraph` is the maximum of these degrees. -/
def cDegrees : Fin 6 → ℕ := ![2, 3, 3, 3, 3, 2]
/-- The neighbour table of the six-node graph: `cNbr x p` is the node reached from `x` through
port `p` (ports are indexed by `Fin 3`, the degree bound; a port with `p.val ≥ cDegrees x` has no
meaningful entry). -/
def cNbr : Fin 6 → Fin 3 → Fin 6 :=
  ![![1, 2, 1], ![0, 3, 5], ![0, 3, 4], ![2, 4, 1], ![2, 3, 5], ![4, 1, 4]]
/-- The reverse-port table of the six-node graph: for a valid port `p` at `x`, `cRev x p` is the
port at the neighbour `cNbr x p` that leads back to `x`. -/
def cRev : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 2, 1], ![1, 0, 0], ![1, 1, 1], ![2, 1, 0], ![2, 2, 0]]

/-- The six-node port graph on `Fin 6` with degree bound `3`, assembled from the tables `cDegrees`,
`cNbr` and `cRev`; the port-graph axioms (`degree_le`, `nbr_inj`, `rev_valid`, `rev_spec`) are
discharged by `decide`. -/
def cGraph : PortGraph (Fin 6) 3 where
  degree := cDegrees
  degree_le := by decide
  nbr := cNbr
  nbr_inj := by decide
  rev := cRev
  rev_valid := by decide
  rev_spec := by decide

/-- Explicit port routes for the six-node graph: for `x ≠ z`, `cRoutes z x` is a list of ports
taking a walk from `x` to `root z` that avoids `z` (the empty list when `x = root z`), checked by
`cRouteOK` in the proof of `cInst.twoConnected`. The entries with `x = z` are unused placeholders
`[]`. -/
def cRoutes : Fin 6 → Fin 6 → List (Fin 3) :=
  ![![[], [], [1, 2], [2], [1, 2], [1]], ![[], [], [0], [0, 0], [0, 0], [0, 0, 0]],
    ![[], [0], [], [2, 0], [1, 2, 0], [1, 0]], ![[], [0], [0], [], [0, 0], [1, 0]],
    ![[], [0], [0], [0, 0], [], [1, 0]], ![[], [0], [0], [0, 0], [0, 0], []]]

/-- Boolean checker for a port route from `x` to `root z` in `cGraph` avoiding `z`: the empty
route is accepted exactly when `x = root z`; for a head port `p` followed by `ps`, it requires
`x ≠ z`, `cNbr x p ≠ z` and `p.val < cDegrees x`, and recurses on `ps` from `cNbr x p`. -/
def cRouteOK (z : Fin 6) (x : Fin 6) : List (Fin 3) → Bool
  | [] => decide (x = root z)
  | p :: ps =>
    let y := cNbr x p
    decide (x ≠ z ∧ y ≠ z ∧ p.val < cDegrees x) && cRouteOK z y ps

/-- Soundness of `cRouteOK`: if `h : cRouteOK z x ps = true`, then following `ps` from `x`
gives a `Relation.ReflTransGen` walk in `cGraph` from `x` to `root z` in which every step `a → b`
satisfies `a ≠ z ∧ b ≠ z ∧ Adj cGraph a b` (so the walk avoids `z`). Delegates to
`Shared.CrouteSound.checkedRoute_sound`, whose two defining equations for `cRouteOK` hold by `rfl`. -/
theorem cRoute_sound (z x : Fin 6) (ps : List (Fin 3)) (h : cRouteOK z x ps = true) :
    Relation.ReflTransGen (fun a b => a ≠ z ∧ b ≠ z ∧ Adj cGraph a b) x (root z) :=
  Shared.CrouteSound.checkedRoute_sound cGraph z (root z) (cRouteOK z) (fun _ => rfl)
    (fun _ _ _ => rfl) x ps h

/-- The six-node counterexample instance: `n = 6`, degree bound `D = 3`, graph `G = cGraph` and
homebase `h = 0`. `noLoops` is by `decide`; `twoConnected` is proved from the explicit routes
`cRoutes` via `cRoute_sound`, joining the routes to `root z` for the two endpoints. -/
abbrev cInst : GraphInst where
  n := 6
  D := 3
  G := cGraph
  h := 0
  noLoops := by unfold NoLoops; decide
  twoConnected := by
    refine ⟨by decide, ?_⟩
    intro z x y hx hy
    have h : ∀ z x, x ≠ z → cRouteOK z x (cRoutes z x) = true := by decide
    apply (cRoute_sound z x _ (h z x hx)).trans
    refine Relation.ReflTransGen.mono ?_ (root z) y (cRoute_sound z y _ (h z y hy)).swap
    intro a b he
    obtain ⟨ha, hb, p, hp, e⟩ := he
    exact ⟨hb, ha, cGraph.rev b p, e ▸ cGraph.rev_valid b p hp,
      e ▸ cGraph.rev_spec b p hp⟩

/-- The degree bound of the counterexample instance is `3`: `delta cInst` is the supremum of the
degrees in `cGraph`, at most `3` by `cGraph.degree_le` and attained at node `1`. -/
theorem delta_c : delta cInst = 3 := by
  unfold delta
  exact le_antisymm (Finset.sup_le fun x _ => cGraph.degree_le x)
    (Finset.le_sup (f := cInst.G.degree) (Finset.mem_univ (1 : Fin 6)))

/-- The black hole node of the counterexample instance `cInst`: node `5`. -/
abbrev cHole : Fin 6 := 5

/-- The schedule (agents Z = 0, Y = 1, O = 2, V = 3): `ownscratch/strategy17/sched3272_4agents.json`,
produced by `cex3272_4agents_f.py` on `dobrev_sim_f.py` (R-A and R-6' only); it is the #3272 schedule
unchanged. -/
def sched : List (Fin 4) := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1]

/-- The end of the run: no agent enabled or in transit, agent O (= 2) at a node. -/
def stuckB (s : Snap cInst 4) : Bool :=
  (List.finRange 4).all (fun i => !enabledB s i && !isTransit (s.base.status i)) &&
  isHere (s.base.status 2)

set_option cbv.maxSteps 20000000 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
/-- The 214 events of `sched` replay on `dobrevProtocolF` with every check passing, and end stuck. -/
theorem run_checked : (replay3 3 cHole 2 sched (start2 cInst 4)).any stuckB = true := by cbv

/-- The run's prefix as configurations, and its stuck end. -/
theorem run_exec : ∃ cs : ℕ → Configuration cInst 4,
    cs 0 = initial cInst 4 (dobrevProtocolF cInst) ∧
    (∀ t < sched.length,
      Step cHole (dobrevProtocolF cInst) (cs t) (cs (t + 1)) (sched.getD t 0) false ∧
      (Enabled (cs t) (sched.getD t 0) ∨
        ∃ q, (cs t).agents.status (sched.getD t 0) = .transit q) ∧
      (∀ j, (Enabled (cs t) j ∨ ∃ q, (cs t).agents.status j = .transit q) →
        ∃ u, t ≤ u ∧ u < sched.length ∧ sched.getD u 0 = j) ∧
      (cs t).agents.status 2 ≠ .dead ∧ ∀ out, (cs t).agents.status 2 ≠ .done out) ∧
    (∀ i, ¬ Enabled (cs sched.length) i ∧ ∀ p, (cs sched.length).agents.status i ≠ .transit p) ∧
    (cs sched.length).agents.status 2 = .here := by
  obtain ⟨s, hr, hok⟩ := (Option.any_eq_true _ _).mp run_checked
  obtain ⟨cs, h0, hm, hall⟩ := replay3_exec delta_c 2 0 sched
    (matches2_initial (w := cInst) (k := 4)) hr
  simp only [stuckB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at hok
  obtain ⟨hq, h2⟩ := hok
  refine ⟨cs, h0, hall, ?_, ?_⟩
  · intro i
    have hi := hq i
    simp only [Bool.not_eq_true'] at hi
    refine ⟨fun he => ?_, fun p hp => ?_⟩
    · rw [(enabled_iff hm i).1 he] at hi
      exact absurd hi.1 (by decide)
    · rw [hm.status] at hp
      rw [hp] at hi
      exact absurd hi.2 (by simp [isTransit])
  · rw [hm.status]
    revert h2
    cases s.base.status 2 <;> simp [isHere]

/-- The stuck configuration reached by `sched` on `dobrevProtocolF`. -/
theorem stuck_config : ∃ c : Configuration cInst 4, Reachable cHole (dobrevProtocolF cInst) c ∧
    (∀ i, ¬ Enabled c i ∧ ∀ p, c.agents.status i ≠ .transit p) ∧
    c.agents.status 2 = .here := by
  obtain ⟨cs, h0, hall, hq, h2⟩ := run_exec
  have hreach : ∀ t ≤ sched.length, Reachable cHole (dobrevProtocolF cInst) (cs t) := by
    intro t
    induction t with
    | zero => intro _; rw [h0]; exact Reachable.initial
    | succ t ih =>
      intro ht
      exact Reachable.next (ih (by omega)) (hall t (by omega)).1
  exact ⟨_, hreach _ le_rfl, hq, h2⟩

/-- **Theorem 1 of Dobrev–Flocchini–Královič–Santoro (p. 37) fails for the paper-faithful
protocol** (accepted protocol + R-A + R-6') in the native semantics. On the six-node graph `cInst`
(Δ = 3, four agents, homebase 0, black hole 5), the 214 events of `sched` followed by delays form
a `Scheduler` execution; it ends with no agent enabled or in transit and agent 2 waiting at H, so
agent 2 is never done and no configuration of the execution is `Solved`. -/
theorem dobrevProtocolF_not_solvesNative : ¬ ∀ w, SolvesNative w (dobrevProtocolF w) := by
  intro H
  have H2 := (H cInst).2 cHole (by decide)
  generalize hd : delta cInst = d at H2
  rw [delta_c] at hd
  subst hd
  obtain ⟨cs, h0, hall, hq, h2⟩ := run_exec
  set L := sched.length with hL
  let e : Execution cInst (3 + 1) cHole (dobrevProtocolF cInst) :=
    { config := fun t => cs (min t L)
      selected := fun t => sched.getD t 0
      death := fun _ => false
      starts := by simp [h0]
      next := fun t => by
        by_cases ht : t < L
        · have h1 : min t L = t := Nat.min_eq_left (Nat.le_of_lt ht)
          have h2 : min (t + 1) L = t + 1 := Nat.min_eq_left ht
          simp only [h1, h2]
          exact (hall t ht).1
        · have h1 : min t L = L := Nat.min_eq_right (by omega)
          have h2 : min (t + 1) L = L := Nat.min_eq_right (by omega)
          simp only [h1, h2]
          exact Step.delay _ _ (hq _).1 (hq _).2 }
  have hlate : ∀ t, ¬ t < L → e.config t = cs L := fun t ht =>
    congrArg cs (Nat.min_eq_right (by omega))
  have hearly : ∀ t, t < L → e.config t = cs t := fun t ht =>
    congrArg cs (Nat.min_eq_left (Nat.le_of_lt ht))
  have hpend : ∀ t i, (Enabled (e.config t) i ∨ ∃ q, (e.config t).agents.status i = .transit q) →
      ∃ u, t ≤ u ∧ e.selected u = i ∧
        (Enabled (e.config u) i ∨ ∃ q, (e.config u).agents.status i = .transit q) := by
    intro t i hi
    by_cases ht : t < L
    · rw [hearly t ht] at hi
      obtain ⟨u, htu, huL, hu⟩ := (hall t ht).2.2.1 i hi
      refine ⟨u, htu, hu, ?_⟩
      rw [hearly u huL, ← hu]
      exact (hall u huL).2.1
    · rw [hlate t ht] at hi
      rcases hi with he | ⟨q, hq'⟩
      · exact absurd he (hq i).1
      · exact absurd hq' ((hq i).2 q)
  have hs : Scheduler e :=
    ⟨fun t i p hp => hpend t i (Or.inr ⟨p, hp⟩), fun t i he => hpend t i (Or.inl he)⟩
  obtain ⟨T, hT⟩ := H2 e hs
  obtain ⟨-, hsol⟩ := hT
  have hnd : (e.config T).agents.status 2 ≠ .dead ∧
      ∀ out, (e.config T).agents.status 2 ≠ .done out := by
    by_cases hT' : T < L
    · rw [hearly T hT']
      exact (hall T hT').2.2.2
    · rw [hlate T hT', h2]
      exact ⟨by simp, fun out => by simp⟩
  obtain ⟨m, out, hout, -⟩ := hsol 2 hnd.1
  exact hnd.2 out hout

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
