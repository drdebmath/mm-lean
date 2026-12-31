module

public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ArriveEqArrivee

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: from frames to reachable configurations (hub #3182 split)

If every control frame keeps `TokensPortsInv.AgentInv` (`FrameOK`), then on every reachable
configuration of `dobrevProtocol w`, at node steps of enabled agents and at arrivals, a `.go q`
returned by `exec` (fuel 256) has `q` below the degree. Proof plan: the invariant of the initial
memory (`mem0`, at H); `arrive` and `r4auto` keep it; `exec` keeps it (induction on fuel with
`FrameOK`); induction over `Reachable` with a per-agent invariant (an agent at a node: `AgentInv`
of its decoded memory after `arrive` on its entry; an agent in transit on `p`: `pending = some p`
and `AgentInv` at `nbr pos p` after recording the arrival, if that node is not `Bh`), through
`compute`, `delivered`, `destroy`, the guard (`guard_fires_keeps_state`: the state is kept) and
`coreRule`. Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §3, pp. 32–37.

| source | Lean name | status |
|---|---|---|
| §3 pp. 32–37: requested moves are through existing ports, given the frames | `go_below_degree_of_frames` | PROVED (the frame lemmas are the hypothesis `hF`, discharged in `TokensInterpreterPorts.frameOK_all`) |
| initial memory at H (Alg. 1, `ini0`) | `init_inv` | PROVED |
| arrival bookkeeping reads only the entry; R4 trigger (p. 35) keeps the invariant | `arrive_eq_arriveE`, `arriveE_of_none`, `r4auto_inv` | PROVED |
| `exec` keeps the invariant (fuel induction; empty stack / fuel 0 are waits) | `exec_inv` | PROVED |
| per-agent invariant over `Reachable` (node step incl. guard and `decorate`, arrival, death) | `AP`, `CInv`, `rule_inv`, `inv_compute`, `delivered_fields`, `inv_delivered`, `inv_step`, `inv_reachable`, `here_go` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsConfig
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensPortsInv

/-- `arrive` reads only the entry of the view. -/
theorem arrive_eq_arriveE (v : NView) (m : Mem) : arrive v m = arriveE v.entry m :=
  arrive_entry_only v m

/-- With no pending move, recording an arrival changes nothing. -/
theorem arriveE_of_none (e : Option ℕ) (m : Mem) (h : m.pending = none) : arriveE e m = m := by
  simp [arriveE, arrive, h]

/-- The invariant of the initial memory at H. -/
theorem init_inv (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    AgentInv w b w.h none (arriveE none mem0) := by
  rw [arriveE_of_none none mem0 rfl]
  unfold AgentInv
  refine ⟨fun h => hb h.symm, rfl, rfl, ?_, ?_, fun _ => w.h, ?_, ?_⟩
  · intro e he
    simp at he
  · intro ha
    simp [mem0] at ha
  · unfold MapF
    refine ⟨rfl, fun h => absurd rfl h, fun y _ hy => ?_⟩
    simp [mem0] at hy
  · show OK w (fun _ => w.h) mem0 _ [Fr.ini0]
    simp only [OK]
    exact ⟨trivial, Or.inr trivial⟩

/-- Rule R4's automatic trigger keeps the invariant: its stack `[r4go, r4fin]` is stale-safe. -/
theorem r4auto_inv (w : GraphInst) (b x : Fin w.n) (ent : Option ℕ) (v : NView) (m : Mem)
    (h : AgentInv w b x ent m) : AgentInv w b x ent (r4auto v m) := by
  unfold r4auto
  split
  · obtain ⟨h1, h2, h3, h4, -, f, hf, -⟩ := h
    unfold AgentInv
    refine ⟨h1, h2, h3, h4, ?_, f, hf, ?_⟩
    · unfold AbortOK
      intro _
      refine Or.inr (Or.inr ?_)
      intro F hF
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hF
      rcases hF with rfl | rfl <;> exact True.intro
    · simp [OK]
  · exact h

/-- `exec` keeps the invariant (induction on the fuel, one `FrameOK` per frame). -/
theorem exec_inv (w : GraphInst) (hF : ∀ F, FrameOK w F) (b : Fin w.n) (hb : b ≠ w.h)
    (N Δ : ℕ) (x : Fin w.n) (ent : Option ℕ) (v : NView) (hd : v.degree = w.G.degree x)
    (he : v.entry = ent) (fuel : ℕ) :
    ∀ m : Mem, AgentInv w b x ent m → StepPost w b x ent (exec N Δ v fuel m) := by
  induction fuel with
  | zero =>
    intro m h
    simp only [exec]
    exact h
  | succ f ih =>
    intro m h
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact h
    · have h' : AgentInv w b x ent { m with stk := fr :: rest } := by
        rw [← hs]
        exact h
      have key := hF fr b N Δ x ent m rest v hb hd he h'
      dsimp only
      generalize step1 N Δ v { m with stk := rest } fr = r at key ⊢
      cases r with
      | ctl m' => exact ih m' key
      | act o a wf m' => exact key
      | fin g m' => exact key

/-- The per-agent invariant, by status: at a node, `AgentInv` of the decoded memory once the
arrival is recorded; in transit on `p`, `AgentInv` at the neighbour once the arrival there is
recorded, if that neighbour is not `Bh`. -/
def AP (w : GraphInst) (b : Fin w.n) (st : Status w.D) (s : ℕ) (x : Fin w.n)
    (e : Option (Fin w.D)) : Prop :=
  match st with
  | .here => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
      AgentInv w b x (e.map Fin.val) (arriveE (e.map Fin.val) m)
  | .transit p => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
      (w.G.nbr x p ≠ b → AgentInv w b (w.G.nbr x p) (some (w.G.rev x p).val)
        (arriveE (some (w.G.rev x p).val) m))
  | .done _ => True
  | .dead => True

/-- The invariant of a configuration: every agent satisfies `AP`. -/
def CInv (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, AP w b (c.agents.status j) (c.agents.state j) (c.agents.pos j) (c.agents.entry j)

/-- One computational step of an agent at a node keeps its invariant. -/
theorem rule_inv (w : GraphInst) (hF : ∀ F, FrameOK w F) (b : Fin w.n) (hb : b ≠ w.h) (s : ℕ)
    (x : Fin w.n) (e : Option (Fin w.D)) (v : LocalView w.D) (hdeg : v.degree = w.G.degree x)
    (hent : v.entry = e) (h : AP w b .here s x e) :
    AP w b (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state x e := by
  obtain ⟨m0, hdec, hinv⟩ := h
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    have hfe : (forget v).entry = e.map Fin.val := by simp [forget, hent]
    have hE := exec_inv w hF b hb w.n (delta w) x (e.map Fin.val) (forget v) hfd hfe 256
      (r4auto (forget v) (arrive (forget v) m0))
      (r4auto_inv w b x _ (forget v) _ (by rw [arrive_eq_arriveE, hfe]; exact hinv))
    unfold coreRule
    rw [hdec]
    simp only
    generalize exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) = r
      at hE ⊢
    rcases r with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · cases a with
      | wait =>
        have hE' : AgentInv w b x (e.map Fin.val) m' := hE
        simp only [decorate, afterAct, AP]
        exact ⟨m', Encodable.encodek m', by rw [arriveE_of_none _ _ hE'.2.1]; exact hE'⟩
      | go p =>
        obtain ⟨hpx, hnext⟩ := hE
        have hp : p < (forget v).degree := by rw [hfd]; exact hpx
        have hpD : p < w.D := lt_of_lt_of_le hpx (w.G.degree_le x)
        have hst : afterAct (net w.G) x (.go ⟨p, hpD⟩) = .transit ⟨p, hpD⟩ := by
          simp [afterAct, net, hpx]
        simp only [hp, ite_true, decorate, hpD, dite_true, hst, AP]
        refine ⟨_, Encodable.encodek _, fun hne => ?_⟩
        have h1 : nbrN w x p = w.G.nbr x ⟨p, hpD⟩ := nbrN_val w x ⟨p, hpD⟩
        have h2 : revN w x p = (w.G.rev x ⟨p, hpD⟩).val := revN_val w x ⟨p, hpD⟩
        rw [← h1] at hne ⊢
        rw [← h2]
        exact hnext hne
    · have hE' : AgentInv w b x (e.map Fin.val) m' := hE
      simp only [decorate, afterAct, AP]
      exact ⟨m', Encodable.encodek m', by rw [arriveE_of_none _ _ hE'.2.1]; exact hE'⟩
    · simp only [decorate, afterAct, AP]
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AP]
    exact ⟨m0, hdec, hinv⟩

/-- A `compute` step of agent `i` keeps `CInv`: `compute` changes only agent `i`'s state and
status (`TokensProtocolTraceSound.compute_fields`), so if the configuration satisfies `CInv` and
the reply `a` (new state, status `afterAct` of its action at `i`'s node and entry) satisfies `AP`
for `i`, every agent satisfies `AP` afterwards. Used for node steps and arrivals in `inv_step`. -/
theorem inv_compute {w : GraphInst} {b : Fin w.n} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : CInv w b c)
    (hi : AP w b (afterAct (net w.G) (c.agents.pos i) a.action) a.state (c.agents.pos i)
      (c.agents.entry i)) : CInv w b (compute c i r a) := by
  obtain ⟨h1, h2, h3, h4⟩ := TokensProtocolTraceSound.compute_fields c i r a
  intro j
  rw [h1, h2, h3, h4]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

/-- The fields of `delivered c b i p` when the neighbour through port `p` is not `Bh`: agent `i`
is moved to `nbr (pos i) p`, its entry becomes `rev (pos i) p`, its status `.here`, and all states
are unchanged (the arrival bookkeeping of `arriveStep`). Used by `inv_delivered`, `inv_step` and
`go_below_degree_of_frames`. -/
theorem delivered_fields {w : GraphInst} {b : Fin w.n} {k : ℕ} (c : Configuration w k)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (delivered c b i p).agents.pos =
        Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) ∧
    (delivered c b i p).agents.entry =
        Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) ∧
    (delivered c b i p).agents.status = Function.update c.agents.status i .here ∧
    (delivered c b i p).agents.state = c.agents.state := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [delivered, arriveStep, net, safe]

/-- Delivering an agent at a node other than `Bh` keeps the invariant. -/
theorem inv_delivered (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) (i : Fin k)
    (p : Fin w.D) (transit : c.agents.status i = .transit p)
    (safe : w.G.nbr (c.agents.pos i) p ≠ b) (hc : CInv w b c) :
    CInv w b (delivered c b i p) := by
  obtain ⟨hpos, hent, hst, hsta⟩ := delivered_fields c i p safe
  intro j
  rw [hpos, hent, hst, hsta]
  by_cases hj : j = i
  · subst hj
    have hi := hc j
    rw [transit] at hi
    obtain ⟨m, hdec, hm⟩ := hi
    simp only [Function.update_self, AP, Option.map_some]
    exact ⟨m, hdec, hm safe⟩
  · simp only [Function.update_of_ne hj]
    exact hc j

/-- One step of `dobrevProtocol w` keeps `CInv`, given the frame lemmas `hF` and `b ≠ H`, for
each constructor of `Step`: a delay changes nothing; a node step of an enabled agent is
`rule_inv` then `inv_compute`; an arrival at a node other than `Bh` is `inv_delivered`, then
`rule_inv` at the new node, then `inv_compute`; a move into `Bh` (`destroy`) sets the agent to
`.dead` (where `AP` is `True`) and leaves the other agents unchanged. Source: Dobrev et al. 2013
§3, pp. 32–37. -/
theorem inv_step (w : GraphInst) (hF : ∀ F, FrameOK w F) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} {death : Bool}
    (hs : Step b (dobrevProtocol w) c d i death) (hc : CInv w b c) : CInv w b d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_compute c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact rule_inv w hF b hb _ _ _ (localView c i) rfl rfl hi
  | arrival _ p tail transit _ safe r _ _ =>
    have hd := inv_delivered w b c i p transit safe hc
    apply inv_compute _ i r _ hd
    have hi := hd i
    rw [(delivered_fields c i p safe).2.2.1, Function.update_self] at hi
    exact rule_inv w hF b hb _ _ _ (localView (delivered c b i p) i) rfl rfl hi
  | death _ p tail transit _ black =>
    intro j
    by_cases hj : j = i
    · subst hj
      have : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [this]
      simp only [AP]
    · have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [e1]
      simp only [Function.update_of_ne hj]
      exact hc j

/-- `CInv` holds on every configuration reachable under `dobrevProtocol w` with black hole `b`,
given the frame lemmas `hF` and `b ≠ H`: the initial configuration (every agent at H, decoded
memory `mem0`) is `init_inv`; each step is `inv_step`. -/
theorem inv_reachable (w : GraphInst) (hF : ∀ F, FrameOK w F) (b : Fin w.n) (hb : b ≠ w.h)
    {k : ℕ} {c : Configuration w k} (h : Reachable b (dobrevProtocol w) c) : CInv w b c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AP, dobrevProtocol, ofGeneric, Option.map_none]
    exact ⟨mem0, Encodable.encodek mem0, init_inv w b hb⟩
  | next _ hs ih => exact inv_step w hF b hb hs ih

/-- At a node: a `.go q` returned by `exec` on the recorded memory has `q` below the degree. -/
theorem here_go (w : GraphInst) (hF : ∀ F, FrameOK w F) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    (c : Configuration w k) (hc : CInv w b c) (i : Fin k) (hst : c.agents.status i = .here)
    (m0 : Mem) (hdec : Encodable.decode (α := Mem) (c.agents.state i) = some m0)
    (o : Option (Bool × Option ℕ)) (q : ℕ) (wf : List (Option ℕ)) (m' : Mem)
    (hx : exec w.n (delta w) (forget (localView c i)) 256
        (r4auto (forget (localView c i)) (arrive (forget (localView c i)) m0)) =
          .act o (.go q) wf m') : q < (forget (localView c i)).degree := by
  have hi := hc i
  rw [hst] at hi
  obtain ⟨m1, hd1, hinv⟩ := hi
  rw [hdec, Option.some.injEq] at hd1
  subst hd1
  have hfd : (forget (localView c i)).degree = w.G.degree (c.agents.pos i) := rfl
  have hfe : (forget (localView c i)).entry = (c.agents.entry i).map Fin.val := rfl
  have hE := exec_inv w hF b hb w.n (delta w) (c.agents.pos i) _ (forget (localView c i)) hfd hfe
    256 (r4auto (forget (localView c i)) (arrive (forget (localView c i)) m0))
      (r4auto_inv w b _ _ (forget (localView c i)) _
        (by rw [arrive_eq_arriveE, hfe]; exact hinv))
  rw [hx] at hE
  obtain ⟨hq, -⟩ := hE
  rw [hfd]
  exact hq

/-- **Requested moves go through existing ports** (Dobrev et al. 2013 §3, pp. 32–37), given the
frame lemmas `hF : ∀ F, FrameOK w F` and `b ≠ H`. On a reachable configuration with
`delta w + 1` agents: (1) for an enabled agent at a node with decoded memory `m0`, a `.go q`
returned by `exec` (fuel 256) after `arrive` and `r4auto` has `q` below the degree of the view;
(2) the same for an agent at the head of the queue of its link `(pos i, p)` once it is delivered
to a neighbour other than `Bh`. Both parts are `here_go`, on `inv_reachable` resp. after
`inv_delivered`. The hypothesis `hF` is discharged in `TokensInterpreterPorts.frameOK_all`. -/
theorem go_below_degree_of_frames (w : GraphInst) (hF : ∀ F, FrameOK w F) (b : Fin w.n)
    (hb : b ≠ w.h) {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    (∀ i, Enabled c i → ∀ m0 : Mem,
      Encodable.decode (α := Mem) (c.agents.state i) = some m0 →
      ∀ o q wf m', exec w.n (delta w) (forget (localView c i)) 256
        (r4auto (forget (localView c i)) (arrive (forget (localView c i)) m0)) =
          .act o (.go q) wf m' → q < (forget (localView c i)).degree) ∧
    (∀ i p tail, c.agents.status i = .transit p → c.queue (c.agents.pos i, p) = i :: tail →
      w.G.nbr (c.agents.pos i) p ≠ b → ∀ m0 : Mem,
      Encodable.decode (α := Mem) ((delivered c b i p).agents.state i) = some m0 →
      ∀ o q wf m', exec w.n (delta w) (forget (localView (delivered c b i p) i)) 256
        (r4auto (forget (localView (delivered c b i p) i))
          (arrive (forget (localView (delivered c b i p) i)) m0)) = .act o (.go q) wf m' →
        q < (forget (localView (delivered c b i p) i)).degree) := by
  have hc := inv_reachable w hF b hb h
  refine ⟨fun i en m0 hdec o q wf m' hx => here_go w hF b hb c hc i en.1 m0 hdec o q wf m' hx,
    fun i p _ htr _ safe m0 hdec o q wf m' hx => ?_⟩
  have hd := inv_delivered w b c i p htr safe hc
  have hst : (delivered c b i p).agents.status i = .here := by
    rw [(delivered_fields c i p safe).2.2.1, Function.update_self]
  exact here_go w hF b hb _ hd i hst m0 hdec o q wf m' hx

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsConfig
