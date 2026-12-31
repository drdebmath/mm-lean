module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFEntryCautious
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFPortTokenStays

@[expose] public section

/-!
# The Dobrev token protocol after the F-1/F-2 refutations: repaired protocol, safety half,
# Lemma 16 gap (hub #3361, #17 Route F-3)

Source: S. Dobrev, P. Flocchini, R. Královič, N. Santoro, *Exploring an unknown dangerous graph
using tokens*, TCS 472 (2013) 28–45 [Dobrev2013Tokens]: Alg. 1–7 and R1–R4 (pp. 32–37), Lemma 9
and Corollary 1 (p. 40), Lemma 10 (p. 41), Lemma 16 (p. 43), Theorem 1 (p. 37, proof p. 44).
Theorem 1 is refuted in the native semantics for the accepted protocol
(`TokensProtocolRefute.dobrevProtocol_not_solvesNative`, #3353) and for the paper-faithful one
(`TokensProtocolFaithful.dobrevProtocolF_not_solvesNative`, #3354); both refutations are kept
unchanged. Coordinator ruling on the Step-1 contract: 11 Dec 2026 (notes on #3361).

## (1) The repaired protocol `dobrevProtocolR` (a repair, not the paper)

`dobrevProtocolR` = `dobrevProtocolF` (accepted #16/#3112 + R-A + R-6') with two more changes of
strategy 17 §2.2:
* **R-B** (not in the paper): `exStart` takes as candidates the nodes `x` that are not safe (tag 1)
  neighbours of `u` and whose port `l2` is not a safe (tag 1) edge (`nbrs1`, `portTag … ≠ 1`).
  Reason: uninformed agents can record a wrong quasi-safe edge (engine finding #3229/#3193), so
  candidates must not be excluded through quasi-safe (tag 2) edges.
* **R-C** (a deviation from the paper): while the agent's own Suspend token lies in H (`sus1`–`sus4`
  on the stack, `tokInH`), R4 skips item 1 and goes straight to Grab-Token at H (Alg. 5 l. 1),
  which takes that token back. This closes the missing case of Lemma 16 (below): R4 inside Suspend
  then ends as the proof's par. 3 says ("it would return to H, and take the token").
  The **more literal alternative R-S** is to add Suspend (`sus1`–`sus4`) to the R4 exception list
  of p. 35 (so Alg. 6 l. 13–14 runs); it is not implemented or simulated. R-C was chosen because
  it is compiled and replay-checked: the #3272 schedule diverges at the R4 event (the agent takes
  its own H token back), and #3320 is already blocked by R-6' (it diverges at event 12).

## (2) Safety half (A1): Lemma 9 and Corollary 1 for `dobrevProtocolF`

`Doomed`, `DInv`, `dinv_step`, `dinv_reachable`, `one_death_per_node`, `dead_le_delta_of_dinv` and
`safety_of_facts` are the Lemma 9 / Corollary 1 argument for **any** protocol satisfying two
protocol facts, `EntryCautious` (R1 p. 32, Lemma 9 proof p. 40: a step onto a link into Bh is a
cautious step) and `PortTokenStays` (a token on a port into Bh is never removed). They are
re-proved here (pattern of the frozen `TokensProtocolDeaths`, which is not imported because its
closure holds the cancelled #3216 stubs). For `dobrevProtocolF` the two facts are the subtasks
#3362 (`TokensProtocolFEntryCautious.dobrevF_bh_entry_cautious`) and #3363
(`TokensProtocolFPortTokenStays.dobrevF_bh_port_token_stays`).

## Source → Lean name → status

| Source | Lean | Status |
| --- | --- | --- |
| Alg. 1–7, R1–R4 with R-A, R-6', R-B, R-C (repair, not the paper) | `nbrs1`, `tokInH`, `step1R`, `execR`, `r4autoR`, `coreRuleR`, `genRuleR`, `dobrevProtocolR` | DEFINED |
| uniformity of the repaired protocol | `dobrevProtocolR_uniform` | PROVED (`rfl`) |
| R-B, R-C change only `exStart` and the R4 trigger | `step1R_eq`, `r4autoR_eq` | PROVED |
| Lemma 9 p. 40 (one death per link), any protocol with the two facts | `one_death_per_node`, `DInv`, `dinv_step`, `dinv_reachable` | PROVED |
| Corollary 1 p. 40 (at most Δ deaths), count under `DInv` | `dead_le_delta_of_dinv`, `safety_of_facts` | PROVED |
| (A1) Lemma 9 + Cor. 1 for `dobrevProtocolF` | `dobrevProtocolF_safety` | PROVED (with #3362, #3363, both proved) |
| Theorem 1 corrected (p. 37/44) for the repaired protocol | `DobrevRTheorem1 : Prop := ∀ w, SolvesNative w (dobrevProtocolR w)` | CONJECTURE, STATED ONLY (not proved, nothing assumes it) |
| (A2) safe-tree soundness of every agent's map | — | NOT STATED here (follow-up below) |
| (A3) Lemma 10 p. 41, informed agents' maps correct | — | NOT STATED here (follow-up below) |

## Follow-up statements (not proved here, not booked)

* (A2) `theorem dobrevProtocol_safe_tree_sound (w) (b) (hb : b ≠ w.h) {c : Configuration w k}
  (h : Reachable b (dobrevProtocol w) c) : ∀ i m, Encodable.decode (α := Mem) (c.agents.state i)
  = some m → ∃ φ, TokensProtocolMapInvariant.SafeHom w b m.map φ`
  (= `dobrev_reachable_safe_hom`, MapInvariant.lean:726, #3229 done, not accepted), and likewise
  for `dobrevProtocolF`.
* (A3) informed agents: full `MapCorrect` (Lemma 10, p. 41) =
  `TokensProtocolInformedMap.dobrev_informed_map_correct` (open #3153; rests on #3241/#3289).
* CONJECTURE `dobrevProtocolR_solvesNative : ∀ w, SolvesNative w (dobrevProtocolR w)`
  (`DobrevRTheorem1`). Evidence only: random campaigns of strategy 17 §2.2 found no stuck run at
  `Kb = 3`. No weaker hypothesis is known that makes Theorem 1 true for `dobrevProtocolF`.

## Findings (C), accepted by the coordinator

* **Lemma 16 (p. 43), missing case (CONFIRMED, PDF checked).** Par. 2 infers that an agent whose
  Suspend token stays in H "went to its primary Sr x and found it empty"; this rests on Alg. 6
  l. 13–14 (p. 37). R4 (p. 35) fires "anytime" the agent arrives at H, with exceptions only for
  Verify l. 20, Grab-Token and β of Verify; Suspend is not excepted, so R4 can fire on the return
  from Alg. 6 l. 2, R4 item 1 takes the other agent's token from Sr2, and the agent restarts with
  its own token left in H (#3354, events e200–e209). The proof omits this case; its steps are
  otherwise sound.
* **#3353 `awake` latch: not an artefact.** The latch (TokenPlaces `compute`) models p. 31 ("when
  waiting (for a token to disappear), the waking up happens after an unpredictable but finite
  amount of time"); `Enabled` is monotone in `awake`, so a configuration with no enabled agent
  under the latch has none without it. The #3353 end state is a protocol failure.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolCorrected

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful

/-! ## (1) The repaired protocol `dobrevProtocolR` (R-B and R-C over `dobrevProtocolF`) -/

/-- (Repair R-B.) Neighbours of `x` over safe (tag 1) edges only. -/
def nbrs1 (mp : List NodeRec) (x : ℕ) : List ℕ :=
  ((nodeAt mp x).ports.filter (fun t => t.1 = 1)).map (fun t => t.2.1)

/-- (Repair R-C.) Suspend frames during which the agent's own token lies in H
(Alg. 6, p. 37: put at l. 1, taken back at l. 13–14 or by Grab-Token). -/
def tokInH (stk : List Fr) : Bool :=
  stk.any fun f => match f with
    | .sus1 | .sus2 | .sus3 | .sus4 => true
    | _ => false

/-- One frame of the repaired protocol: `exStart` takes its candidates `x` among nodes that are
not safe-tree (tag 1) neighbours of `u` and whose port `l2` is not a safe (tag 1) edge (R-B);
every other frame is `step1F` (R-A, and through it the accepted `step1`). -/
def step1R (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) : Res :=
  match f with
  | .exStart u l1 =>
    if m.abort then .ctl { m with abort := false }
    else
      let l2 := entryN v
      let dv := v.degree
      let cs := (List.range m.map.length).filter (fun x => decide (x ≠ u ∧ x ∉ nbrs1 m.map u ∧
        (nodeAt m.map x).deg = dv ∧ portTag m.map x l2 ≠ 1))
      .ctl (push { m with ex := { m.ex with u := u, l1 := l1, l2 := l2, dv := dv, cands := cs } }
        [.exCand])
  | f => step1F N Δ v m f

/-- Run control frames until an atomic computational step (bounded by `fuel`). -/
def execR (N Δ : ℕ) (v : NView) : ℕ → Mem → Res
  | 0, m => .act none .wait [] m
  | f + 1, m =>
    match m.stk with
    | [] => .act none .wait [] m
    | fr :: rest =>
      match step1R N Δ v { m with stk := rest } fr with
      | .ctl m' => execR N Δ v f m'
      | r => r

/-- Rule R4, automatic trigger (p. 35) with `inhibitF` (R-6'), and repair R-C: while the agent's
own Suspend token lies in H (`tokInH`), R4 skips item 1 and goes straight to Grab-Token at H,
which takes that token back (Alg. 5 l. 1). -/
def r4autoR (v : NView) (m : Mem) : Mem :=
  if m.trace.isEmpty && m.dang1 && !m.sr1 && decide (tok v (some 0) = 0) && !inhibitF m.stk then
    if tokInH m.stk then { m with sr1 := true, sr2 := true, stk := [.r4grab false, .r4fin] }
    else { m with stk := [.r4go (hasWake m.stk), .r4fin] }
  else m

/-- The core rule of `dobrevProtocolR` (as `coreRuleF`, with `execR` and `r4autoR`). -/
noncomputable def coreRuleR (N Δ : ℕ) (s : ℕ) (u : NView) : CReply :=
  match Encodable.decode (α := Mem) s with
  | none => ⟨none, s, .wait, [], none⟩
  | some m0 =>
    match execR N Δ u 256 (r4autoR u (arrive u m0)) with
    | .act o a wf m' =>
      match a with
      | .wait => ⟨o, Encodable.encode m', .wait, wf, none⟩
      | .go p =>
        if p < u.degree then ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩
        else ⟨o, Encodable.encode m', .wait, wf, none⟩
    | .fin g m' => ⟨none, Encodable.encode m', .stop, [], some g⟩
    | .ctl m' => ⟨none, Encodable.encode m', .wait, [], none⟩

/-- The generic rule behind the same legality guard as the accepted protocol. -/
noncomputable def genRuleR (N Δ D : ℕ) (s : ℕ) (v : LocalView D) : GReply D :=
  guard s v (decorate D (coreRuleR N Δ s (forget v)))

/-- **The repaired Dobrev token protocol** (accepted #16/#3112 + R-A + R-6' + R-B + R-C).
A repair, not the paper. -/
noncomputable def dobrevProtocolR (w : GraphInst) : TokenPlaces.Protocol w :=
  ofGeneric w (genRuleR w.n (delta w) w.D)

/-- Uniformity, as `dobrevProtocol_uniform` and `dobrevProtocolF_uniform`: the rule depends on the
instance only through `n`, `Δ` and `D` (and the output translation `toMapOutput`). -/
theorem dobrevProtocolR_uniform (w : GraphInst) (s : ℕ) (v : LocalView w.D) :
    (dobrevProtocolR w).rule s v =
      let r := guard s v (decorate w.D (coreRuleR w.n (delta w) s (forget v)))
      ⟨r.operation, r.state, r.action, r.waitFor, r.output.map (toMapOutput w)⟩ := rfl

/-- R-B and R-C change only the frame `exStart` and the R4 trigger: on every other frame
`step1R` is `step1F`. -/
theorem step1R_eq (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : ∀ u l1, f ≠ .exStart u l1) :
    step1R N Δ v m f = step1F N Δ v m f := by
  cases f <;> first | rfl | exact absurd rfl (hf _ _)

/-- Outside a Suspend frame with the own token in H, the R4 trigger is that of `dobrevProtocolF`. -/
theorem r4autoR_eq (v : NView) (m : Mem) (h : tokInH m.stk = false) :
    r4autoR v m = r4autoF v m := by
  simp [r4autoR, r4autoF, h]

/-- **CONJECTURE (Theorem 1, p. 37 / proof p. 44, corrected).** NOT PROVED: stated as a
proposition for the follow-up task; nothing here assumes it. -/
def DobrevRTheorem1 : Prop := ∀ w, SolvesNative w (dobrevProtocolR w)

/-! ## (2) Lemma 9 and Corollary 1 (p. 40) from the two protocol facts, for any protocol -/

section Generic

variable {w : GraphInst} {k : ℕ}

/-- An agent is doomed: dead, or in transit on a link into the black hole. -/
def Doomed (b : Fin w.n) (c : Configuration w k) (i : Fin k) : Prop :=
  c.agents.status i = .dead ∨ ∃ p, c.agents.status i = .transit p ∧ w.G.nbr (c.agents.pos i) p = b

/-- The safety invariant of Lemma 9 (p. 40): transit ports are valid; a doomed agent sits at a
node whose valid port into Bh holds a token; doomed agents sit at pairwise distinct nodes. -/
def DInv (b : Fin w.n) (c : Configuration w k) : Prop :=
  (∀ i p, c.agents.status i = .transit p → p.val < w.G.degree (c.agents.pos i)) ∧
  (∀ i, Doomed b c i → ∃ p : Fin w.D, p.val < w.G.degree (c.agents.pos i) ∧
      w.G.nbr (c.agents.pos i) p = b ∧ 0 < c.resources.places (c.agents.pos i, some p)) ∧
  (∀ i j, Doomed b c i → Doomed b c j → c.agents.pos i = c.agents.pos j → i = j)

/-- Protocol fact 1 (R1 p. 32, Lemma 9 proof p. 40): every step into a link into Bh is cautious. -/
def EntryCautious (b : Fin w.n) (P : Protocol w) (k : ℕ) : Prop :=
  ∀ (c d : Configuration w k) (i : Fin k), Reachable b P c → Step b P c d i false →
    ∀ p : Fin w.D, d.agents.status i = .transit p → w.G.nbr (d.agents.pos i) p = b →
      c.resources.places (d.agents.pos i, some p) = 0 ∧
        d.resources.places (d.agents.pos i, some p) = 1

/-- Protocol fact 2 (R1 p. 32, Lemma 9 p. 40): a token on a port into Bh is never removed. -/
def PortTokenStays (b : Fin w.n) (P : Protocol w) (k : ℕ) : Prop :=
  ∀ (c d : Configuration w k) (i : Fin k) (dth : Bool), Reachable b P c → Step b P c d i dth →
    ∀ (x : Fin w.n) (p : Fin w.D), p.val < w.G.degree x → w.G.nbr x p = b →
      0 < c.resources.places (x, some p) → 0 < d.resources.places (x, some p)

/-- Valid ports into the same neighbour are equal: if `p` and `q` are both valid ports at `x` (`hp`, `hq`: below the degree of `x`) and both lead to the same node (`h`), then `p = q`. -/
theorem port_unique' (x : Fin w.n) (p q : Fin w.D) (hp : p.val < w.G.degree x)
    (hq : q.val < w.G.degree x) (h : w.G.nbr x p = w.G.nbr x q) : p = q := by
  by_contra hne
  exact w.G.nbr_inj x p q hp hq hne h

/-- No action leaves an agent dead: for every action `a`, `afterAct N x a ≠ .dead`. -/
theorem afterAct_ne_dead' {D : ℕ} {V : Type*} (N : Net V D) (x : V) (a : Action D) :
    afterAct N x a ≠ .dead := by
  cases a with
  | wait => simp [afterAct]
  | stop out => simp [afterAct]
  | go q => simp only [afterAct]; split <;> simp

/-- A transit outcome uses a valid port: if `afterAct N x a = .transit p`, then `p.val < N.degree x`. -/
theorem afterAct_transit' {D : ℕ} {V : Type*} (N : Net V D) (x : V) (a : Action D) (p : Fin D)
    (h : afterAct N x a = .transit p) : p.val < N.degree x := by
  cases a with
  | wait => simp [afterAct] at h
  | stop out => simp [afterAct] at h
  | go q =>
    simp only [afterAct] at h
    split at h
    · cases h; assumption
    · cases h

/-- `compute` does not move agents: the positions after `compute c i r a` are exactly the positions in `c`. -/
theorem compute_agents_pos' (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) : (compute c i r a).agents.pos = c.agents.pos := by
  unfold compute
  split <;> (try split) <;> rfl

/-- `compute` updates only agent `i`'s status: the status after `compute c i r a` is `c.agents.status` with `i` replaced by `afterAct (net w.G) (c.agents.pos i) a.action`. -/
theorem compute_agents_status' (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) : (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute
  split <;> (try split) <;> rfl

/-- `delivered` is a frame for other agents: if `j ≠ i`, agent `j` keeps its position and status when `i` is delivered. -/
theorem delivered_frame' (c : Configuration w k) (b : Fin w.n) (i j : Fin k)
    (p : Fin w.D) (hj : j ≠ i) :
    (delivered c b i p).agents.pos j = c.agents.pos j ∧
      (delivered c b i p).agents.status j = c.agents.status j := by
  simp only [delivered, arriveStep]
  split <;> simp [Function.update_of_ne hj]

/-- Frame lemma for `DInv`: if only agent `i` changes between `c` and `d` (`hF`: every other agent keeps position and status), `i` was not doomed in `c`, is not dead in `d`, and any transit port of `i` in `d` is valid (`hHt`) and, when it leads into Bh, was empty in `c` and holds exactly one token in `d` (`hP1`), and tokens on ports into Bh are never removed (`hP2`), then `DInv b d` holds. -/
theorem dinv_frame {b : Fin w.n} {c d : Configuration w k} {i : Fin k}
    (hinv : DInv b c)
    (hF : ∀ j, j ≠ i → d.agents.pos j = c.agents.pos j ∧ d.agents.status j = c.agents.status j)
    (hG : ¬ Doomed b c i) (hHd : d.agents.status i ≠ .dead)
    (hHt : ∀ p, d.agents.status i = .transit p → p.val < w.G.degree (d.agents.pos i))
    (hP1 : ∀ p, d.agents.status i = .transit p → w.G.nbr (d.agents.pos i) p = b →
      c.resources.places (d.agents.pos i, some p) = 0 ∧
        d.resources.places (d.agents.pos i, some p) = 1)
    (hP2 : ∀ (x : Fin w.n) (p : Fin w.D), p.val < w.G.degree x → w.G.nbr x p = b →
      0 < c.resources.places (x, some p) → 0 < d.resources.places (x, some p)) :
    DInv b d := by
  obtain ⟨h1, h2, h3⟩ := hinv
  have _ := hG
  have hdj : ∀ j, j ≠ i → (Doomed b d j ↔ Doomed b c j) := by
    intro j hj
    obtain ⟨hp, hs⟩ := hF j hj
    simp only [Doomed, hp, hs]
  have key : ∀ j, j ≠ i → Doomed b d i → Doomed b d j →
      d.agents.pos i = d.agents.pos j → False := by
    intro j hji hdi hdj' hp
    rcases hdi with hd | ⟨p, ht, hn⟩
    · exact hHd hd
    obtain ⟨hpj, _⟩ := hF j hji
    obtain ⟨q, hqd, hqn, hql⟩ := h2 j ((hdj j hji).1 hdj')
    have hpi : p.val < w.G.degree (d.agents.pos i) := hHt p ht
    have h0 := (hP1 p ht hn).1
    rw [← hpj, ← hp] at hqd hqn hql
    have hpq : p = q := port_unique' _ p q hpi hqd (by rw [hn, hqn])
    subst hpq
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro j p hj
    by_cases hji : j = i
    · subst hji; exact hHt p hj
    · obtain ⟨hp, hs⟩ := hF j hji
      rw [hp]; exact h1 j p (hs ▸ hj)
  · intro j hj
    by_cases hji : j = i
    · subst hji
      rcases hj with hd | ⟨p, ht, hn⟩
      · exact absurd hd hHd
      exact ⟨p, hHt p ht, hn, by rw [(hP1 p ht hn).2]; omega⟩
    · obtain ⟨hp, _⟩ := hF j hji
      obtain ⟨p, hpd, hn, hpl⟩ := h2 j ((hdj j hji).1 hj)
      rw [hp]; exact ⟨p, hpd, hn, hP2 _ p hpd hn hpl⟩
  · intro j j' hj hj' hpos
    by_cases hji : j = i
    · by_cases hj'i : j' = i
      · rw [hji, hj'i]
      · subst hji; exact (key j' hj'i hj hj' hpos).elim
    · by_cases hj'i : j' = i
      · subst hj'i; exact (key j hji hj' hj hpos.symm).elim
      · apply h3 j j' ((hdj j hji).1 hj) ((hdj j' hj'i).1 hj')
        rw [← (hF j hji).1, ← (hF j' hj'i).1]; exact hpos

/-- One step keeps `DInv`, given the two protocol facts. -/
theorem dinv_step {b : Fin w.n} {P : Protocol w} (hE : EntryCautious b P k)
    (hS : PortTokenStays b P k) {c d : Configuration w k} {i : Fin k} {dth : Bool}
    (hc : Reachable b P c) (hinv : DInv b c) (hs : Step b P c d i dth) : DInv b d := by
  have hP2 := fun x p hp hbh hpl => hS c d i dth hc hs x p hp hbh hpl
  cases hs with
  | delay => exact hinv
  | node i r enabled chosen change =>
    refine dinv_frame (i := i) hinv ?_ ?_ ?_ ?_ ?_ hP2
    · intro j hj
      rw [compute_agents_pos', compute_agents_status', Function.update_of_ne hj]
      exact ⟨rfl, rfl⟩
    · rintro (hd | ⟨p, ht, _⟩)
      · rw [enabled.1] at hd; cases hd
      · rw [enabled.1] at ht; cases ht
    · rw [compute_agents_status', Function.update_self]; exact afterAct_ne_dead' _ _ _
    · intro p ht
      rw [compute_agents_status', Function.update_self] at ht
      rw [compute_agents_pos']; exact afterAct_transit' _ _ _ p ht
    · intro p ht hn
      exact hE c _ i hc (Step.node c i r enabled chosen change) p ht hn
  | arrival i p tail transit fifo safe r chosen change =>
    refine dinv_frame (i := i) hinv ?_ ?_ ?_ ?_ ?_ hP2
    · intro j hj
      rw [compute_agents_pos', compute_agents_status', Function.update_of_ne hj]
      exact delivered_frame' c b i j p hj
    · rintro (hd | ⟨q, ht, hn⟩)
      · rw [transit] at hd; cases hd
      · rw [transit] at ht; cases ht; exact safe hn
    · rw [compute_agents_status', Function.update_self]; exact afterAct_ne_dead' _ _ _
    · intro q ht
      rw [compute_agents_status', Function.update_self] at ht
      rw [compute_agents_pos']; exact afterAct_transit' _ _ _ q ht
    · intro q ht hn
      exact hE c _ i hc (Step.arrival c i p tail transit fifo safe r chosen change) q ht hn
  | death i p tail transit fifo black =>
    obtain ⟨h1, h2, h3⟩ := hinv
    have hpos : ∀ j, (destroy c b i p).agents.pos j = c.agents.pos j := by
      intro j; simp [destroy, delivered, arriveStep, net, black]
    have hst : ∀ j, j ≠ i → (destroy c b i p).agents.status j = c.agents.status j := by
      intro j hj; simp [destroy, delivered, arriveStep, net, black, Function.update_of_ne hj]
    have hsti : (destroy c b i p).agents.status i = .dead := by
      simp [destroy, delivered, arriveStep, net, black]
    have hpl : (destroy c b i p).resources.places = c.resources.places := rfl
    have hdj : ∀ j, (Doomed b (destroy c b i p) j ↔ Doomed b c j) := by
      intro j
      by_cases hj : j = i
      · subst hj
        exact ⟨fun _ => Or.inr ⟨p, transit, black⟩, fun _ => Or.inl hsti⟩
      · simp only [Doomed, hpos, hst j hj]
    refine ⟨?_, ?_, ?_⟩
    · intro j q hj
      by_cases hji : j = i
      · subst hji; rw [hsti] at hj; cases hj
      · rw [hst j hji] at hj; rw [hpos]; exact h1 j q hj
    · intro j hj
      rw [hpos, hpl]; exact h2 j ((hdj j).1 hj)
    · intro j j' hj hj' he
      rw [hpos, hpos] at he
      exact h3 j j' ((hdj j).1 hj) ((hdj j').1 hj') he

/-- `DInv` on every reachable configuration, given the two protocol facts. -/
theorem dinv_reachable {b : Fin w.n} {P : Protocol w} (hE : EntryCautious b P k)
    (hS : PortTokenStays b P k) {c : Configuration w k} (h : Reachable b P c) : DInv b c := by
  induction h with
  | initial =>
    refine ⟨?_, ?_, ?_⟩
    · intro i p hi; simp [initial] at hi
    · rintro i (hd | ⟨p, hp, _⟩) <;> simp [initial] at *
    · rintro i j (hd | ⟨p, hp, _⟩) <;> simp [initial] at *
  | next hc hs ih => exact dinv_step hE hS hc ih hs

/-- A death step (`dth = true`) is a `Step.death`: the selected agent `i` was in transit on a port `p` of its node whose link leads into the black hole `b`, and afterwards it is dead at the same position. -/
theorem step_death_facts {b : Fin w.n} {P : Protocol w}
    {c d : Configuration w k} {i : Fin k} {dth : Bool} (hs : Step b P c d i dth)
    (hd : dth = true) : ∃ p, c.agents.status i = .transit p ∧ w.G.nbr (c.agents.pos i) p = b ∧
      d.agents.status i = .dead ∧ d.agents.pos i = c.agents.pos i := by
  cases hs with
  | delay => cases hd
  | node => cases hd
  | arrival => cases hd
  | death i p tail transit fifo black =>
    exact ⟨p, transit, black, by simp [destroy, delivered, arriveStep, net, black],
      by simp [destroy, delivered, arriveStep, net, black]⟩

/-- A dead agent `i` stays dead and keeps its position through any step, whichever agent `j` is selected and whether or not the step is a death. -/
theorem step_dead_stays {b : Fin w.n} {P : Protocol w}
    {c d : Configuration w k} {i j : Fin k} {dth : Bool} (hs : Step b P c d j dth)
    (hi : c.agents.status i = .dead) :
    d.agents.status i = .dead ∧ d.agents.pos i = c.agents.pos i := by
  cases hs with
  | delay => exact ⟨hi, rfl⟩
  | node j r enabled _ _ =>
    have hij : i ≠ j := by rintro rfl; rw [enabled.1] at hi; cases hi
    rw [compute_agents_pos', compute_agents_status', Function.update_of_ne hij]
    exact ⟨hi, rfl⟩
  | arrival j p tail transit _ _ _ _ _ =>
    have hij : i ≠ j := by rintro rfl; rw [transit] at hi; cases hi
    rw [compute_agents_pos', compute_agents_status', Function.update_of_ne hij]
    obtain ⟨h1, h2⟩ := delivered_frame' c b j i p hij
    exact ⟨h2.trans hi, h1⟩
  | death j p tail transit _ _ =>
    have hij : i ≠ j := by rintro rfl; rw [transit] at hi; cases hi
    obtain ⟨h1, h2⟩ := delivered_frame' c b j i p hij
    exact ⟨h2.trans hi, h1⟩

/-- Along an execution, an agent that is dead at time `t` is dead at every later time `t + u` and stays at the same position (iterates `step_dead_stays`). -/
theorem exec_dead_stays {b : Fin w.n} {P : Protocol w}
    (e : Execution w k b P) (t : ℕ) (i : Fin k) (hi : (e.config t).agents.status i = .dead) :
    ∀ u, (e.config (t + u)).agents.status i = .dead ∧
      (e.config (t + u)).agents.pos i = (e.config t).agents.pos i := by
  intro u
  induction u with
  | zero => exact ⟨hi, rfl⟩
  | succ u ih =>
    obtain ⟨h1, h2⟩ := step_dead_stays (e.next (t + u)) ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- Ordered case of Lemma 9 (p. 40), for any protocol with `EntryCautious` and `PortTokenStays`: two deaths at times `t₁ < t₂` of the selected agents at the same node are impossible. The first victim stays dead at that node (`exec_dead_stays`), while `DInv` at the later time forbids a second doomed agent at the node, since the second victim is in transit into Bh. -/
theorem lt_case {b : Fin w.n} {P : Protocol w} (hE : EntryCautious b P k)
    (hS : PortTokenStays b P k) (e : Execution w k b P) (t₁ t₂ : ℕ)
    (h₁ : e.death t₁ = true) (h₂ : e.death t₂ = true)
    (hpos : (e.config t₁).agents.pos (e.selected t₁) = (e.config t₂).agents.pos (e.selected t₂))
    (hlt : t₁ < t₂) : False := by
  obtain ⟨p₁, ht₁, hb₁, hd₁, hq₁⟩ := step_death_facts (e.next t₁) h₁
  obtain ⟨p₂, ht₂, hb₂, _, _⟩ := step_death_facts (e.next t₂) h₂
  obtain ⟨u, rfl⟩ : ∃ u, t₂ = t₁ + 1 + u := ⟨t₂ - (t₁ + 1), by omega⟩
  obtain ⟨hs, hq⟩ := exec_dead_stays e (t₁ + 1) (e.selected t₁) hd₁ u
  have hinv := dinv_reachable hE hS (execution_reachable e (t₁ + 1 + u))
  have heq := hinv.2.2 (e.selected t₁) (e.selected (t₁ + 1 + u)) (Or.inl hs)
    (Or.inr ⟨p₂, ht₂, hb₂⟩) (by rw [hq, hq₁, hpos])
  rw [heq, ht₂] at hs
  cases hs

/-- **Lemma 9 (p. 40)**, any protocol with the two facts: two deaths through the same node
(hence, the graph being simple, the same link) are the same event. -/
theorem one_death_per_node {b : Fin w.n} {P : Protocol w} (hE : EntryCautious b P k)
    (hS : PortTokenStays b P k) (e : Execution w k b P) (t₁ t₂ : ℕ)
    (h₁ : e.death t₁ = true) (h₂ : e.death t₂ = true)
    (hpos : (e.config t₁).agents.pos (e.selected t₁) = (e.config t₂).agents.pos (e.selected t₂)) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact (lt_case hE hS e t₁ t₂ h₁ h₂ hpos h).elim
  · exact h
  · exact (lt_case hE hS e t₂ t₁ h₂ h₁ hpos.symm h).elim

/-- **Corollary 1 (p. 40)**, count: under `DInv`, dead agents inject into the neighbours of Bh, so
at most `degree Bh ≤ Δ` agents are dead. -/
theorem dead_le_delta_of_dinv {b : Fin w.n} {c : Configuration w k} (hinv : DInv b c) :
    (Finset.univ.filter (fun i => c.agents.status i = .dead)).card ≤ delta w := by
  classical
  obtain ⟨_, h2, h3⟩ := hinv
  set S := Finset.univ.filter (fun i => c.agents.status i = .dead) with hS
  set T := (Finset.univ.filter (fun q : Fin w.D => q.val < w.G.degree b)) with hT
  have hinj : Set.InjOn (fun i => c.agents.pos i) (S : Set (Fin k)) := by
    intro i hi j hj he
    simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact h3 i j (Or.inl hi) (Or.inl hj) he
  have hsub : S.image (fun i => c.agents.pos i) ⊆ T.image (fun q => w.G.nbr b q) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨p, hpd, hn, _⟩ := h2 i (Or.inl hi)
    refine Finset.mem_image.2 ⟨w.G.rev (c.agents.pos i) p, ?_, ?_⟩
    · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      have := w.G.rev_valid _ p hpd
      rwa [hn] at this
    · have := w.G.rev_spec _ p hpd
      rwa [hn] at this
  have hTc : T.card ≤ w.G.degree b := by
    have : T.card ≤ (Finset.range (w.G.degree b)).card := by
      apply Finset.card_le_card_of_injOn (fun q : Fin w.D => q.val)
      · intro q hq
        simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
        simpa using hq
      · intro q _ q' _ he; exact Fin.ext he
    simpa using this
  have hdeg : w.G.degree b ≤ delta w := by
    unfold delta; exact Finset.le_sup (Finset.mem_univ b)
  calc S.card = (S.image (fun i => c.agents.pos i)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (T.image (fun q => w.G.nbr b q)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ delta w := hTc.trans hdeg

/-- **Lemma 9 + Corollary 1 (p. 40)**, assembled for any protocol with the two facts, in the
shape of the frozen `TokensProtocolSafety.dobrev_safety`. -/
theorem safety_of_facts (b : Fin w.n) (P : Protocol w)
    (hE : EntryCautious b P (delta w + 1)) (hS : PortTokenStays b P (delta w + 1)) :
    (∀ (e : Execution w (delta w + 1) b P) (t₁ t₂ : ℕ) (p : Fin w.D),
      e.death t₁ = true → e.death t₂ = true →
      (e.config t₁).agents.status (e.selected t₁) = .transit p →
      (e.config t₂).agents.status (e.selected t₂) = .transit p →
      (e.config t₁).agents.pos (e.selected t₁) = (e.config t₂).agents.pos (e.selected t₂) →
      t₁ = t₂) ∧
    ∀ c : Configuration w (delta w + 1), Reachable b P c →
      (Finset.univ.filter (fun i => c.agents.status i = .dead)).card ≤ delta w ∧
      ∃ i, c.agents.status i ≠ .dead := by
  refine ⟨fun e t₁ t₂ _ h₁ h₂ _ _ hpos => one_death_per_node hE hS e t₁ t₂ h₁ h₂ hpos,
    fun c hc => ?_⟩
  have hle := dead_le_delta_of_dinv (dinv_reachable hE hS hc)
  refine ⟨hle, ?_⟩
  by_contra hall
  simp only [not_exists, not_not] at hall
  have huniv : (Finset.univ.filter (fun i => c.agents.status i = .dead)) = Finset.univ := by
    ext i; simp [hall i]
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
  omega

end Generic

/-! ## (2) `dobrevProtocolF_safety` (A1) -/

/-- **(A1) Lemma 9 + Corollary 1 (p. 40) for the paper-faithful protocol `dobrevProtocolF`.** At
most one agent dies through each link into the black hole, at most `Δ` agents die, and some agent
of the team of `Δ + 1` is alive on every reachable configuration. -/
theorem dobrevProtocolF_safety (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) :
    (∀ (e : Execution w (delta w + 1) b (dobrevProtocolF w)) (t₁ t₂ : ℕ) (p : Fin w.D),
      e.death t₁ = true → e.death t₂ = true →
      (e.config t₁).agents.status (e.selected t₁) = .transit p →
      (e.config t₂).agents.status (e.selected t₂) = .transit p →
      (e.config t₁).agents.pos (e.selected t₁) = (e.config t₂).agents.pos (e.selected t₂) →
      t₁ = t₂) ∧
    ∀ c : Configuration w (delta w + 1), Reachable b (dobrevProtocolF w) c →
      (Finset.univ.filter (fun i => c.agents.status i = .dead)).card ≤ delta w ∧
      ∃ i, c.agents.status i ≠ .dead :=
  safety_of_facts b (dobrevProtocolF w)
    (fun _ _ _ hc hs _ ht hbh => TokensProtocolFEntryCautious.dobrevF_bh_entry_cautious w b hb hc hs ht hbh)
    (fun _ _ _ _ hc hs _ _ hp hbh hpl => TokensProtocolFPortTokenStays.dobrevF_bh_port_token_stays w b hb hc hs hp hbh hpl)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolCorrected
