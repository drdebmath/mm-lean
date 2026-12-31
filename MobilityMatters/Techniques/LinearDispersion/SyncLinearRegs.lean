module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearPhases

@[expose] public section

/-!
# Obligation 8 of the staged rule: every field of every register stays small (hub task 7731)

`SyncLinearDesign` reduces general-start synchronous dispersion in `O(k)` rounds to eight named
obligations.  This file treats the last one, `RegOk` in the field form `FieldsOk`: in every round of a
synchronous run every register is the encoding of its fields, and every field is at most
`6000 (L + D) + 1000`, where `L ≥ k` bounds the labels.  The rule is our own completion of [Kshemkalyani2025Almost] §8.1 p. 21
(Theorem 8.1, a sketch), not the printed algorithm; nothing here is a statement of that paper.

## The argument

`Ok K P N c T X a` is an invariant of one register `a`, for the common stage size `N` and clock `c`.
Every function of `core` keeps it (`Ok.core`), whatever the co-located robots are, as long as they
satisfy it too: no fact about trees, tours or positions is used.  The fields (`k` robots):

| fields | bound | reason |
|---|---|---|
| flags, `role`, `mode`, `cmd`, `ev`, `here`, `trip`, `dmv`, `probe`, `res`, `claim`, `ok`, `scan`, `lk` | a constant | literals of the rule |
| all ports, also those in `rec0`, `rec1` | `D + 1` | a port below the degree, a reverse port, or a copy (`some 1` in `walkT2`) |
| `lab`, `tgt`, `col`, `minIn` | `L` | copies of identifiers, which are below `L` (any bound with `k ≤ L`) |
| `off` | `D + 1 + L` | `expandDecide` adds at most `k` and probes again only below the degree (`offP`, `claimL`) |
| `plen`, `dep`, `cs`, `t`, `added` | the clock | at most `+ 1` in a round, and `0` at the start of a stage |
| `cf` | `2N + L` | the first tour stops as soon as `2N ≤ cs + cf` |
| `s` | clock `+ 2N + L` | `cs + cf` when the leader is made, then at most `+ 1` in a round |
| `quota` | clock `+ 3` | `(t + 3) / 4` |
| `T` | below `LE N = 2672 N + 576` | `tick` |
| `N` | `2k` while some robot is not neutral | **not a matter of the rule alone**, see below |

**What stops the doubling of `N`.**  Nothing in `core` compares `N` with a bound: `newStage` doubles
the `N` of every robot that is not neutral.  The doubling stops because in phase U of the first stage
with `N > k` all robots become neutral: a labelled component has at least `N` robots after phase U
(`SyncLinearDesign.unified_size`), and there are only `k`.  This needs `StageInv` at the start of
that stage, and `UnifyOk`.  A hypothesis of this kind cannot be avoided: `FieldsOk` itself implies
that every robot is neutral at some time (`exists_neutral_of_fieldsOk`).

## Status

| source | Lean name | status |
|---|---|---|
| item (1): the register is the encoding of its fields, every round | `reg_eq_encode` | PROVED (synchronous run only) |
| item (2): one Compute keeps the invariant of a register | `Ok.core` | PROVED (hypotheses: the invariant for the own and the co-located registers, at most `k` robots, degree at most `D`, `1 ≤ P`, and `rv p ≤ P` for every port `p`) |
| items (2), (3): all robots that are not neutral share `N = 2 ^ s` and the clock, and satisfy the invariant, every round | `run_ok` | PROVED (synchronous run only) |
| items (2), (3): in round `t` every field is at most `2t + L + D + 21`, for labels below `L`, `k ≤ L` | `fields_le_time` | PROVED (synchronous run only) |
| all robots are neutral after phase U of a stage with `N > k` | `NeutralOk`, `neutralOk_of_stages` | PROVED (CONDITIONAL: `StagesOk`, `UnifyOk`) |
| `StageInv` at the start of every stage | `StagesOk`, `stagesOk_of_obligations` | PROVED (CONDITIONAL: `UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`) |
| item (3), obligation 8 in the field form | `fieldsOk_of_neutral` | PROVED (CONDITIONAL: `NeutralOk`) |
| the same | `fieldsOk_of_stages` | PROVED (CONDITIONAL: `StagesOk`, `UnifyOk`) |
| obligation 8, `RegOk 1792` | `regOk_of_obligations` | PROVED (CONDITIONAL: `UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`) |
| statement of hub task 1181 | `exists_syncLinearCert_of_six` | PROVED (CONDITIONAL: the same six; obligations 1 and 8 are no longer hypotheses) |
| `FieldsOk` implies that every robot is neutral at some time | `exists_neutral_of_fieldsOk` | PROVED (hypothesis: `FieldsOk`, synchronous run) |

**Not covered here.**  `FieldsOk` and `RegOk` without a hypothesis, and the obligations 2 to 7
themselves (`UnifyOk`, `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk`, `LinkOk`): they are proved
in `SyncLinearUnify`, `SyncLinearClaim`, `SyncLinearSettle` and `SyncLinearLink`, so `RegOk 1792`
is proved without a hypothesis in `SyncLinearSettle` (`regOk`).  `NeutralOk` and `StagesOk` are
not proved here; runs that are not synchronous; the best constants.  No survey row follows.
There is no computation in this file: everything stated as PROVED is a proof.

Moved from `Survey/Dispersion/SyncLinearRegs.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.SyncLinearRegs

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.LinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule (b2n toAct encT)
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases

/-! ## Optional numbers and node records -/

/-- An optional number is at most `B`, if there is one. -/
def LeO (B : ℕ) (x : Option ℕ) : Prop := ∀ p, x = some p → p ≤ B

theorem le_lit {m n : ℕ} (h : Nat.ble m n = true) : m ≤ n := Nat.le_of_ble_eq_true h

theorem leO_none (B : ℕ) : LeO B none := nofun

theorem leO_some {B p : ℕ} (h : p ≤ B) : LeO B (some p) := fun _ e => Option.some.inj e ▸ h

theorem leO_or {B : ℕ} {x y : Option ℕ} (hx : LeO B x) (hy : LeO B y) : LeO B (x.or y) := by
  cases x with
  | none => exact hy
  | some a => exact hx

theorem leO_omin {B : ℕ} {x y : Option ℕ} (hx : LeO B x) (hy : LeO B y) : LeO B (omin x y) := by
  cases x with
  | none => cases y <;> exact hy
  | some a =>
    cases y with
    | none => exact hx
    | some b => exact leO_some ((min_le_left a b).trans (hx a rfl))

theorem leO_minO {B : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ≤ B) : LeO B (minO l) := by
  induction l with
  | nil => exact leO_none B
  | cons a l ih =>
    exact leO_omin (leO_some (h a List.mem_cons_self))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem leO_map {B : ℕ} {rv : ℕ → ℕ} (hrv : ∀ p, rv p ≤ B) (x : Option ℕ) : LeO B (x.map rv) := by
  cases x with
  | none => exact leO_none B
  | some a => exact leO_some (hrv a)

/-- Every pointer of the record is at most `P`, and the least label that arrived at most `K`. -/
structure RecOk (K P : ℕ) (R : NodeRec) : Prop where
  par : LeO P R.par
  kid : LeO P R.kid
  sib : LeO P R.sib
  link : LeO P R.link
  lsib : LeO P R.lsib
  door : LeO P R.door
  minIn : LeO K R.minIn
  par2 : LeO P R.par2
  kid2 : LeO P R.kid2
  sib2 : LeO P R.sib2

theorem recOk_nil (K P : ℕ) : RecOk K P {} := by constructor <;> exact leO_none _

/-! ## The invariant of one register -/

/-- **The invariant of one register.**  `K` bounds the labels and the number of robots, `P` the ports;
`N` and `c` are the common stage size and clock; `T` bounds the counters that grow by at most one in a
round (`T = c` between two rounds, `T = c + 1` before the tick); `X` bounds `cf` during the first tour
(`X = 2N` between two rounds). -/
structure Ok (K P N c T X : ℕ) (a : Reg) : Prop where
  fresh : a.fresh = false
  clkN : a.role ≠ .neu → a.N = N
  clkT : a.role ≠ .neu → a.T = c
  /-- a neutral robot has lost its counters -/
  zero : a.role = .neu → a.N = 0 ∧ a.T = 0 ∧ a.plen = 0 ∧ a.dep = 0 ∧ a.cs = 0 ∧ a.cf = 0 ∧
    a.s = 0 ∧ a.t = 0 ∧ a.off = 0 ∧ a.probe = 0 ∧ a.claim = 0 ∧ a.added = 0 ∧ a.quota = 0
  lab : a.lab ≤ K
  rec0 : RecOk K P a.rec0
  rec1 : RecOk K P a.rec1
  here : a.here ≤ 2
  plen : a.plen ≤ T
  o0 : a.o0 ≤ P
  o1 : a.o1 ≤ P
  o2 : a.o2 ≤ P
  b0 : a.b0 ≤ P
  b1 : a.b1 ≤ P
  b2 : a.b2 ≤ P
  trip : a.trip ≤ 3
  q : LeO P a.q
  nx : LeO P a.nx
  fr : LeO P a.fr
  dep : a.dep ≤ T
  cs : a.cs ≤ T
  cf : a.cf ≤ 2 * N + K
  /-- during the first tour of phase U the count is small -/
  cfT : a.mode = .t1 → a.cf ≤ X
  /-- the count begins at zero -/
  cfZ : T = 0 → a.cf = 0
  mv : LeO P a.mv
  dmv : a.dmv ≤ 2
  pf : LeO P a.pf
  s : a.s ≤ T + 2 * N + K
  t : a.t ≤ T
  a1 : LeO P a.a1
  a2 : LeO P a.a2
  a3 : LeO P a.a3
  off : a.off ≤ P + K
  vf : LeO P a.vf
  probe : a.probe ≤ 3
  res : a.res ≤ 3
  resp : LeO P a.resp
  retp : LeO P a.retp
  claim : a.claim ≤ 4
  clp : LeO P a.clp
  ok : a.ok ≤ 3
  added : a.added ≤ T
  quota : a.quota ≤ T + 3
  scan : a.scan ≤ 3
  tgt : a.tgt ≤ K
  col : LeO K a.col
  lk : a.lk ≤ 2
  ln : LeO P a.ln
  ap : LeO P a.ap
  /-- only a leader moves its offset -/
  offL : a.role ≠ .lead → a.off = 0
  /-- a leader that is taking a node does not probe -/
  claimL : a.role = .lead → a.claim ≠ 0 → a.scan = 1 ∧ a.probe = 0
  /-- a leader that probes or takes a node has a small offset -/
  offP : a.role = .lead → a.probe ≠ 0 ∨ a.claim ≠ 0 → a.off ≤ P
  walkN : a.walk = true → a.role ≠ .neu
  /-- walkers exist only in phase U -/
  walkU : a.walk = true → c < G0 N
  /-- in phase U nobody probes, and the leaders rest -/
  restU : c < G0 N → a.probe = 0 ∧ a.claim = 0 ∧ (a.role = .lead → a.mode = .idle)

variable {K P N c T X : ℕ} {a b o L : Reg} {co : List Reg}

/-- The bounds grow with `T` and `X`. -/
theorem Ok.mono (h : Ok K P N c T X a) {T' X' : ℕ} (hT : T ≤ T') (hX : X ≤ X') :
    Ok K P N c T' X' a :=
  { h with
    plen := h.plen.trans hT, dep := h.dep.trans hT, cs := h.cs.trans hT
    cfT := fun e => (h.cfT e).trans hX
    cfZ := fun e => h.cfZ (by omega)
    s := h.s.trans (by omega), t := h.t.trans hT, added := h.added.trans hT
    quota := h.quota.trans (by omega) }

/-- A neutral register is good at every time of every stage. -/
theorem Ok.neutral (h : Ok K P N c T X a) (hr : a.role = .neu) (N' c' T' X' : ℕ) :
    Ok K P N' c' T' X' a := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.zero hr
  exact { h with
    clkN := fun e => absurd hr e, clkT := fun e => absurd hr e
    plen := by omega, dep := by omega, cs := by omega, cf := by omega
    cfT := fun _ => by omega
    cfZ := fun _ => h6
    s := by omega, t := by omega, added := by omega, quota := by omega
    walkU := fun e => absurd (h.walkN e) (by simp [hr])
    restU := fun _ => ⟨h10, h11, fun e => by rw [hr] at e; cases e⟩ }

theorem ok_neu (i : ℕ) : Ok K P N c T X (neuReg i) := by
  constructor <;>
    first
    | exact recOk_nil K P
    | exact leO_none _
    | simp [neuReg]

theorem ok_stl {i lab : ℕ} {r : NodeRec} (hl : lab ≤ K) (hr : RecOk K P r) :
    Ok K P N c T X (stlReg i lab N c r) := by
  constructor <;>
    first
    | exact hr
    | exact hl
    | exact recOk_nil K P
    | exact leO_none _
    | simp [stlReg]

theorem ok_free {i lab : ℕ} (hl : lab ≤ K) : Ok K P N c T X (freeReg i lab N c) := by
  constructor <;>
    first
    | exact hl
    | exact recOk_nil K P
    | exact leO_none _
    | simp [freeReg]

theorem ok_lead {i lab s t : ℕ} {e : Ev} (hl : lab ≤ K) (hs : s ≤ T + 2 * N + K) (ht : t ≤ T) :
    Ok K P N c T X (leadReg i lab N c s t e) := by
  constructor <;>
    first
    | exact hl
    | exact hs
    | exact ht
    | exact recOk_nil K P
    | exact leO_none _
    | simp [leadReg]

/-! ## Small helpers of the rule -/

theorem Ok.recHere (h : Ok K P N c T X a) : RecOk K P (recHere a) := by
  unfold SyncLinearDesign.recHere
  split
  · exact h.rec1
  · exact h.rec0

theorem setRec_role (a : Reg) (R : NodeRec) : (setRec a R).role = a.role := by
  unfold setRec; split <;> rfl

theorem Ok.setRec (h : Ok K P N c T X a) {R : NodeRec} (hR : RecOk K P R) :
    Ok K P N c T X (setRec a R) := by
  unfold SyncLinearDesign.setRec
  split
  · exact { h with rec1 := hR }
  · exact { h with rec0 := hR }

theorem Ok.becomeSet (h : Ok K P N c T X a) (hr : a.role ≠ .neu) {R : NodeRec} (hR : RecOk K P R)
    {x y : Option ℕ} (hx : LeO P x) (hy : LeO P y) : Ok K P N c T X (becomeSet a R x y) := by
  unfold SyncLinearDesign.becomeSet
  rw [h.clkN hr, h.clkT hr]
  exact ok_stl h.lab { hR with par := hx, sib := hy }

theorem Ok.issue (h : Ok K P N c T X a) (m : Cmd) {x y z : Option ℕ} (hx : LeO P x) (hy : LeO P y)
    (hz : LeO P z) : Ok K P N c T X (issue a m x y z) :=
  { h with a1 := hx, a2 := hy, a3 := hz }

theorem Ok.outAt (h : Ok K P N c T X a) (i : ℕ) : outAt a i ≤ P := by
  unfold SyncLinearDesign.outAt
  split
  · exact h.o0
  · exact h.o1
  · exact h.o2

theorem Ok.backAt (h : Ok K P N c T X a) (i : ℕ) : backAt a i ≤ P := by
  unfold SyncLinearDesign.backAt
  split
  · exact h.b0
  · exact h.b1
  · exact h.b2

theorem ok_of_find {p : Reg → Bool} (hco : ∀ b ∈ co, Ok K P N c T X b) (h : co.find? p = some b) :
    Ok K P N c T X b := hco b (List.mem_of_find?_eq_some h)

/-! ## Settled robots -/

theorem Ok.applyCmd (h : Ok K P N c T X a) (hL : Ok K P N c T X L) :
    Ok K P N c T X (applyCmd a L) := by
  have hR := h.recHere
  unfold SyncLinearDesign.applyCmd
  dsimp only
  split
  · exact h.setRec { hR with par2 := hL.a1, sib2 := hL.a2, kid2 := hL.a3 }
  · exact h.setRec { hR with kid2 := hL.a1 }
  · refine Ok.setRec (a := { a with lab := L.lab }) { h with lab := hL.lab } ?_
    exact { recOk_nil K P with
      par := hR.par2, kid := hR.kid2, sib := hR.sib2, par2 := hR.par2, kid2 := hR.kid2
      sib2 := hR.sib2 }
  · exact ok_neu _
  · exact h.setRec { hR with kid := hL.a1 }
  · exact h.setRec { hR with kid := hL.a1, door := hL.a2 }
  · exact h.setRec { hR with link := hL.a1, lsib := hL.a2 }
  · exact h.setRec { hR with }
  · exact h

theorem applyCmd_role (a L : Reg) : (applyCmd a L).role = a.role ∨ (applyCmd a L).role = .neu := by
  unfold applyCmd
  dsimp only
  split <;> first | exact Or.inr rfl | exact Or.inl rfl | exact Or.inl (setRec_role _ _)

theorem Ok.settlerRest (h : Ok K P N c T X a) (hr : a.role ≠ .neu)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (settlerRest a co r).1 := by
  unfold SyncLinearDesign.settlerRest
  extract_lets r0 a'
  have h1 : Ok K P N c T X a' ∧ a'.role = a.role := by
    unfold a'
    split
    · refine ⟨{ h with rec0 := { h.rec0 with kid := ?_, minIn := ?_ } }, rfl⟩
      · dsimp only
        split
        · rename_i p hp
          rw [← hp]
          refine leO_minO _ fun x hx => ?_
          obtain ⟨b, hb, hx⟩ := List.mem_filterMap.1 hx
          exact (hco b (List.mem_filter.1 hb).1).ap x hx
        · exact h.rec0.kid
      · refine leO_omin h.rec0.minIn (leO_minO _ fun x hx => ?_)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (hco b (List.mem_filter.1 hb).1).lab
    · exact ⟨h, rfl⟩
  clear_value a'
  obtain ⟨h1, h2⟩ := h1
  split
  · rename_i b hb
    have hb' : Ok K P N c T X b := by
      split at hb
      · exact ok_of_find hco hb
      · cases hb
    have h3 : a'.role ≠ .neu := h2 ▸ hr
    exact { ok_free (N := N) (c := c) (i := a'.id) h1.lab with
      clkN := fun _ => h1.clkN h3, clkT := fun _ => h1.clkT h3
      plen := hb'.plen, b0 := hb'.b0, b1 := hb'.b1, b2 := hb'.b2, zero := nofun }
  · exact h1

theorem Ok.settlerOne (h : Ok K P N c T X o) (hr : o.role ≠ .neu)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (settlerOne o co r).1 := by
  unfold SyncLinearDesign.settlerOne
  split
  · rename_i b hb
    have hb' := ok_of_find hco hb
    split
    · exact { h with
        trip := le_lit rfl, here := le_lit rfl, plen := hb'.plen
        o0 := hb'.o0, o1 := hb'.o1, o2 := hb'.o2, b0 := hb'.b0, b1 := hb'.b1, b2 := hb'.b2
        zero := fun e => absurd e hr }
    · extract_lets a'
      have h1 : Ok K P N c T X a' := h.applyCmd hb'
      split
      · exact h1
      · rename_i h2
        exact h1.settlerRest (by simpa using h2) hco r
  · exact h.settlerRest hr hco r

theorem Ok.settlerTwo (h : Ok K P N c T X o) (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) :
    Ok K P N c T X (settlerTwo o co r).1 := by
  unfold SyncLinearDesign.settlerTwo
  extract_lets a1 a2 p
  have h1 : Ok K P N c T X a1 := by
    unfold a1
    split
    · exact h
    · split
      · rename_i b hb
        split
        · split
          · exact { h with trip := le_lit rfl }
          · exact h
        · exact h.applyCmd (ok_of_find hco hb)
      · exact h
  clear_value a1
  have h2 : Ok K P N c T X a2 := by
    unfold a2
    split
    · split
      · rename_i b hb
        exact { h1 with rec1 := (ok_of_find hco hb).rec0, trip := le_lit rfl }
      · exact { h1 with trip := le_lit rfl }
    · exact h1
  clear_value a2
  split
  · refine { h2 with here := ?_ }
    dsimp only
    split <;> decide
  · split
    · split
      · split
        · exact { h2 with
            here := le_lit rfl, trip := le_lit rfl, rec1 := recOk_nil K P, plen := Nat.zero_le _
            zero := fun e => by
              obtain ⟨h3, h4, -, h5⟩ := h2.zero e
              exact ⟨h3, h4, rfl, h5⟩ }
        · exact { h2 with here := le_lit rfl }
      · exact { h2 with here := le_lit rfl }
    · exact h2

theorem Ok.settler (h : Ok K P N c T X o) (hr : o.role ≠ .neu)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (settler o co r).1 := by
  unfold SyncLinearDesign.settler
  extract_lets x
  have h1 : Ok K P N c T X x.1 := by
    unfold x
    split
    · exact h.settlerTwo hco r
    · exact h.settlerOne hr hco r
  split
  · exact { h1 with }
  · exact h1

/-! ## Probing, and unsettled robots -/

theorem look_le (o : Reg) (co : List Reg) : look o co ≤ 3 := by
  unfold look
  induction co with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    refine max_le ?_ ih
    dsimp only
    split
    · exact le_lit rfl
    · split
      · split <;> exact le_lit rfl
      · exact le_lit rfl

theorem Ok.prober (h : Ok K P N c T X o) (hp : o.probe = 2) (r : ℕ) :
    Ok K P N c T X (prober o co r).1 := by
  have hz : o.probe ≠ 0 := by omega
  unfold SyncLinearDesign.prober
  split
  · exact { h with res := look_le o co }
  · split
    · exact { h with res := max_le h.res (look_le o co) }
    · split
      · exact { h with
          probe := le_lit rfl
          zero := fun e => absurd (h.zero e).2.2.2.2.2.2.2.2.2.1 hz
          claimL := fun e e' => absurd (h.claimL e e').2 hz
          offP := fun e _ => h.offP e (Or.inl hz)
          restU := fun e => absurd (h.restU e).1 hz }
      · exact h

/-- Leaving for a port, by a robot that may probe now. -/
theorem Ok.startProbe {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c T X a) (hr : a.role ≠ .neu)
    (hd : deg ≤ P) (hrv : ∀ p, rv p ≤ P) (hg : G0 N ≤ c)
    (hl : a.role = .lead → a.claim = 0 ∧ a.off ≤ P) (p : ℕ) :
    Ok K P N c T X (startProbe deg rv a p).1 := by
  unfold SyncLinearDesign.startProbe
  split
  · rename_i hp
    exact { h with
      res := Nat.zero_le _, probe := le_lit rfl, resp := leO_some (hp.le.trans hd)
      retp := leO_some (hrv p)
      zero := fun e => absurd e hr
      claimL := fun e e' => absurd (hl e).1 e'
      offP := fun e _ => (hl e).2
      restU := fun e => absurd e (not_lt.2 hg) }
  · exact { h with
      res := Nat.zero_le _, probe := le_lit rfl, resp := leO_none P
      zero := fun e => absurd e hr
      claimL := fun e e' => absurd (hl e).1 e'
      offP := fun e _ => (hl e).2
      restU := fun e => absurd e (not_lt.2 hg) }

/-- A robot that does not lead changes its claim. -/
theorem Ok.claim_of_free (h : Ok K P N c T X a) (hr : a.role = .free) {x : ℕ} (hx : x ≤ 4)
    (hg : x ≠ 0 → G0 N ≤ c) : Ok K P N c T X { a with claim := x } :=
  { h with
    claim := hx
    zero := fun e => by rw [show a.role = .neu from e] at hr; cases hr
    claimL := fun e => by rw [show a.role = .lead from e] at hr; cases hr
    offP := fun e => by rw [show a.role = .lead from e] at hr; cases hr
    restU := fun e => ⟨(h.restU e).1, by
      by_contra h0
      exact absurd e (not_lt.2 (hg h0)), (h.restU e).2.2⟩ }

theorem Ok.follow {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c T X o) (hr : o.role = .free)
    (hb : Ok K P N c T X b) (hco : ∀ b ∈ co, Ok K P N c T X b)
    (hd : deg ≤ P) (hrv : ∀ p, rv p ≤ P) (r : ℕ) :
    Ok K P N c T X (follow deg rv o b co r).1 := by
  have hn : ∀ {x : Reg}, x.role = .free → x.role ≠ .neu := fun e e' => by rw [e] at e'; cases e'
  unfold SyncLinearDesign.follow
  extract_lets takes o'
  split
  · exact h.becomeSet (hn hr) (recOk_nil K P) hb.a1 hb.a2
  · have h1 : Ok K P N c T X o' ∧ o'.role = .free := by
      unfold o'
      split
      · exact ⟨h.claim_of_free hr (Nat.zero_le _) (fun e => absurd rfl e), hr⟩
      · exact ⟨h, hr⟩
    clear_value o'
    obtain ⟨h1, hr1⟩ := h1
    split
    · rename_i x hx
      have hx' : Ok K P N c T X x := by
        split at hx
        · exact ok_of_find hco hx
        · cases hx
      exact h1.becomeSet (hn hr1) hx'.rec1 hx'.rec1.par hx'.rec1.sib
    · split
      · split
        · rename_i h2
          have hg : G0 N ≤ c := by
            by_contra h3
            have h4 := (hb.restU (not_le.1 h3)).1
            rw [h4] at h2
            cases h2
          exact h1.startProbe (hn hr1) hd hrv hg (fun e => by rw [hr1] at e; cases e) _
        · split
          · rename_i h2
            have hg : G0 N ≤ c := by
              by_contra h3
              have h4 := (hb.restU (not_le.1 h3)).2.1
              rw [h4] at h2
              cases h2
            split
            · exact h1.claim_of_free hr1 (le_lit rfl) (fun _ => hg)
            · exact h1
          · split
            · exact h1.claim_of_free hr1 (Nat.zero_le _) (fun e => absurd rfl e)
            · exact h1
      · exact h1

theorem Ok.freeStep {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c T X o) (hr : o.role = .free)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (hd : deg ≤ P) (hrv : ∀ p, rv p ≤ P)
    (r : ℕ) : Ok K P N c T X (freeStep deg rv o co r).1 := by
  have hn : o.role ≠ .neu := fun e' => by rw [hr] at e'; cases e'
  unfold SyncLinearDesign.freeStep
  split
  · split
    · dsimp only
      split
      · exact { h with plen := Nat.zero_le _, zero := fun e => absurd e hn }
      · exact h
    · exact h
  · split
    · rename_i hp
      exact h.prober (by simpa using hp) r
    · split
      · rename_i b hb
        obtain ⟨hb1, hb2⟩ : Ok K P N c T X b ∧ b.walk = true := by
          split at hb
          · refine ⟨ok_of_find hco hb, ?_⟩
            have h2 := List.find?_some hb
            simp only [Bool.and_eq_true] at h2
            exact h2.1.1
          · cases hb
        have hu := hb1.walkU hb2
        obtain ⟨hu1, hu2, -⟩ := h.restU hu
        dsimp only
        split
        · exact { h with lab := hb1.lab }
        · have h3 := hb1.cs
          have h4 := hb1.cf
          exact { h with
            lab := hb1.lab, s := by dsimp only; omega, t := h3
            cfT := nofun
            clkN := fun _ => h.clkN hn, clkT := fun _ => h.clkT hn
            zero := nofun
            offL := fun e => absurd rfl e
            claimL := fun _ e => absurd hu2 e
            offP := fun _ e => by rcases e with e | e; exacts [absurd hu1 e, absurd hu2 e]
            walkN := fun _ => nofun
            restU := fun _ => ⟨hu1, hu2, fun _ => rfl⟩ }
      · split
        · exact h
        · rename_i b hb
          have hb1 := ok_of_find hco hb
          split
          · exact { h with lab := hb1.lab }
          · exact h.follow hr hb1 hco hd hrv r

/-! ## Phase U: the walker -/

theorem Ok.selfCmd (h : Ok K P N c T X a) : Ok K P N c T X (selfCmd a) := by
  unfold SyncLinearDesign.selfCmd
  split
  · extract_lets b
    have h1 : Ok K P N c T X b := h.applyCmd h
    clear_value b
    split
    · exact h1
    · exact { h1 with }
  · exact h

theorem selfCmd_role (h : a.role = .stl) : (selfCmd a).role = .stl ∨ (selfCmd a).role = .neu := by
  unfold selfCmd
  split
  · extract_lets b
    have h1 := applyCmd_role a a
    rw [h] at h1
    split <;> exact h1
  · exact Or.inl h

theorem recOk_sibOf {R : NodeRec} (hR : RecOk K P R) (p : Option ℕ) : LeO P (sibOf R p) := by
  unfold sibOf
  split
  · exact hR.sib
  · split
    · exact hR.lsib
    · exact leO_none P

theorem recOk_wrap {R : NodeRec} (hR : RecOk K P R) (z : Bool) : LeO P (wrapEdge R z) := by
  unfold wrapEdge
  split
  · exact leO_none P
  · exact leO_or hR.kid (leO_or hR.par hR.link)

theorem recOk_afterPar {R : NodeRec} (hR : RecOk K P R) (z : Bool) : LeO P (afterPar R z) :=
  leO_or hR.link (recOk_wrap hR z)

theorem Ok.nextEdge (h : Ok K P N c T X o) {R : NodeRec} (hR : RecOk K P R) (q : Option ℕ) :
    LeO P (nextEdge o R q) := by
  have key : ∀ e : Option ℕ, LeO P (if e == R.par then afterPar R (o.dep == 0)
      else if e == R.link then wrapEdge R (o.dep == 0)
      else o.nx.or (afterKids R (o.dep == 0))) := by
    intro e
    split
    · exact recOk_afterPar hR _
    · split
      · exact recOk_wrap hR _
      · exact leO_or h.nx (leO_or hR.par (recOk_afterPar hR _))
  unfold SyncLinearDesign.nextEdge
  extract_lets root after d
  have h1 : LeO P d := by
    unfold d
    split
    · split
      · exact hR.kid
      · exact key q
    · exact key o.fr
  split
  · exact leO_none P
  · exact h1

/-- A walker changes its mode. -/
theorem restU_stl {x : Reg} (h : Ok K P N c T X x) (hr : x.role = .stl ∨ x.role = .neu) (m : Mode) :
    c < G0 N → x.probe = 0 ∧ x.claim = 0 ∧ (x.role = .lead → m = .idle) := fun e =>
  ⟨(h.restU e).1, (h.restU e).2.1, fun e' => by
    rcases hr with h1 | h1 <;> rw [h1] at e' <;> cases e'⟩

theorem Ok.walkT1 {rv : ℕ → ℕ} {nf : ℕ} (h : Ok K P N c c (2 * N) o) (hr : o.role = .stl)
    (hm : o.mode = .t1) {R : NodeRec} (hR : RecOk K P R) (hrv : ∀ p, rv p ≤ P) (hnf : nf ≤ K) :
    Ok K P N c (c + 1) (2 * N) (walkT1 rv o R nf) := by
  have hn : o.role ≠ .neu := fun e' => by rw [hr] at e'; cases e'
  have hN := h.clkN hn
  have hcf := h.cfT hm
  have hcs := h.cs
  unfold SyncLinearDesign.walkT1
  extract_lets a a1 q a2
  have h1 : Ok K P N c (c + 1) (2 * N + K) a ∧ a.role = .stl := by
    unfold a
    split
    · exact ⟨{ h.mono (Nat.le_succ c) (Nat.le_add_right _ K) with
        cs := Nat.succ_le_succ hcs, cf := Nat.add_le_add hcf hnf
        cfT := fun _ => Nat.add_le_add hcf hnf
        cfZ := nofun, zero := fun e => absurd e hn }, hr⟩
    · exact ⟨h.mono (Nat.le_succ c) (Nat.le_add_right _ K), hr⟩
  split
  · have h2 : Ok K P N c (c + 1) (2 * N + K) a1 := (h1.1.issue _ h.q h.pf (leO_none P)).selfCmd
    have h3 : a1.role = .stl ∨ a1.role = .neu := selfCmd_role h1.2
    clear_value a1
    split
    · exact { h2 with cfT := nofun, walkU := nofun, walkN := nofun, restU := restU_stl h2 h3 _ }
    · exact { h2 with
        cfT := nofun, mv := h.q, dmv := le_lit rfl, restU := restU_stl h2 h3 _ }
  · rename_i hlt
    have h1' : Ok K P N c (c + 1) (2 * N) a := by
      refine { h1.1 with cfT := fun _ => ?_ }
      by_cases hd : o.down = true
      · simp only [hd, Bool.true_and, decide_eq_true_eq, not_le, hN] at hlt
        omega
      · have : a = o := by unfold a; exact ite_eq_right hd
        rw [this]; exact hcf
    have hq : LeO P q := by
      unfold q
      split
      · exact h.q
      · exact hR.par2
    split
    · have h2 : Ok K P N c (c + 1) (2 * N) a2 := by
        unfold a2
        refine Ok.selfCmd ?_
        split
        · exact h1'.issue _ h.q h.pf (leO_none P)
        · exact h1'
      have h3 : a2.role = .stl ∨ a2.role = .neu := by
        unfold a2
        refine selfCmd_role ?_
        split <;> exact h1.2
      clear_value a2
      split
      · exact { h2 with cfT := nofun, q := leO_none P, restU := restU_stl h2 h3 _ }
      · exact { h2 with
          nx := recOk_sibOf hR _, fr := leO_map hrv q, mv := hq, dmv := le_lit rfl }
    · rename_i p hp
      have hp' : LeO P (some p) := hp ▸ h.nextEdge hR q
      have h2 : Ok K P N c (c + 1) (2 * N) (SyncLinearDesign.selfCmd
          (if o.down then SyncLinearDesign.issue a .enter o.q o.pf (some p)
            else SyncLinearDesign.issue a .f2 (some p) none none)) := by
        refine Ok.selfCmd ?_
        split
        · exact h1'.issue _ h.q h.pf hp'
        · exact h1'.issue _ hp' (leO_none P) (leO_none P)
      refine { h2 with
        pf := ?_, q := leO_some (hrv p), mv := hp', dmv := le_lit rfl, nx := recOk_sibOf hR _ }
      dsimp only
      split
      · exact leO_none P
      · exact hR.kid2

theorem Ok.walkT2 (h : Ok K P N c T X o) (hr : o.role = .stl) (hP : 1 ≤ P)
    {R : NodeRec} (hR : RecOk K P R) : Ok K P N c T X (walkT2 o R) := by
  unfold SyncLinearDesign.walkT2
  split
  · rename_i p hp
    have hp' : LeO P (some p) := by
      rw [← hp]
      split
      · exact hR.kid2
      · exact h.nx
    exact { h with mv := hp', dmv := le_lit rfl }
  · extract_lets m a b
    have h1 : Ok K P N c T X a := { h with nx := hR.sib2 }
    have hr1 : a.role = .stl := hr
    clear_value a
    split
    · have h2 : Ok K P N c T X b :=
        (h1.issue m (leO_some hP) (leO_none P) (leO_none P)).selfCmd
      have h3 : b.role = .stl ∨ b.role = .neu := selfCmd_role hr1
      clear_value b
      split
      · exact h2
      · exact { h2 with cfT := nofun, mv := leO_none P, restU := restU_stl h2 h3 _ }
    · exact { h1.issue m (leO_none P) (leO_none P) (leO_none P) with
        mv := hR.par2, dmv := le_lit rfl }

theorem newDep_le (o : Reg) : newDep o ≤ o.dep + 1 := by
  unfold newDep
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem Ok.walker {rv : ℕ → ℕ} (h : Ok K P N c c (2 * N) o) (hr : o.role = .stl)
    (hco : ∀ b ∈ co, Ok K P N c c (2 * N) b) (hlen : co.length ≤ K) (hrv : ∀ p, rv p ≤ P)
    (hP : 1 ≤ P) (r : ℕ) : Ok K P N c (c + 1) (2 * N) (walker rv o co r).1 := by
  have hn : o.role ≠ .neu := fun e' => by rw [hr] at e'; cases e'
  have hs : Ok K P N c (c + 1) (2 * N) o := h.mono (Nat.le_succ c) le_rfl
  unfold SyncLinearDesign.walker
  split
  · split
    · exact hs
    · rename_i R hR
      have hR' : RecOk K P R := by
        split at hR
        · exact Option.some.inj hR ▸ h.rec0
        · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hR
          exact (ok_of_find hco hb).rec0
      dsimp only
      split
      · rename_i hm
        exact h.walkT1 hr hm hR' hrv ((List.length_filter_le _ _).trans hlen)
      · split
        · exact { hs with
            cfT := nofun, walkU := nofun, walkN := nofun, mv := leO_none P
            restU := restU_stl hs (Or.inl hr) _ }
        · exact { hs with mv := hR'.par2, dmv := le_lit rfl }
      · exact hs.walkT2 hr hP hR'
      · exact hs.becomeSet hn h.rec0 h.rec0.par h.rec0.sib
      · exact hs
  · split
    · exact { hs with
        dep := (newDep_le o).trans (Nat.succ_le_succ h.dep), mv := leO_none P
        dmv := Nat.zero_le _, zero := fun e => absurd e hn }
    · exact hs

/-! ## Phases G and L: the leader -/

theorem ok_of_rd (hco : ∀ b ∈ co, Ok K P N c T X b) {r : ℕ} (h : rd a co r = some b) :
    Ok K P N c T X b := by
  unfold rd at h
  split at h
  · exact ok_of_find hco h
  · cases h

theorem lead_ne {x : Reg} (h : x.role = .lead) : x.role ≠ .neu := fun e => by
  rw [h] at e; cases e

/-- After phase U the clause `restU` says nothing. -/
theorem restU_of_le {Q : Prop} (hg : G0 N ≤ c) : c < G0 N → Q := fun e => absurd e (not_lt.2 hg)

/-- A leader that does nothing with a node or a port changes its mode. -/
theorem Ok.setMode (h : Ok K P N c T X a) (hg : G0 N ≤ c) {m : Mode} (hm : m ≠ .t1) :
    Ok K P N c T X { a with mode := m } :=
  { h with cfT := fun e => absurd e hm, restU := restU_of_le hg }

theorem Ok.startTour (h : Ok K P N c T X a) (hg : G0 N ≤ c) {m : Mode} (hm : m ≠ .t1) :
    Ok K P N c T X (startTour a m) :=
  { h with cfT := fun e => absurd e hm, nx := leO_none P, restU := restU_of_le hg }

theorem Ok.goUp (h : Ok K P N c T X a) {R : NodeRec} (hR : RecOk K P R) :
    Ok K P N c T X (goUp a R) :=
  { h with nx := hR.sib, mv := hR.par, dmv := le_lit rfl }

theorem Ok.goDown (h : Ok K P N c T X a) {p : ℕ} (hp : LeO P (some p)) :
    Ok K P N c T X (goDown a p) :=
  { h with mv := hp, dmv := le_lit rfl }

theorem Ok.tourStep (h : Ok K P N c T X a) {R : NodeRec} (hR : RecOk K P R)
    (hb : tourStep a R = some b) : Ok K P N c T X b := by
  unfold SyncLinearDesign.tourStep at hb
  split at hb
  · rename_i p hp
    rw [← Option.some.inj hb]
    refine h.goDown ?_
    rw [← hp]
    split
    · exact hR.kid
    · exact h.nx
  · split at hb
    · cases hb
    · rw [← Option.some.inj hb]
      exact h.goUp hR

theorem Ok.event (h : Ok K P N c T X a) (hg : G0 N ≤ c) (hc : a.claim = 0) (e : Ev) :
    Ok K P N c T X (event a e) := by
  unfold SyncLinearDesign.event
  split
  · exact { h with
      scan := Nat.zero_le _, cfT := nofun, nx := leO_none P, restU := restU_of_le hg
      claimL := fun _ e => absurd hc e }
  · exact { h with
      scan := Nat.zero_le _, cfT := nofun, restU := restU_of_le hg
      claimL := fun _ e => absurd hc e }

theorem Ok.endCover (h : Ok K P N c T X a) (hg : G0 N ≤ c) (hr : a.role = .lead) :
    Ok K P N c T X (endCover a) := by
  have ht := h.t
  exact { h with
    cfT := nofun, nx := leO_none P, restU := restU_of_le hg
    added := Nat.zero_le _
    quota := by change (a.t + 3) / 4 ≤ T + 3; omega
    probe := Nat.zero_le _, scan := Nat.zero_le _, claim := Nat.zero_le _
    zero := fun e => absurd e (lead_ne hr)
    claimL := fun _ e => absurd rfl e
    offP := fun _ e => by rcases e with e | e <;> exact absurd rfl e }

theorem Ok.claimAway (h : Ok K P N c T X a) (hg : G0 N ≤ c) (hr : a.role = .lead)
    (hcl : a.claim = 3) (r : ℕ) : Ok K P N c T X (claimAway a co r) := by
  have hn := lead_ne hr
  have h0 : a.claim ≠ 0 := by omega
  have h1 := h.claimL hr h0
  have h2 := h.offP hr (Or.inr h0)
  unfold SyncLinearDesign.claimAway
  extract_lets ok neutral
  have h3 : ok ≤ 3 := by
    unfold ok
    split
    · exact le_rfl
    · exact h.ok
  clear_value ok
  split
  · split
    · exact { h with
        ok := Nat.zero_le _, claim := le_lit rfl, mv := h.retp
        zero := fun e => absurd e hn, claimL := fun _ _ => h1, offP := fun _ _ => h2
        restU := restU_of_le hg }
    · split
      · exact h.becomeSet hn (recOk_nil K P) h.retp h.vf
      · exact { h.issue .take h.retp h.vf (leO_none P) with
          ok := by dsimp only; split <;> exact le_lit rfl
          claim := le_lit rfl, mv := h.retp
          zero := fun e => absurd e hn, claimL := fun _ _ => h1, offP := fun _ _ => h2
          restU := restU_of_le hg }
  · exact { h with ok := h3 }

theorem Ok.claimBack (h : Ok K P N c c X a) (hg : G0 N ≤ c) (hr : a.role = .lead)
    (hcl : a.claim = 4) : Ok K P N c (c + 1) X (claimBack a) := by
  have hn := lead_ne hr
  have h0 : a.claim ≠ 0 := by omega
  have h2 := h.offP hr (Or.inr h0)
  have hs := h.s
  unfold SyncLinearDesign.claimBack
  split
  · refine Ok.event ?_ hg rfl _
    refine Ok.issue ?_ _ h.vf h.clp (leO_none P)
    exact { h.mono (Nat.le_succ c) le_rfl with
      claim := Nat.zero_le _, zero := fun e => absurd e hn
      claimL := fun _ e => absurd rfl e, offP := fun _ _ => h2, restU := restU_of_le hg }
  · extract_lets b
    have h3 : Ok K P N c (c + 1) X b :=
      { h.mono (Nat.le_succ c) le_rfl with
        claim := Nat.zero_le _, vf := h.clp, t := Nat.succ_le_succ h.t
        added := Nat.succ_le_succ h.added
        s := by unfold b; dsimp only; split <;> omega
        ok := Nat.zero_le _
        zero := fun e => absurd e hn
        claimL := fun _ e => absurd rfl e, offP := fun _ _ => h2, restU := restU_of_le hg }
    have h4 : b.claim = 0 := rfl
    have h5 : b.role = .lead := hr
    have h6 : b.off ≤ P := h2
    clear_value b
    split
    · exact h3.event hg h4 _
    · split
      · exact h3.event hg h4 _
      · split
        · exact h3.event hg h4 _
        · exact { h3 with
            probe := le_lit rfl, zero := fun e => absurd e (lead_ne h5)
            claimL := fun _ e => absurd h4 e, offP := fun _ _ => h6, restU := restU_of_le hg }

theorem Ok.coverStep (h : Ok K P N c T X a) (hg : G0 N ≤ c) (hr : a.role = .lead)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (coverStep a co r) := by
  have hn := lead_ne hr
  unfold SyncLinearDesign.coverStep
  split
  · split
    · extract_lets b
      have h1 : Ok K P N c T X b := { h with }
      have hr1 : b.role = .lead := hr
      clear_value b
      have h2 : Ok K P N c T X (if a.lk == 1 then { b with mv := a.ln, dmv := 1, down := true }
          else if a.lk == 2 then { b with mv := a.ln, dmv := 2, down := false }
          else SyncLinearDesign.endCover b) := by
        split
        · exact { h1 with mv := h.ln, dmv := le_lit rfl }
        · split
          · exact { h1 with mv := h.ln, dmv := le_lit rfl }
          · exact h1.endCover hg hr1
      exact { h2 with lk := Nat.zero_le _, ln := leO_none P }
    · exact h
  · split
    · exact h
    · rename_i x hx
      have hR := (ok_of_rd hco hx).recHere
      extract_lets R a' nxt emit _ b b'
      have hR' : RecOk K P R := hR
      clear_value R
      have h1 : Ok K P N c T X a' := { h with }
      have hr1 : a'.role = .lead := hr
      clear_value a'
      have h2 : LeO P nxt := by
        unfold nxt
        split
        · exact hR'.kid
        · exact h1.nx
      clear_value nxt emit
      split
      · have h3 : Ok K P N c T X b :=
          { h1.issue .pair (leO_none P) (leO_none P) (leO_none P) with
            o0 := h1.backAt _, o1 := h1.backAt _, o2 := h1.backAt _
            b0 := h1.o0, b1 := h1.o1, b2 := h1.o2 }
        clear_value b
        split
        · exact { h3 with lk := le_lit rfl, ln := h2 }
        · split
          · exact { h3 with lk := Nat.zero_le _ }
          · exact { h3 with lk := le_lit rfl, ln := hR'.par, nx := hR'.sib }
      · have h3 : Ok K P N c T X b' ∧ b'.role = .lead := by
          unfold b'
          split
          · exact ⟨{ h1 with
              plen := Nat.zero_le _, zero := fun e => absurd e (lead_ne hr1) }, hr1⟩
          · exact ⟨h1, hr1⟩
        clear_value b'
        split
        · rename_i y hy
          exact h3.1.tourStep hR' hy
        · exact h3.1.endCover hg h3.2

theorem nfree_le (o : Reg) (co : List Reg) : nfree o co ≤ co.length := List.length_filter_le _ _

theorem Ok.expandDecide {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c T X a) (hg : G0 N ≤ c)
    (hr : a.role = .lead) (hp : a.probe = 3) (hco : ∀ b ∈ co, Ok K P N c T X b)
    (hlen : co.length + 1 ≤ K) (hd : deg ≤ P) (hrv : ∀ p, rv p ≤ P) :
    Ok K P N c T X (expandDecide deg rv a co) ∧ (expandDecide deg rv a co).role = .lead := by
  have hn := lead_ne hr
  have h0 : a.probe ≠ 0 := by omega
  have h1 : a.claim = 0 := by
    by_contra h2
    exact h0 (h.claimL hr h2).2
  have h2 := h.offP hr (Or.inl h0)
  have h3 := nfree_le a co
  unfold SyncLinearDesign.expandDecide
  extract_lets seen off
  have hseen : ∀ b ∈ seen, Ok K P N c T X b := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h
    · exact hco b (List.mem_filter.1 hb).1
  clear_value seen
  have hres : ∀ q : Reg → Bool, LeO P (minO ((seen.filter q).filterMap (·.resp))) := by
    intro q
    refine leO_minO _ fun x hx => ?_
    obtain ⟨b, hb, hx⟩ := List.mem_filterMap.1 hx
    exact (hseen b (List.mem_filter.1 hb).1).resp x hx
  have hoff : off ≤ P + K := by unfold off; omega
  clear_value off
  split
  · rename_i p hp'
    have h4 : LeO P (some p) := hp' ▸ hres _
    exact ⟨{ h.issue .door h.vf h4 (leO_none P) with
      probe := Nat.zero_le _, scan := le_lit rfl
      zero := fun e => absurd e hn, claimL := fun _ e => absurd h1 e
      offP := fun _ _ => h2, restU := restU_of_le hg }, hr⟩
  · split
    · rename_i p hp'
      have h4 : LeO P (some p) := hp' ▸ hres _
      exact ⟨{ h.issue .setf h4 (leO_none P) (leO_none P) with
        probe := Nat.zero_le _, claim := le_lit rfl, clp := h4, retp := leO_some (hrv p)
        mv := h4, scan := le_lit rfl
        zero := fun e => absurd e hn, claimL := fun _ _ => ⟨rfl, rfl⟩
        offP := fun _ _ => h2, restU := restU_of_le hg }, hr⟩
    · split
      · rename_i h5
        exact ⟨{ h with
          probe := le_lit rfl, off := hoff
          zero := fun e => absurd e hn, claimL := fun _ e => absurd h1 e
          offL := fun e => absurd hr e
          offP := fun _ _ => h5.le.trans hd, restU := restU_of_le hg }, hr⟩
      · exact ⟨{ h with
          probe := Nat.zero_le _, off := hoff, scan := le_lit rfl
          zero := fun e => absurd e hn, claimL := fun _ e => absurd h1 e
          offL := fun e => absurd hr e
          offP := fun _ e => by
            rcases e with e | e
            · exact absurd rfl e
            · exact absurd h1 e
          restU := restU_of_le hg }, hr⟩

theorem Ok.expandStep {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c T X a) (hg : G0 N ≤ c)
    (hr : a.role = .lead) (hco : ∀ b ∈ co, Ok K P N c T X b)
    (hlen : co.length + 1 ≤ K) (hd : deg ≤ P) (hrv : ∀ p, rv p ≤ P) (r : ℕ) :
    Ok K P N c T X (expandStep deg rv a co r) := by
  unfold SyncLinearDesign.expandStep
  split
  · exact h
  · extract_lets a'
    have h1 : Ok K P N c T X a' ∧ a'.role = .lead := by
      unfold a'
      split
      · rename_i hp
        exact h.expandDecide hg hr (by simpa using hp) hco hlen hd hrv
      · exact ⟨h, hr⟩
    clear_value a'
    obtain ⟨h1, hr1⟩ := h1
    split
    · exact h1
    · rename_i hs
      have hc : a'.claim = 0 := by
        by_contra h2
        exact hs (by simp [(h1.claimL hr1 h2).1])
      split
      · exact h1
      · split
        · exact h1
        · rename_i a2 a3 _ _ x hx
          have hR := (ok_of_rd hco hx).recHere
          extract_lets R
          have hR' : RecOk K P R := hR
          clear_value R
          have h2 : Ok K P N c T X a2 := { h1 with }
          have hr2 : a2.role = .lead := hr1
          have hc2 : a2.claim = 0 := hc
          have h3 : Ok K P N c T X a3 :=
            { h2 with scan := Nat.zero_le _, claimL := fun _ e => absurd hc2 e }
          clear_value a2
          split
          · exact h2.event hg hc2 _
          · split
            · split
              · rename_i p hp
                exact h3.goDown (hp ▸ h3.vf)
              · split
                · exact h3
                · exact h3.goUp hR'
            · split
              · exact { h2 with
                  off := Nat.zero_le _, vf := hR'.kid, probe := le_lit rfl
                  zero := fun e => absurd e (lead_ne hr2), claimL := fun _ e => absurd hc2 e
                  offL := fun _ => rfl, offP := fun _ _ => Nat.zero_le _
                  restU := restU_of_le hg }
              · split
                · rename_i p hp
                  exact h2.goDown (hp ▸ h2.nx)
                · split
                  · exact h2
                  · exact h2.goUp hR'

theorem Ok.uncoverStep (h : Ok K P N c T X a) (hg : G0 N ≤ c) (hr : a.role = .lead)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (uncoverStep a co r) := by
  unfold SyncLinearDesign.uncoverStep
  split
  · exact h
  · rename_i x hx
    have hR := (ok_of_rd hco hx).recHere
    extract_lets R a1 _ a2
    have hR' : RecOk K P R := hR
    clear_value R
    have h1 : Ok K P N c T X a1 := { h with }
    have hr1 : a1.role = .lead := hr
    clear_value a1
    split
    · exact { h1.becomeSet (lead_ne hr1) hR' hR'.par hR'.sib with }
    · have h2 : Ok K P N c T X a2 ∧ a2.role = .lead := by
        unfold a2
        split
        · exact ⟨h1.issue _ (leO_none P) (leO_none P) (leO_none P), hr1⟩
        · exact ⟨h1, hr1⟩
      clear_value a2
      obtain ⟨h2, hr2⟩ := h2
      split
      · rename_i y hy
        exact h2.tourStep hR' hy
      · split
        · exact { h2.startTour hg (m := .cover) nofun with
            plen := Nat.zero_le _, zero := fun e => absurd e (lead_ne hr2) }
        · exact h2.setMode hg nofun

/-- Go to the parent, without the pointer to the sibling. -/
theorem Ok.goPar (h : Ok K P N c T X a) {x : Option ℕ} (hx : LeO P x) :
    Ok K P N c T X { a with got := true, mv := x, dmv := 2 } :=
  { h with mv := hx, dmv := le_lit rfl }

theorem Ok.retStep (h : Ok K P N c T X a) (hg : G0 N ≤ c) (hr : a.role = .lead)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (retStep a co r) := by
  unfold SyncLinearDesign.retStep
  split
  · exact Ok.uncoverStep (a := { SyncLinearDesign.startTour a .uncover with got := false })
      { h.startTour hg (m := .uncover) nofun with } hg hr hco r
  · split
    · exact h
    · rename_i x hx
      exact h.goPar (ok_of_rd hco hx).recHere.par

theorem Ok.collectStep (h : Ok K P N c T X a) (hg : G0 N ≤ c)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) : Ok K P N c T X (collectStep a co r) := by
  unfold SyncLinearDesign.collectStep
  split
  · exact h
  · rename_i x hx
    have hR := (ok_of_rd hco hx).recHere
    extract_lets R a1
    have hR' : RecOk K P R := hR
    clear_value R
    have h1 : Ok K P N c T X a1 := by
      refine { h with col := ?_ }
      unfold a1
      dsimp only
      split
      · exact leO_omin h.col hR'.minIn
      · exact h.col
    clear_value a1
    split
    · rename_i y hy
      exact h1.tourStep hR' hy
    · exact h1.startTour hg nofun

theorem Ok.findStep (h : Ok K P N c T X a) (hg : G0 N ≤ c)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (r : ℕ) {m : Mode} (hm : m ≠ .t1) :
    Ok K P N c T X (findStep a co r m) := by
  unfold SyncLinearDesign.findStep
  split
  · exact h
  · rename_i x hx
    have hR := (ok_of_rd hco hx).recHere
    extract_lets R a1
    have hR' : RecOk K P R := hR
    clear_value R
    have h1 : Ok K P N c T X a1 := { h with }
    clear_value a1
    split
    · rename_i p hp
      exact { h1.setMode hg hm with clp := hp ▸ hR'.door }
    · cases h2 : SyncLinearDesign.tourStep a1 R with
      | none => exact h1
      | some y => exact h1.tourStep hR' h2

theorem Ok.linkStep {rv : ℕ → ℕ} (h : Ok K P N c T X a) (hg : G0 N ≤ c)
    (hco : ∀ b ∈ co, Ok K P N c T X b) (hrv : ∀ p, rv p ≤ P) (r : ℕ) :
    Ok K P N c T X (linkStep rv a co r) := by
  unfold SyncLinearDesign.linkStep
  split
  · exact h.findStep hg hco r nofun
  · exact h.findStep hg hco r nofun
  · split
    · exact { h.setMode hg (m := .at1) nofun with retp := leO_map hrv _, mv := h.clp }
    · exact h
  · split
    · rename_i y hy
      have hy' : Ok K P N c T X y := by
        split at hy
        · exact ok_of_find hco hy
        · cases hy
      exact { h.setMode hg (m := .upA) nofun with tgt := hy'.lab, mv := h.retp }
    · exact h
  · split
    · split
      · exact Ok.collectStep (a := { SyncLinearDesign.startTour a .collect with col := none })
          { h.startTour hg (m := .collect) nofun with col := leO_none K } hg hco r
      · exact h
    · split
      · exact h
      · rename_i x hx
        exact h.goPar (ok_of_rd hco hx).recHere.par
  · exact h.collectStep hg hco r
  · split
    · split
      · exact h.setMode hg nofun
      · exact { h.setMode hg (m := .at2) nofun with
          retp := leO_map hrv _, ap := leO_map hrv _, mv := h.clp }
    · exact h
  · split
    · rename_i y hy
      have hy' : Ok K P N c T X y := by
        split at hy
        · exact ok_of_find hco hy
        · cases hy
      refine { h.setMode hg (m := .upB) nofun with ln := ?_, mv := h.retp, lk := le_lit rfl }
      dsimp only
      split
      · rename_i p hp
        rw [← hp]
        refine leO_minO _ fun x hx => ?_
        obtain ⟨b, hb, hx⟩ := List.mem_filterMap.1 hx
        exact (hco b (List.mem_filter.1 hb).1).ap x hx
      · exact hy'.rec0.kid
    · exact h
  · split
    · exact h
    · rename_i x hx
      have hR := (ok_of_rd hco hx).recHere
      extract_lets R a1 _ b
      have hR' : RecOk K P R := hR
      clear_value R
      have h1 : Ok K P N c T X a1 := { h with }
      clear_value a1
      split
      · have h2 : Ok K P N c T X b :=
          { h1.issue .link h1.clp h1.ln (leO_none P) with lk := Nat.zero_le _ }
        clear_value b
        split
        · exact h2
        · exact { h2 with mv := hR'.par, dmv := le_lit rfl }
      · split
        · exact (h1.issue .noroot (leO_none P) (leO_none P) (leO_none P)).setMode hg nofun
        · exact { h1 with mv := hR'.par, dmv := le_lit rfl }
  · exact h

theorem G0_le_L0 (N : ℕ) : G0 N ≤ L0 N := Nat.le_add_right _ _

theorem Ok.leadStart (h : Ok K P N c T X a) (hr : a.role = .lead) :
    Ok K P N c T X (leadStart a) ∧ (leadStart a).role = .lead ∧
      (leadStart a).claim = a.claim := by
  have hn := lead_ne hr
  have hN := h.clkN hn
  have hT := h.clkT hn
  unfold SyncLinearDesign.leadStart
  split
  · rename_i h1
    have hg : G0 N ≤ c := by
      simp only [Bool.and_eq_true, beq_iff_eq, hN, hT] at h1
      exact h1.1.ge
    exact ⟨{ h.startTour hg (m := .cover) nofun with
      dep := Nat.zero_le _, plen := Nat.zero_le _, zero := fun e => absurd e hn }, hr, rfl⟩
  · split
    · rename_i h1
      have hg : G0 N ≤ c := by
        simp only [beq_iff_eq, hN, hT] at h1
        exact h1 ▸ G0_le_L0 N
      split
      · exact ⟨{ h.startTour hg (m := .find1) nofun with
          dep := Nat.zero_le _, zero := fun e => absurd e hn }, hr, rfl⟩
      · exact ⟨{ h with }, hr, rfl⟩
    · exact ⟨h, hr, rfl⟩

/-- Before the end of phase U a leader does nothing but count rounds. -/
theorem leadStart_rest (h : Ok K P N c T X a) (hr : a.role = .lead) (hg : c < G0 N) :
    leadStart a = a := by
  have hn := lead_ne hr
  have hN := h.clkN hn
  have hT := h.clkT hn
  have h1 := G0_le_L0 N
  unfold leadStart
  rw [hN, hT, ite_eq_right (by simp [hg.ne]), ite_eq_right (by simp; omega)]

theorem Ok.leader {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c c X o) (hr : o.role = .lead)
    (hco : ∀ b ∈ co, Ok K P N c c X b) (hlen : co.length + 1 ≤ K) (hd : deg ≤ P)
    (hrv : ∀ p, rv p ≤ P) (r : ℕ) : Ok K P N c (c + 1) X (leader deg rv o co r).1 := by
  have hn := lead_ne hr
  have hs : Ok K P N c (c + 1) X o := h.mono (Nat.le_succ c) le_rfl
  have hco' : ∀ b ∈ co, Ok K P N c (c + 1) X b := fun b hb =>
    (hco b hb).mono (Nat.le_succ c) le_rfl
  unfold SyncLinearDesign.leader
  split
  · rename_i hp
    exact hs.prober (by simpa using hp) r
  · split
    · split
      · rename_i hp
        have hp : o.probe = 1 := by simpa using hp
        have h0 : o.probe ≠ 0 := by omega
        have hg : G0 N ≤ c := by
          by_contra h3
          exact h0 (h.restU (not_le.1 h3)).1
        refine Ok.startProbe (a := { o with cmd := .no, got := false }) { hs with } hn hd hrv hg
          (fun _ => ⟨?_, h.offP hr (Or.inl h0)⟩) _
        by_contra h2
        exact h0 (h.claimL hr h2).2
      · extract_lets a'
        have h1 : Ok K P N c (c + 1) X a' ∧ a'.role = .lead ∧ a'.scan = o.scan ∧
            a'.probe = o.probe ∧ a'.off = o.off ∧ a'.mode = o.mode := by
          unfold a'
          split
          · rename_i p hp
            have hp' : p ≤ P := h.mv p hp
            split
            · refine ⟨?_, ?_⟩
              · split
                · exact { hs with
                    o0 := hp', b0 := hrv p, plen := Nat.succ_le_succ h.plen
                    zero := fun e => absurd e hn }
                · exact { hs with
                    o1 := hp', b1 := hrv p, plen := Nat.succ_le_succ h.plen
                    zero := fun e => absurd e hn }
                · exact { hs with
                    o2 := hp', b2 := hrv p, plen := Nat.succ_le_succ h.plen
                    zero := fun e => absurd e hn }
              · split <;> exact ⟨hr, rfl, rfl, rfl, rfl⟩
            · exact ⟨hs, hr, rfl, rfl, rfl, rfl⟩
          · exact ⟨hs, hr, rfl, rfl, rfl, rfl⟩
        clear_value a'
        obtain ⟨h1, hr1, e1, e2, e3, e4⟩ := h1
        have hc0 : ∀ {x : ℕ}, (if o.claim == 1 then 3 else if o.claim == 2 then 4 else o.claim) = x →
            x ≠ 0 → o.claim ≠ 0 := by
          intro x hx hx0 h2
          rw [h2] at hx
          exact hx0 hx.symm
        exact { h1 with
          dep := (newDep_le o).trans (Nat.succ_le_succ h.dep)
          claim := by
            have := h.claim
            dsimp only
            split
            · exact le_lit rfl
            · split
              · exact le_lit rfl
              · exact this
          mv := leO_none P, dmv := Nat.zero_le _
          zero := fun e => absurd e (lead_ne hr1)
          claimL := fun _ e => by
            have h2 := h.claimL hr (hc0 rfl e)
            exact ⟨e1.trans h2.1, e2.trans h2.2⟩
          offP := fun _ e => by
            change a'.off ≤ P
            rw [e3]
            rcases e with e | e
            · exact h.offP hr (Or.inl fun h2 => e (e2.trans h2))
            · exact h.offP hr (Or.inr (hc0 rfl e))
          restU := fun e => by
            obtain ⟨h2, h3, h4⟩ := h.restU e
            refine ⟨e2.trans h2, ?_, fun _ => e4.trans (h4 hr)⟩
            dsimp only
            rw [h3]
            rfl }
    · extract_lets a'
      obtain ⟨h1, hr1, hc1⟩ : Ok K P N c c X a' ∧ a'.role = .lead ∧ a'.claim = o.claim :=
        h.leadStart hr
      have h2 : Ok K P N c (c + 1) X a' := h1.mono (Nat.le_succ c) le_rfl
      by_cases hg : G0 N ≤ c
      · clear_value a'
        dsimp only
        split
        · rename_i h3
          exact h2.claimAway hg hr1 (by simpa using h3) r
        · split
          · rename_i h3
            split
            · exact h2
            · exact Ok.claimBack (a := { a' with got := true }) { h1 with } hg hr1 (by simpa using h3)
          · split
            · exact h2.coverStep hg hr1 hco' r
            · exact h2.expandStep hg hr1 hco' hlen hd hrv r
            · exact h2.retStep hg hr1 hco' r
            · exact h2.uncoverStep hg hr1 hco' r
            · exact h2.linkStep hg hco' hrv r
      · have h3 : a' = o := leadStart_rest h hr (not_le.1 hg)
        obtain ⟨-, h4, h5⟩ := h.restU (not_le.1 hg)
        rw [h3]
        have h6 := h5 hr
        simp only [h4, h6, SyncLinearDesign.linkStep]
        exact hs

/-! ## The clock and the whole rule -/

/-- Stage size and clock after one round. -/
def next (N c : ℕ) : ℕ × ℕ := if c + 1 = LE N then (2 * N, 0) else (N, c + 1)

theorem Ok.tick (h : Ok K P N c (c + 1) (2 * N) a) (hr : a.role ≠ .neu) :
    Ok K P (next N c).1 (next N c).2 (next N c).2 (2 * (next N c).1) (tick a) := by
  have hN := h.clkN hr
  have hT := h.clkT hr
  have hG : G0 N ≤ L0 N := G0_le_L0 N
  unfold SyncLinearDesign.tick next
  extract_lets b
  have hbN : b.N = N := hN
  have hbT : b.T = c + 1 := congrArg (· + 1) hT
  have hbr : b.role ≠ .neu := hr
  have hb : b = { a with T := a.T + 1 } := rfl
  clear_value b
  rw [hbN, hbT]
  by_cases h1 : c + 1 = LE N
  · simp only [h1, beq_self_eq_true, ite_true]
    unfold newStage
    have hl : b.lab ≤ K := hb ▸ h.lab
    have h0 : RecOk K P b.rec0 := hb ▸ h.rec0
    split
    · exact absurd ‹_› hbr
    · rw [hbN]
      exact ok_stl hl { h0 with
        door := leO_none P, minIn := leO_none K, par2 := leO_none P, kid2 := leO_none P
        sib2 := leO_none P }
    · rw [hbN]; exact ok_free hl
    · rw [hbN]; exact ok_free hl
  · simp only [beq_iff_eq, h1, ite_false, Bool.or_eq_true]
    split
    · unfold SyncLinearDesign.norm
      split
      · exact absurd ‹_› hbr
      · rw [hbN, hbT]; exact ok_stl (hb ▸ h.lab) (hb ▸ h.rec0)
      · rw [hbN, hbT]; exact ok_free (hb ▸ h.lab)
      · rw [hbN, hbT]; exact ok_lead (hb ▸ h.lab) (hb ▸ h.s) (hb ▸ h.t)
    · rename_i h2
      rw [hb]
      exact { h with
        clkT := fun _ => congrArg (· + 1) hT
        zero := fun e => absurd e hr
        walkU := fun e => by have := h.walkU e; omega
        restU := fun e => h.restU (by omega) }

/-- **One Compute keeps the invariant.**  The own register and those of the co-located robots satisfy
it with the common stage size `N` and clock `c`; then the new register does, with the next ones. -/
theorem Ok.core {deg : ℕ} {rv : ℕ → ℕ} (h : Ok K P N c c (2 * N) o)
    (hco : ∀ b ∈ co, Ok K P N c c (2 * N) b) (hlen : co.length + 1 ≤ K) (hd : deg ≤ P)
    (hP : 1 ≤ P) (hrv : ∀ p, rv p ≤ P) :
    Ok K P (next N c).1 (next N c).2 (next N c).2 (2 * (next N c).1) (core deg rv o co).1 := by
  unfold SyncLinearDesign.core
  rw [ite_eq_right (by simp [h.fresh])]
  split
  · rename_i hr
    have hr : o.role = .neu := by simpa using hr
    unfold SyncLinearDesign.neutralStep
    dsimp only
    split
    · exact h.neutral hr _ _ _ _
    · rename_i b hb
      have hb1 := ok_of_find hco hb
      have hb2 : b.role = .lead := by
        have := List.find?_some hb
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
      refine Ok.tick ?_ nofun
      unfold SyncLinearDesign.becomeSet
      dsimp only
      rw [hb1.clkN (lead_ne hb2), hb1.clkT (lead_ne hb2)]
      exact ok_stl hb1.lab { recOk_nil K P with par := hb1.a1, sib := hb1.a2 }
  · rename_i hr
    have hr : o.role ≠ .neu := by simpa using hr
    have hco' : ∀ b ∈ co, Ok K P N c (c + 1) (2 * N) b := fun b hb =>
      (hco b hb).mono (Nat.le_succ c) le_rfl
    extract_lets r o' x
    have h1 : Ok K P N c c (2 * N) o' ∧ o'.role = o.role := by
      unfold o'
      split
      · rename_i h2
        simp only [Bool.and_eq_true, beq_iff_eq, h.clkT hr] at h2
        have h3 : c = 0 := h2.1.1
        have h4 : c < G0 N := by unfold G0; omega
        exact ⟨{ h with
          cfT := fun _ => by change o.cf ≤ _; rw [h.cfZ h3]; exact Nat.zero_le _
          walkU := fun _ => h4, walkN := fun _ => hr
          restU := fun e => ⟨(h.restU e).1, (h.restU e).2.1, fun e' => by
            have e' : o.role = .lead := e'
            rw [h2.1.2] at e'; cases e'⟩ }, rfl⟩
      · exact ⟨h, rfl⟩
    clear_value o'
    obtain ⟨h1, hr1⟩ := h1
    have hr2 : o'.role ≠ .neu := hr1 ▸ hr
    have hs : Ok K P N c (c + 1) (2 * N) o' := h1.mono (Nat.le_succ c) le_rfl
    have h2 : Ok K P N c (c + 1) (2 * N) x.1 := by
      unfold x
      split
      · rename_i h3; exact h1.leader h3 hco hlen hd hrv r
      · rename_i h3; exact hs.freeStep h3 hco' hd hrv r
      · rename_i h3 h4
        split
        · refine h1.walker ?_ hco (by omega) hrv hP r
          cases h5 : o'.role
          · exact absurd h5 hr2
          · rfl
          · exact absurd h5 h4
          · exact absurd h5 h3
        · exact hs.settler hr2 hco' r
    clear_value x
    split
    · rename_i h3
      exact h2.neutral (by simpa using h3) _ _ _ _
    · rename_i h3
      exact h2.tick (by simpa using h3)

/-! ## The bound for one register -/

theorem o2n_le {B : ℕ} {x : Option ℕ} (h : LeO B x) : o2n x ≤ B + 1 := by
  cases x with
  | none => exact Nat.zero_le _
  | some a => exact Nat.succ_le_succ (h a rfl)

theorem b2n_le (z : Bool) : b2n z ≤ 1 := by cases z <;> decide

theorem role_code_le (z : Role) : z.code ≤ 3 := by cases z <;> decide

theorem mode_code_le (z : Mode) : z.code ≤ 17 := by cases z <;> decide

theorem cmd_code_le (z : Cmd) : z.code ≤ 11 := by cases z <;> decide

theorem ev_code_le (z : Ev) : z.code ≤ 4 := by cases z <;> decide

/-- **Every field but the stage size and the clock is bounded by the rule**; those two enter as `N`
and `T`. -/
theorem Ok.fields_le (h : Ok K P N c T X a) (hc : c ≤ T) :
    ∀ x ∈ fields a, x ≤ T + 2 * N + K + P + 20 := by
  have hN : a.N ≤ N := by
    by_cases hr : a.role = .neu
    · rw [(h.zero hr).1]; exact Nat.zero_le _
    · exact (h.clkN hr).le
  have hT : a.T ≤ T := by
    by_cases hr : a.role = .neu
    · rw [(h.zero hr).2.1]; exact Nat.zero_le _
    · exact (h.clkT hr).le.trans hc
  have hp : ∀ {x : Option ℕ}, LeO P x → o2n x ≤ T + 2 * N + K + P + 20 := fun hx =>
    (o2n_le hx).trans (by omega)
  have hl : ∀ {x : Option ℕ}, LeO K x → o2n x ≤ T + 2 * N + K + P + 20 := fun hx =>
    (o2n_le hx).trans (by omega)
  have hb : ∀ z : Bool, b2n z ≤ T + 2 * N + K + P + 20 := fun z => (b2n_le z).trans (by omega)
  have h1 := role_code_le a.role
  have h2 := mode_code_le a.mode
  have h3 := cmd_code_le a.cmd
  have h4 := ev_code_le a.ev
  obtain ⟨-, -, -, -, i1, r0, r1, i2, i3, i4, i5, i6, i7, i8, i9, i10, p1, p2, p3, i11, i12, i13, -,
    -, p4, i14, p5, i15, i16, p6, p7, p8, i17, p9, i18, i19, p10, p11, i20, p12, i21, i22, i23, i24,
    i25, l1, i26, p13, p14, -, -, -, -, -, -⟩ := h
  obtain ⟨q1, q2, q3, q4, q5, q6, m1, q7, q8, q9⟩ := r0
  obtain ⟨u1, u2, u3, u4, u5, u6, m2, u7, u8, u9⟩ := r1
  unfold fields
  repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
  all_goals
    first
    | exact hb _
    | exact hp ‹_›
    | exact hl ‹_›
    | omega
    | exact nofun

/-! ## The rounds of a run -/

variable {n D k : ℕ}

theorem revN_le (rv : Fin D → Fin D) (p : ℕ) : revN rv p ≤ D + 1 := by
  unfold revN
  split
  · exact (Fin.is_lt _).le.trans (Nat.le_succ D)
  · exact Nat.zero_le _

/-- A robot sees fewer than `k` others. -/
theorem length_views (pos : Fin k → Fin n) (lt : Fin k → AMem 1 D) (i : Fin k) :
    (views (coLights pos lt i)).length + 1 ≤ k := by
  have h1 : (views (coLights pos lt i)).length =
      (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i).card := by
    simp only [views, List.length_map, Multiset.length_sort, Multiset.card_map, coLights]
    rfl
  have h2 : (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i).card <
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h => by
      have := h ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2.1 rfl)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- One round of a synchronous run: the new light stores the register that `core` computes. -/
theorem round_reg (R : Run n D k) (hs : Sync R) (t : ℕ) (i : Fin k) :
    ∃ a, a = (core (R.G.degree (R.pos t i)) (revN (R.G.rev (R.pos t i))) (view (R.lt t i))
        (views (coLights (R.pos t) (R.lt t) i))).1 ∧
      (R.lt (t + 1) i).reg = encode a ∧ view (R.lt (t + 1) i) = { a with id := R.lab i } := by
  obtain ⟨-, hl⟩ := R.hact t i (by rw [hs]; trivial)
  simp only [slRule] at hl
  generalize (core (R.G.degree (R.pos t i)) (revN (R.G.rev (R.pos t i))) (view (R.lt t i))
    (views (coLights (R.pos t) (R.lt t) i))).1 = a at hl ⊢
  have hreg : (R.lt (t + 1) i).reg = encode a := by rw [hl]; simp only [store]
  refine ⟨a, rfl, hreg, ?_⟩
  simp only [view, hreg, decode_encode, R.label_eq, Option.getD_some]

/-- The identifier is not stored. -/
theorem encode_id (a : Reg) (x : ℕ) : encode { a with id := x } = encode a := by
  have h : padded { a with id := x } = padded a := rfl
  unfold encode
  rw [h]

/-- **Item (1)**: in every round of every synchronous run the register is the encoding of its
fields. -/
theorem reg_eq_encode (R : Run n D k) (hs : Sync R) (t : ℕ) (i : Fin k) :
    (R.lt t i).reg = encode (view (R.lt t i)) := by
  cases t with
  | zero =>
    have h : (R.lt 0 i).reg = encode { fresh := true } := by
      rw [R.hlt0 i]; simp only [slInit]
    rw [view_zero R i, h]
    exact (encode_id { fresh := true } _).symm
  | succ t =>
    obtain ⟨a, -, h1, h2⟩ := round_reg R hs t i
    rw [h1, h2]
    exact (encode_id a _).symm

/-- **The common clock and the bounds, without any hypothesis on the design**: round `t + 1` is round
`c` of the stage number `s`, and every robot satisfies the invariant with stage size `2 ^ s` and clock
`c`. -/
theorem run_ok {L : ℕ} (R : Run n D k) (hl : ∀ i, R.lab i < L) (hkL : k ≤ L) (hs : Sync R)
    (t : ℕ) :
    ∃ s c, t + 1 = start s + c ∧ c < LE (2 ^ s) ∧
      ∀ i, Ok L (D + 1) (2 ^ s) c c (2 * 2 ^ s) (view (R.lt (t + 1) i)) := by
  induction t with
  | zero =>
    refine ⟨0, 0, rfl, by simp only [SyncLinearDesign.LE]; omega, fun i => ?_⟩
    obtain ⟨r, -, -, h | h⟩ := start_reg R hs i
    · rw [h.2]
      exact ok_stl (hl r).le { recOk_nil L (D + 1) with }
    · rw [h.2]
      exact ok_free (hl r).le
  | succ t ih =>
    obtain ⟨s, c, h1, h2, h3⟩ := ih
    have h4 : ∀ i, Ok L (D + 1) (next (2 ^ s) c).1 (next (2 ^ s) c).2 (next (2 ^ s) c).2
        (2 * (next (2 ^ s) c).1) (view (R.lt (t + 1 + 1) i)) := by
      intro i
      obtain ⟨a, ha, -, h5⟩ := round_reg R hs (t + 1) i
      have h6 := (h3 i).core (deg := R.G.degree (R.pos (t + 1) i))
        (rv := revN (R.G.rev (R.pos (t + 1) i)))
        (co := views (coLights (R.pos (t + 1)) (R.lt (t + 1)) i)) (by
          intro b hb
          obtain ⟨m, hm, rfl⟩ := mem_views hb
          obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hm
          exact h3 j)
        (lt_of_lt_of_le (length_views _ _ i) hkL) ((R.G.degree_le _).trans (Nat.le_succ D))
        (Nat.le_add_left 1 D)
        (revN_le _)
      rw [← ha] at h6
      rw [h5]
      exact { h6 with }
    unfold next at h4
    by_cases h5 : c + 1 = LE (2 ^ s)
    · rw [ite_eq_left h5] at h4
      refine ⟨s + 1, 0, ?_, by simp only [SyncLinearDesign.LE]; omega, ?_⟩
      · simp only [start]; omega
      · rw [show 2 ^ (s + 1) = 2 * 2 ^ s by rw [pow_succ]; ring]
        exact h4
    · rw [ite_eq_right h5] at h4
      exact ⟨s, c + 1, by omega, by omega, h4⟩

theorem LE_eq (N : ℕ) : LE N = 2672 * N + 576 := by
  simp only [SyncLinearDesign.LE, L2, L1, L0, G0]; omega

/-- The first round of a later stage is after the end of an earlier one. -/
theorem start_lt {s s' : ℕ} (h : s < s') : start s + LE (2 ^ s) ≤ start s' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    change start (s + d + 1) ≤ start (s + d + 1) + LE (2 ^ (s + d + 1))
    exact Nat.le_add_right _ _

theorem two_pow_le_start (s : ℕ) : 2 ^ s ≤ start s := by
  have h1 := start_eq s
  have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

/-- The fields of the initial light. -/
theorem fields_zero (R : Run n D k) (i : Fin k) : ∀ x ∈ fields (view (R.lt 0 i)), x ≤ 1 := by
  rw [view_zero R i]
  have h : ∀ x ∈ fields { fresh := true }, x ≤ 1 := by decide
  exact h

/-- **Without any hypothesis on the design**: in round `t` every field is at most
`2t + L + D + 21`, where `L ≥ k` bounds the labels.  So a run of
`O(k)` rounds has fields of size `O(L + D)`. -/
theorem fields_le_time {L : ℕ} (R : Run n D k) (hl : ∀ i, R.lab i < L) (hkL : k ≤ L)
    (hs : Sync R) (t : ℕ) (i : Fin k) :
    ∀ x ∈ fields (view (R.lt t i)), x ≤ 2 * t + L + D + 21 := by
  cases t with
  | zero => exact fun x hx => (fields_zero R i x hx).trans (by omega)
  | succ t =>
    obtain ⟨s, c, h1, -, h3⟩ := run_ok R hl hkL hs t
    have h4 := two_pow_le_start s
    exact fun x hx => ((h3 i).fields_le le_rfl x hx).trans (by omega)

/-! ## Obligation 8 -/

/-- In every synchronous run, all robots are neutral at the end of phase U of a stage whose size `N`
is larger than the number of robots. -/
def NeutralOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s, k < 2 ^ s → ∀ i, (snap R (slotT s 0)).role i = .neu

/-- The invariant `I(N)` holds at the start of every stage of every synchronous run. -/
def StagesOk : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s, StageInv (snap R (start s)) (2 ^ s)

/-- What stops the doubling of `N`: a labelled component has at least `N` robots after phase U. -/
theorem neutralOk_of_stages (hI : StagesOk) (hU : UnifyOk) : NeutralOk := by
  intro n D k R hs s hk i
  by_contra hi
  have h1 := unified_size (hI n D k R hs s) (hU n D k R hs s (hI n D k R hs s)) i hi
  have h2 := Finset.card_le_univ ((snap R (slotT s 0)).team i)
  rw [Fintype.card_fin] at h2
  omega

/-- **`FieldsOk`, CONDITIONAL on `NeutralOk`.** -/
theorem fieldsOk_of_neutral (hN : NeutralOk) : FieldsOk := by
  intro n D k L R hl hkL hs t i
  refine ⟨reg_eq_encode R hs t i, ?_⟩
  cases t with
  | zero => exact fun x hx => (fields_zero R i x hx).trans (by omega)
  | succ t =>
    have hk : 0 < k := i.pos
    obtain ⟨m, hm1, hm2⟩ : ∃ m, k < 2 ^ m ∧ 2 ^ m ≤ 2 * k := by
      refine ⟨Nat.log2 k + 1, Nat.lt_log2_self, ?_⟩
      have := Nat.log2_self_le (Nat.pos_iff_ne_zero.1 hk)
      rw [pow_succ]
      omega
    obtain ⟨s, c, h1, h2, h3⟩ := run_ok R hl hkL hs t
    have hG : slotT m 0 = start m + G0 (2 ^ m) := rfl
    have hG0 : G0 (2 ^ m) = 128 * 2 ^ m + 64 := by unfold G0; omega
    by_cases ht : t + 1 ≤ slotT m 0
    · refine fun x hx => ((h3 i).fields_le le_rfl x hx).trans ?_
      have h4 := LE_eq (2 ^ s)
      have h5 := LE_eq (2 ^ m)
      rcases Nat.lt_trichotomy s m with h6 | h6 | h6
      · have h7 : 2 ^ (s + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h6
        rw [pow_succ] at h7
        omega
      · subst h6
        omega
      · have h7 := start_lt h6
        omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_le.1 ht).le
      obtain ⟨u, hu⟩ : ∃ u, slotT m 0 = u + 1 := ⟨slotT m 0 - 1, by omega⟩
      obtain ⟨s', c', -, -, h4⟩ := run_ok R hl hkL hs u
      rw [← hu] at h4
      have h5 : ∀ j, (view (R.lt (slotT m 0) j)).fresh = false ∧
          (view (R.lt (slotT m 0) j)).role = .neu := fun j => ⟨(h4 j).fresh, hN n D k R hs m hm1 j⟩
      rw [hd, (neutral_forever hs _ h5 d i).2]
      have h6 := (h4 i).neutral (h5 i).2 0 0 0 0
      exact fun x hx => (h6.fields_le le_rfl x hx).trans (by omega)

/-- **`FieldsOk`, CONDITIONAL on `StagesOk` and `UnifyOk`.** -/
theorem fieldsOk_of_stages (hI : StagesOk) (hU : UnifyOk) : FieldsOk :=
  fieldsOk_of_neutral (neutralOk_of_stages hI hU)

/-- The obligations 2 to 7 give `StagesOk`; obligation 1 is `SyncLinearPhases.startOk`. -/
theorem stagesOk_of_obligations (hU : UnifyOk) (hC : CoverOk) (hE : ExpandOk) (hV : UncoverOk)
    (hG : GrowEndOk) (hL : LinkOk) : StagesOk := by
  intro n D k R hs s
  induction s with
  | zero => exact startOk n D k R hs
  | succ s ih => exact stage_step hU hC hE hV hG hL hs s ih

/-- **Obligation 8 follows from obligations 2 to 7.** -/
theorem regOk_of_obligations (hU : UnifyOk) (hC : CoverOk) (hE : ExpandOk) (hV : UncoverOk)
    (hG : GrowEndOk) (hL : LinkOk) : RegOk 1792 :=
  regOk_of_fieldsOk (fieldsOk_of_stages (stagesOk_of_obligations hU hC hE hV hG hL) hU)

/-- The statement of hub task 1181, CONDITIONAL on the six obligations 2 to 7 only. -/
theorem exists_syncLinearCert_of_six (hU : UnifyOk) (hC : CoverOk) (hE : ExpandOk) (hV : UncoverOk)
    (hG : GrowEndOk) (hL : LinkOk) :
    ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ),
      SyncLinearCert ds rule init C :=
  exists_syncLinearCert_of_obligations ⟨_, regOk_of_obligations hU hC hE hV hG hL⟩ startOk hU hC hE hV
    hG hL

/-- **A hypothesis of this kind is needed**: `FieldsOk` itself implies that every robot of every
synchronous run is neutral at some time.  Else its stage size doubles for ever. -/
theorem exists_neutral_of_fieldsOk (h : FieldsOk) (R : Run n D k) (hs : Sync R) (i : Fin k) :
    ∃ t, (snap R t).role i = .neu := by
  by_contra hne
  obtain ⟨L, hl, hkL⟩ : ∃ L, (∀ i, R.lab i < L) ∧ k ≤ L :=
    ⟨k + ∑ i, R.lab i + 1, fun j => by
      have := Finset.single_le_sum (f := R.lab) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, 6000 * (L + D) + 1000 < 2 ^ m := ⟨_, Nat.lt_two_pow_self⟩
  have h0 := two_pow_le_start m
  obtain ⟨u, hu⟩ : ∃ u, start m = u + 1 := ⟨start m - 1, by omega⟩
  obtain ⟨s, c, h1, h2, h3⟩ := run_ok R hl hkL hs u
  have hsm : s = m := by
    rcases Nat.lt_trichotomy s m with h6 | h6 | h6
    · have := start_lt h6; omega
    · exact h6
    · have := start_lt h6
      have := LE_eq (2 ^ m)
      omega
  subst hsm
  have h4 := (h3 i).clkN fun e => hne ⟨u + 1, e⟩
  have h5 := (h n D k L R hl hkL hs (u + 1) i).2 (view (R.lt (u + 1) i)).N (by simp [fields])
  omega

end MobilityMatters.Survey.Dispersion.SyncLinearRegs
