module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: definitions of the probe-soundness split; owners are exact and unique (hub task 3549 split)

Piece of `fwd_fresh` (hub task 3549, `Run/SafetyHistFwdFresh.lean`): a fresh forward decision targets an
unvisited node (P25 Lemma 8, probe soundness).  `fwd_fresh` is assembled (compiled) from
`FF.fwd_fresh_source`, `FF.dfs_fresh_target` and the four fact lemmas `FF.locFacts`, `FF.anchorFacts`,
`FF.groupFacts`, `FF.scoutFacts`; definitions in `Run/SafetyHistFwdFreshDefs.lean`.

| source | Lean name | status |
|---|---|---|
| (definition) visited nodes, owners, homes, anchors, static scout walk, full barrier, the four fact bundles | `FF.Visited`, `FF.Loc`, `FF.HomeAt`, `FF.AnchorOk`, `FF.swalk`, `FF.ScoutOk`, `FF.FullBarrier`, `FF.LocFacts`, `FF.AnchorFacts`, `FF.GroupFacts`, `FF.ScoutFacts` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 5/6 for `rootedRule`: every visited node has one owner (a settled agent on it or a helper whose home it is); every helper has a home | `FF.locFacts`, `FF.locFacts_of_history` | PROVED (`FF.lf_main`: `Inv` during the start phase, then the traversal certificate `TC.cert_init`/`TC.cert_succ` of #3722 with `TC.tree_keep`, `HomesOk`, `OwnTree`; the three history premises of `FF.locFacts_of_history` are not needed) |

Checked before the split by a scratch simulator of `rootedRule` (1590 runs, graphs up to 12 nodes
with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts;
`ownscratch/lane3/3549/SimG.lean`): the facts were never violated (201k full barriers, 465k scout
records, 44k depth-2 anchor chains).  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The node reached through port `p` (a natural number) of `v`, as the rule moves. -/
abbrev FF.nbrN {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n)
    (p : ℕ) : Fin n :=
  stepTo G v (toAct D (some p))

/-- The arrival port of port `p` of `v`, as the rule reads it (`revN`). -/
abbrev FF.revP {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n) :
    ℕ → ℕ :=
  sh_revOf (G.rev v)

/-- Agent `j` is settled (role `1`) on node `x` at round `t`. -/
def FF.SettledAt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k)
    (x : Fin n) : Prop :=
  (R.lt t j).mem.data.val = 1 ∧ R.pos t j = x

/-- Node `x` is **visited** by round `t`: a settled agent stood on it at some round `s ≤ t`. -/
def FF.Visited {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n) :
    Prop :=
  ∃ s ≤ t, ∃ j, FF.SettledAt R s j x

/-- The **home** of a helper: `j` has role `3` at round `t`, and `x` is the node where it was settled
the last time (at a round `s < t`, with role `≠ 1` at every round of `(s, t]`). -/
def FF.HomeAt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k)
    (x : Fin n) : Prop :=
  (R.lt t j).mem.data.val = 3 ∧ ∃ s < t, FF.SettledAt R s j x ∧
    ∀ u, s < u → u ≤ t → (R.lt u j).mem.data.val ≠ 1

/-- Agent `j` **owns** node `x` at round `t`: settled on it, or a helper whose home it is. -/
def FF.Loc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k)
    (x : Fin n) : Prop :=
  FF.SettledAt R t j x ∨ FF.HomeAt R t j x

/-- The `f`-port of an owner record: port `1` when port `0` is a loop (`loop0 = 1`), else port `0`. -/
def FF.fPort (r : Reg) : ℕ := if r.loop0 = 1 then 1 else 0

/-- The anchor record `(fLab, aPort)` of the helper `h` with home `x` is exact: it names the owner
`a` of the `f`-neighbour of `x` and the port of that neighbour leading back to `x`. -/
def FF.AnchorOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (h : Fin k)
    (x : Fin n) (a : Fin k) : Prop :=
  R.lab a + 2 = (decode (R.lt t h).reg).fLab ∧
    FF.fPort (decode (R.lt t h).reg) < R.G.degree x ∧
    (decode (R.lt t h).reg).aPort = FF.revP R.G x (FF.fPort (decode (R.lt t h).reg)) ∧
    FF.Loc R t a (FF.nbrN R.G x (FF.fPort (decode (R.lt t h).reg)))

/-- A helper's `loop0 = 1` means a loop at port `0` of its home. -/
def FF.LoopOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (h : Fin k)
    (x : Fin n) : Prop :=
  (decode (R.lt t h).reg).loop0 = 1 → 0 < R.G.degree x ∧ FF.nbrN R.G x 0 = x

/-- The label of a settled agent on `x` at round `t` (chosen), if any. -/
noncomputable def FF.occAt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (x : Fin n) : Option ℕ := by
  classical
  exact if h : ∃ j, FF.SettledAt R t j x then some (R.lab (Classical.choose h)) else none

/-- **The scout walk on a fixed occupancy** (`Rule.walk` with the settled agents frozen): the record
`(rk, rLab, rQA, rQM)` a scout brings back from `x`; `rk = 4` when it finds no settled agent within
its `f`-steps (port `0`; port `1` after a port `0` entered by port `0`). -/
def FF.swalk {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (occ : Fin n → Option ℕ) (x : Fin n) : ℕ × ℕ × ℕ × ℕ :=
  match occ x with
  | some a => (1, a, 0, 0)
  | none =>
    if G.degree x < 1 then (4, 0, 0, 0) else
    match occ (FF.nbrN G x 0) with
    | some a => (2, a, FF.revP G x 0, 0)
    | none =>
      if FF.revP G x 0 = 0 then
        if G.degree (FF.nbrN G x 0) < 2 then (4, 0, 0, 0) else
        match occ (FF.nbrN G (FF.nbrN G x 0) 1) with
        | some a => (2, a, FF.revP G (FF.nbrN G x 0) 1, 0)
        | none =>
          if G.degree (FF.nbrN G (FF.nbrN G x 0) 1) < 1 then (4, 0, 0, 0) else
          match occ (FF.nbrN G (FF.nbrN G (FF.nbrN G x 0) 1) 0) with
          | some a => (3, a, FF.revP G (FF.nbrN G (FF.nbrN G x 0) 1) 0, FF.revP G (FF.nbrN G x 0) 1)
          | none =>
            if FF.revP G (FF.nbrN G (FF.nbrN G x 0) 1) 0 = 0 then
              if G.degree (FF.nbrN G (FF.nbrN G (FF.nbrN G x 0) 1) 0) < 2 then (4, 0, 0, 0) else
              match occ (FF.nbrN G (FF.nbrN G (FF.nbrN G (FF.nbrN G x 0) 1) 0) 1) with
              | some a => (3, a, FF.revP G (FF.nbrN G (FF.nbrN G (FF.nbrN G x 0) 1) 0) 1,
                  FF.revP G (FF.nbrN G x 0) 1)
              | none => (4, 0, 0, 0)
            else (4, 0, 0, 0)
      else
        if G.degree (FF.nbrN G x 0) < 1 then (4, 0, 0, 0) else
        match occ (FF.nbrN G (FF.nbrN G x 0) 0) with
        | some a => (3, a, FF.revP G (FF.nbrN G x 0) 0, FF.revP G x 0)
        | none =>
          if FF.revP G (FF.nbrN G x 0) 0 = 0 then
            if G.degree (FF.nbrN G (FF.nbrN G x 0) 0) < 2 then (4, 0, 0, 0) else
            match occ (FF.nbrN G (FF.nbrN G (FF.nbrN G x 0) 0) 1) with
            | some a => (3, a, FF.revP G (FF.nbrN G (FF.nbrN G x 0) 0) 1, FF.revP G x 0)
            | none => (4, 0, 0, 0)
          else (4, 0, 0, 0)

/-- The probe record `r` of a scout sent to `x` agrees with the static walk on the settled agents of
round `t` (`rk ∉ {1, 2, 3}` exactly when the walk finds nothing). -/
def FF.ScoutOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n)
    (r : Reg) : Prop :=
  ((FF.swalk R.G (FF.occAt R t) x).1 = 4 → r.rk ≠ 1 ∧ r.rk ≠ 2 ∧ r.rk ≠ 3) ∧
    ((FF.swalk R.G (FF.occAt R t) x).1 ≠ 4 →
      r.rk = (FF.swalk R.G (FF.occAt R t) x).1 ∧ r.rLab = (FF.swalk R.G (FF.occAt R t) x).2.1 ∧
      ((FF.swalk R.G (FF.occAt R t) x).1 ≠ 1 → r.rQA = (FF.swalk R.G (FF.occAt R t) x).2.2.1) ∧
      ((FF.swalk R.G (FF.occAt R t) x).1 = 3 → r.rQM = (FF.swalk R.G (FF.occAt R t) x).2.2.2))

/-- The views agent `w` reads at round `t` (its own first), as `stepMember` forms `me :: os`. -/
def FF.viewsAt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k) :
    List View :=
  viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)

/-- The members `ms` that `w` reads at round `t`. -/
def FF.msOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k) :
    List View :=
  (FF.viewsAt R t w).filter isMem

/-- The owner view `w` finds at round `t` (`stepMember`, mode `0`). -/
def FF.ownerOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k) :
    Option View :=
  (FF.viewsAt R t w).find? (fun v => v.lab == (decode (R.lt t w).reg).head && (v.role == 1 || isMem v))

/-- The DFS decision `w` computes at round `t` with owner view `o` (`stepMember`, stage `3`). -/
def FF.decOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k)
    (o : View) : Dec :=
  decideDfs (R.G.degree (R.pos t w)) (sh_revOf (R.G.rev (R.pos t w))) o (FF.msOf R t w)
    (decode (R.lt t w).reg).gsz

/-- **A full DFS barrier seen by `w`**: `w` is a member in stage `RET` (`3`), mode `0`, the owner of its
head stands at its node, and the members at its node in stages `3`/`4` are exactly `gsz` many (the
condition under which `stepMember` decides). -/
def FF.FullBarrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k) :
    Prop :=
  ((R.lt t w).mem.data.val = 2 ∨ (R.lt t w).mem.data.val = 3) ∧
    (decode (R.lt t w).reg).stage = 3 ∧ (decode (R.lt t w).reg).mode = 0 ∧
    (∃ o, R.pos t o = R.pos t w ∧ R.lab o = (decode (R.lt t w).reg).head ∧
      ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 2 ∨ (R.lt t o).mem.data.val = 3)) ∧
    (Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))).card =
      (decode (R.lt t w).reg).gsz

/-- **Owners** (I1, I8): every visited node has an owner, owners are unique, and every helper has a
home. -/
def FF.LocFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ x, FF.Visited R t x → ∃ j, FF.Loc R t j x) ∧
    (∀ a b x, FF.Loc R t a x → FF.Loc R t b x → a = b) ∧
    ∀ j, (R.lt t j).mem.data.val = 3 → ∃ x, FF.HomeAt R t j x

/-- **Anchors** (I2, I3, I7): every helper's record is exact and reaches a settled agent within two
`f`-steps (at most one helper in between). -/
def FF.AnchorFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ h x, FF.HomeAt R t h x → FF.LoopOk R t h x ∧ ∃ a, FF.AnchorOk R t h x a ∧
    ((R.lt t a).mem.data.val = 1 ∨
      ∃ xa b, FF.HomeAt R t a xa ∧ FF.AnchorOk R t a xa b ∧ (R.lt t b).mem.data.val = 1)

/-- **The group at a full barrier** (I9, I6): every member stands at `w`'s node in stage `3`/`4`, and
round `t` visits no new node. -/
def FF.GroupFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k) :
    Prop :=
  (∀ j, ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) →
    R.pos t j = R.pos t w ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4)) ∧
    ∀ x, FF.Visited R (t + 1) x → FF.Visited R t x

/-- **Scouts at a full barrier** (I4, I5): every member with a job probed the entry `job - 1` of the
owner's current probe order, a valid port, and its record matches the static walk at round `t`. -/
def FF.ScoutFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (w : Fin k) :
    Prop :=
  ∀ o, FF.ownerOf R t w = some o → ∀ m,
    ((R.lt t m).mem.data.val = 2 ∨ (R.lt t m).mem.data.val = 3) → 0 < (decode (R.lt t m).reg).job →
    (probeOrder (R.G.degree (R.pos t w)) (sh_revOf (R.G.rev (R.pos t w))) o.r).getD
        ((decode (R.lt t m).reg).job - 1) 0 = (decode (R.lt t m).reg).jport ∧
      (decode (R.lt t m).reg).jport < R.G.degree (R.pos t w) ∧
      FF.ScoutOk R t (FF.nbrN R.G (R.pos t w) (decode (R.lt t m).reg).jport) (decode (R.lt t m).reg)

/-- **Parent records are exact** (owed by the joint invariant of `Run/SafetyUnique.lean`, #3453): for
every owner `o` of a node `xo` (settled on it, or a helper whose home it is) and every helper `h`
with home `x`, a parent record naming `o` in `h` (`par h = lab o + 1`) leads from `xo` through
`pAt h` to `x`, and a parent record naming `h` in `o` (`par o = lab h + 1`) leads from `xo` through
`pPort o` to `x`. -/
def FF.ParentExact {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ h x o xo, FF.HomeAt R t h x → FF.Loc R t o xo →
    ((decode (R.lt t h).reg).par = R.lab o + 1 →
      (decode (R.lt t h).reg).pAt < R.G.degree xo ∧
        FF.nbrN R.G xo (decode (R.lt t h).reg).pAt = x) ∧
    ((decode (R.lt t o).reg).par = R.lab h + 1 →
      (decode (R.lt t o).reg).pPort < R.G.degree xo ∧
        FF.nbrN R.G xo (decode (R.lt t o).reg).pPort = x)

/-- **The group stands at its head's home** at a stage-`3` decision (owed by #3453): a member `w`
in stage `RET` (`3`), mode `0`, co-located with an agent `o` of role `1` or `3` labelled by its head,
stands on the node `o` owns. -/
def FF.GroupAtHead {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ w o, ((R.lt t w).mem.data.val = 2 ∨ (R.lt t w).mem.data.val = 3) →
    (decode (R.lt t w).reg).stage = 3 → (decode (R.lt t w).reg).mode = 0 →
    R.pos t o = R.pos t w → R.lab o = (decode (R.lt t w).reg).head →
    ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) →
    FF.Loc R t o (R.pos t w)

/-- **A designated member's record is its own last decision** (owed by #3453): a member `i` in
stage `DEC` designated by its record (`lab i + 1 = dnew`) wrote that record at an activation in a
round `s0 < t`, stayed on its node with its role in stage `DEC` with the same record during
`(s0, t]`, and the record is `withDec` of the decision it computed from its own views at `s0`:
a DFS decision (stage `3`, mode `0`, owner view `o` = `FF.ownerOf`) or a retrace decision (mode
`≠ 0`, stage `0`, at a co-located settled agent `o`). -/
def FF.DecHist {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) →
    (decode (R.lt t i).reg).stage = 4 → R.lab i + 1 = (decode (R.lt t i).reg).dnew →
    ∃ s0 < t, i ∈ R.act s0 ∧
      (∀ u, s0 < u → u ≤ t → R.pos u i = R.pos s0 i ∧
        (R.lt u i).mem.data.val = (R.lt s0 i).mem.data.val ∧ (decode (R.lt u i).reg).stage = 4 ∧
        decRec (decode (R.lt u i).reg) = decRec (decode (R.lt t i).reg)) ∧
      (((decode (R.lt s0 i).reg).stage = 3 ∧ (decode (R.lt s0 i).reg).mode = 0 ∧
          ∃ o, FF.ownerOf R s0 i = some o ∧
            decRec (decode (R.lt t i).reg) =
              decRec (withDec (decode (R.lt s0 i).reg) (FF.decOf R s0 i o))) ∨
        ((decode (R.lt s0 i).reg).stage = 0 ∧ (decode (R.lt s0 i).reg).mode ≠ 0 ∧
          ∃ o, (R.lt s0 o).mem.data.val = 1 ∧ R.pos s0 o = R.pos s0 i ∧
            decRec (decode (R.lt t i).reg) =
              decRec (withDec (decode (R.lt s0 i).reg)
                (decideRet (viewOf (R.lt s0 o)) (FF.msOf R s0 i) (decode (R.lt s0 i).reg).mode
                  (decode (R.lt s0 i).reg).carry (decode (R.lt s0 i).reg).gsz))))

/-! ## Proof of `FF.locFacts` (helpers)

Before the end of the start phase (`Inv`), every settled agent has label `0` and nobody is a
helper.  From the end of the start phase on, the traversal certificate `TC.Cert` (#3722) holds with
the ghost homes `TC.nextHome`; the homes of helpers are kept (`TC.tree_keep`), and by induction the
ghost home of a helper is its last settled node (`FF.LfQ`).  Owners are then the tree agents whose
home is the node: they exist (`HomesOk`, visited nodes are homes) and are unique (homes are
injective on tree agents). -/

/-- The ghost home of every helper is its home in the sense of `FF.HomeAt`, and the only one. -/
def FF.LfQ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) : Prop :=
  ∀ j, (R.lt t j).mem.data.val = 3 → FF.HomeAt R t j (home j) ∧
    ∀ s x, s < t → FF.SettledAt R s j x → (∀ u, s < u → u ≤ t → (R.lt u j).mem.data.val ≠ 1) →
      x = home j

theorem FF.lf_q_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hq : FF.LfQ R t home) :
    FF.LfQ R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro j hj3
  have hne := h.basic.2.1 j
  have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
  have hr : (R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 3 := by
    by_cases h2 : (R.lt t j).mem.data.val = 2
    · exact absurd hj3 (TC.hs_role2 R h j h2)
    · omega
  have hT : TC.TreeAg R t j := by
    rcases hr with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have hnh : TC.nextHome R (t + 1) home j = home j :=
    (TC.tree_keep R hroot hinit ht h j hT).2.2.2.2.2.2.1
  rw [hnh]
  rcases hr with h1 | h3
  · have hpos : R.pos t j = home j := h.tree.1 j h1
    refine ⟨⟨hj3, t, Nat.lt_succ_self t, ⟨h1, hpos⟩, fun u hu hu' => ?_⟩,
      fun s x hs hsx hno => ?_⟩
    · rw [show u = t + 1 by omega]; omega
    · obtain ⟨-, hsp⟩ := hsx
      have hst : s = t := by
        by_contra hne'
        exact hno t (by omega) (by omega) h1
      rw [hst] at hsp
      exact hsp.symm.trans hpos
  · obtain ⟨⟨-, s, hs, hsx, hno⟩, huniq⟩ := hq j h3
    refine ⟨⟨hj3, s, by omega, hsx, fun u hu hu' => ?_⟩, fun s' x hs' hsx' hno' => ?_⟩
    · rcases Nat.lt_or_ge u (t + 1) with hlt' | hge
      · exact hno u hu (by omega)
      · rw [show u = t + 1 by omega]; omega
    · have hs't : s' < t := by
        rcases Nat.lt_or_ge s' t with h' | h'
        · exact h'
        · exfalso
          obtain ⟨hs1, -⟩ := hsx'
          rw [show s' = t by omega] at hs1
          omega
      exact huniq s' x hs't hsx' (fun u hu hu' => hno' u hu (by omega))

theorem FF.lf_after {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hpre : ∀ s ≤ t0, Inv R s)
    (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc ∧ FF.LfQ R t home := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨_, _, TC.cert_init R hroot hpre hinit, fun j hj3 => ?_⟩
    exfalso
    rcases TC.init_cases R hinit j with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
  | succ t ht ih =>
    obtain ⟨home, disc, h, hq⟩ := ih
    exact ⟨_, _, TC.cert_succ R hroot hinit ht h, FF.lf_q_succ R hroot hinit ht h hq⟩

theorem FF.lf_of_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hq : FF.LfQ R t home) : FF.LocFacts R t := by
  have hloc : ∀ a x, FF.Loc R t a x → TC.TreeAg R t a ∧ home a = x := by
    intro a x hl
    rcases hl with ⟨h1, hp⟩ | ⟨h3, s, hs, hsx, hno⟩
    · exact ⟨Or.inl h1, (h.tree.1 a h1).symm.trans hp⟩
    · exact ⟨Or.inr (Or.inl h3), ((hq a h3).2 s x hs hsx hno).symm⟩
  refine ⟨fun x hx => ?_, fun a b x ha hb => ?_, fun j hj => ⟨home j, (hq j hj).1⟩⟩
  · obtain ⟨s, hs, j, hj1, hjp⟩ := hx
    obtain ⟨c, hc, hcx⟩ := h.homes.2.2.1 x ⟨s, hs, j, hj1, hjp⟩
    rcases hc with h1 | h3
    · exact ⟨c, Or.inl ⟨h1, (h.tree.1 c h1).trans hcx⟩⟩
    · refine ⟨c, Or.inr ?_⟩
      rw [← hcx]
      exact (hq c h3).1
  · obtain ⟨ha1, ha2⟩ := hloc a x ha
    obtain ⟨hb1, hb2⟩ := hloc b x hb
    exact h.homes.1 a b ha1 hb1 (ha2.trans hb2.symm)

/-- Roles during the start phase: fresh, settled with label `0`, or an unsettled member. -/
theorem FF.lf_inv_role {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {s : ℕ}
    (hinv : Inv R s) (i : Fin k) :
    (R.lt s i).mem.data.val = 0 ∨ ((R.lt s i).mem.data.val = 1 ∧ R.lab i = 0) ∨
      (R.lt s i).mem.data.val = 2 := by
  have hv : (R.lt s i).mem.data.val = (viewOf (R.lt s i)).role := rfl
  rcases hinv.2 i with e | e
  · rw [hv, e]; exact Or.inl rfl
  · rw [hv, e]
    unfold tgtView
    split_ifs with hl
    · exact Or.inr (Or.inl ⟨rfl, hl⟩)
    · exact Or.inr (Or.inr rfl)

theorem FF.lf_before {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (hpre : ∀ s ≤ t, Inv R s)
    (h0 : ∀ u < t, ∃ j, (R.lt u j).mem.data.val = 0) : FF.LocFacts R t := by
  have hno3 : ∀ j, (R.lt t j).mem.data.val ≠ 3 := by
    intro j e
    rcases FF.lf_inv_role R (hpre t le_rfl) j with h' | ⟨h', -⟩ | h' <;> omega
  have hlab1 : ∀ s ≤ t, ∀ j, (R.lt s j).mem.data.val = 1 → R.lab j = 0 := by
    intro s hs j e
    rcases FF.lf_inv_role R (hpre s hs) j with h' | ⟨-, h'⟩ | h'
    · omega
    · exact h'
    · omega
  have hkeep : ∀ s ≤ t, ∀ j, (R.lt s j).mem.data.val = 1 → (R.lt t j).mem.data.val = 1 := by
    intro s hs j e
    have hl0 := hlab1 s hs j e
    have key : ∀ u, s ≤ u → u ≤ t → (R.lt u j).mem.data.val = 1 := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => intro _; exact e
      | succ u hu ih =>
        intro hut
        obtain ⟨jj, hjj⟩ := h0 u (by omega)
        obtain ⟨-, hact, hidle⟩ := inv_step R hroot (hpre u (by omega)) hjj j
        have hv : (R.lt (u + 1) j).mem.data.val = (viewOf (R.lt (u + 1) j)).role := rfl
        by_cases ha : j ∈ R.act u
        · rw [hv, hact ha, hl0]; rfl
        · rw [hv, hidle ha]; exact ih (by omega)
    exact key t hs le_rfl
  refine ⟨fun x hx => ?_, fun a b x ha hb => ?_, fun j hj => absurd hj (hno3 j)⟩
  · obtain ⟨s, hs, j, hj1, hjp⟩ := hx
    refine ⟨j, Or.inl ⟨hkeep s hs j hj1, ?_⟩⟩
    rw [(hpre t le_rfl).1 j, ← (hpre s hs).1 j]
    exact hjp
  · have hset : ∀ c, FF.Loc R t c x → R.lab c = 0 := by
      intro c hc
      rcases hc with ⟨h1, -⟩ | ⟨h3, -⟩
      · exact hlab1 t le_rfl c h1
      · exact absurd h3 (hno3 c)
    exact R.hlab ((hset a ha).trans (hset b hb).symm)

/-- **Owners are exact and unique** at every round of a run of `rootedRule` from a rooted start:
`Inv` before the end of the start phase, the traversal certificate (#3722) after it. -/
theorem FF.lf_main {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) : FF.LocFacts R t := by
  classical
  obtain ⟨t1, h1, -⟩ := rootedRule_init R hroot
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := by
    refine ⟨t1, fun i h0 => ?_⟩
    have hr := congrArg View.role (h1.2 i)
    have hv : (viewOf (R.lt t1 i)).role = (R.lt t1 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  by_cases htt : Nat.find hex ≤ t
  · obtain ⟨home, disc, h, hq⟩ := FF.lf_after R hroot hpre hinit t htt
    exact FF.lf_of_cert R t h hq
  · exact FF.lf_before R hroot t (fun s hs => hpre s (by omega)) (fun u hu => hbefore u (by omega))

/-- **Owners are exact and unique** at every round (I1, I8), CONDITIONAL on the three clauses owed by
the joint invariant of `Run/SafetyUnique.lean` (#3453; coordinator ruling on #3655, 12 Dec 20:1x). -/
theorem FF.locFacts_of_history {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (hgood : ∀ s ≤ t, Good R s)
    (hPE : ∀ s ≤ t, FF.ParentExact R s) (hGH : ∀ s ≤ t, FF.GroupAtHead R s)
    (hHist : ∀ s ≤ t, FF.DecHist R s) :
    FF.LocFacts R t := by
  clear hgood hPE hGH hHist
  exact FF.lf_main R hroot t

/-- Unconditional interface for both freshness proofs. Discharge the history
premises of locFacts_of_history from the rooted run and its good prefixes. -/
theorem FF.locFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (hgood : ∀ s ≤ t, Good R s) :
    FF.LocFacts R t := by
  clear hgood
  exact FF.lf_main R hroot t

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
