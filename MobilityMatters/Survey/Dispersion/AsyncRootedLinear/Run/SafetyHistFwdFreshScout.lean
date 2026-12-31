module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: scout records at a full DFS barrier (hub task 3549 split)

Piece of `fwd_fresh` (hub task 3549, `Run/SafetyHistFwdFresh.lean`): a fresh forward decision targets an
unvisited node (P25 Lemma 8, probe soundness).  `fwd_fresh` is assembled (compiled) from
`FF.fwd_fresh_source`, `FF.dfs_fresh_target` and the four fact lemmas `FF.locFacts`, `FF.anchorFacts`,
`FF.groupFacts`, `FF.scoutFacts`; definitions in `Run/SafetyHistFwdFreshDefs.lean`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 4 (Parallel Probe, R1/R3a/R3c), for `rootedRule`: at a full DFS barrier every member's job is an entry of the owner's probe order, a valid port, and its record matches the static walk on the settled agents | `FF.scoutFacts` | PROVED |
| (helper) a scout leaving with `wph = 1`, `slen = 1` ends its static walk with the record of `FF.swalk` | `FF.sf_start` | PROVED |
| (helper) the raw scout records, in stages `2`, `3` and (unacknowledged) `4`, after one round | `FF.sf_succ` | PROVED |

Proof: `FF.SfInv` (the raw record of a scout, completed by the rest of its static walk while it is
out, is the record of `FF.swalk` on the settled agents of the round) holds at the end of the start
phase and is preserved by every round, jointly with the traversal certificate `TC.Cert` (#3722).

Checked before the split by a scratch simulator of `rootedRule` (1590 runs, graphs up to 12 nodes
with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts;
`ownscratch/lane3/3549/SimG.lean`): the facts were never violated (201k full barriers, 465k scout
records, 44k depth-2 anchor chains).  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The record `r` agrees with the static record `w` (the body of `FF.ScoutOk`). -/
def FF.sfRec (w : ℕ × ℕ × ℕ × ℕ) (r : Reg) : Prop :=
  (w.1 = 4 → r.rk ≠ 1 ∧ r.rk ≠ 2 ∧ r.rk ≠ 3) ∧
    (w.1 ≠ 4 → r.rk = w.1 ∧ r.rLab = w.2.1 ∧ (w.1 ≠ 1 → r.rQA = w.2.2.1) ∧
      (w.1 = 3 → r.rQM = w.2.2.2))

theorem FF.sf_congr {w : ℕ × ℕ × ℕ × ℕ} {a b : Reg} (h : FF.sfRec w a) (e1 : b.rk = a.rk)
    (e2 : b.rLab = a.rLab) (e3 : b.rQA = a.rQA) (e4 : b.rQM = a.rQM) : FF.sfRec w b := by
  unfold FF.sfRec at h ⊢
  rw [e1, e2, e3, e4]
  exact h

set_option linter.unusedSimpArgs false in
/-- **A scout at the start of its walk** ends with the record of `FF.swalk`. -/
theorem FF.sf_start {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (O : Fin n → Option ℕ) (x : Fin n) (r : Reg) (hs : r.stage = 2) (hw : r.wph = 1)
    (hsl : r.slen = 1) :
    FF.sfRec (FF.swalk G O x)
      (TC.wkPW G.degree (fun y => sh_revOf (G.rev y)) (TC.mvP G) O 14 x r) := by
  have eN : ∀ v p, FF.nbrN G v p = TC.mvP G v p := fun _ _ => rfl
  cases hx : O x with
  | some l =>
    simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
      TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx]
  | none =>
    by_cases d0 : G.degree x < 1
    · have d0' : ¬ 1 ≤ G.degree x := by omega
      simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
        TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0']
    have d0' : 1 ≤ G.degree x := by omega
    cases hy : O (TC.mvP G x 0) with
    | some l =>
      simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
        TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy]
    | none =>
      by_cases lc : sh_revOf (G.rev x) 0 = 0
      · by_cases d1 : G.degree (TC.mvP G x 0) < 2
        · have d1' : ¬ 2 ≤ G.degree (TC.mvP G x 0) := by omega
          simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
            TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1']
        have d1' : 2 ≤ G.degree (TC.mvP G x 0) := by omega
        cases hy1 : O (TC.mvP G (TC.mvP G x 0) 1) with
        | some l =>
          simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
            TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1', hy1]
        | none =>
          by_cases d2 : G.degree (TC.mvP G (TC.mvP G x 0) 1) < 1
          · have d2' : ¬ 1 ≤ G.degree (TC.mvP G (TC.mvP G x 0) 1) := by omega
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
              TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1', hy1,
              d2, d2']
          have d2' : 1 ≤ G.degree (TC.mvP G (TC.mvP G x 0) 1) := by omega
          cases hy2 : O (TC.mvP G (TC.mvP G (TC.mvP G x 0) 1) 0) with
          | some l =>
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
              TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1', hy1,
              d2, d2', hy2]
          | none =>
            by_cases lc2 : sh_revOf (G.rev (TC.mvP G (TC.mvP G x 0) 1)) 0 = 0
            swap
            · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
                TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1',
                hy1, d2, d2', hy2, lc2]
            by_cases d3 : G.degree (TC.mvP G (TC.mvP G (TC.mvP G x 0) 1) 0) < 2
            · have d3' : ¬ 2 ≤ G.degree (TC.mvP G (TC.mvP G (TC.mvP G x 0) 1) 0) := by omega
              simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
                TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1',
                hy1, d2, d2', hy2, lc2, d3, d3']
            have d3' : 2 ≤ G.degree (TC.mvP G (TC.mvP G (TC.mvP G x 0) 1) 0) := by omega
            cases hz : O (TC.mvP G (TC.mvP G (TC.mvP G (TC.mvP G x 0) 1) 0) 1) with
            | some l =>
              simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
                TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1',
                hy1, d2, d2', hy2, lc2, d3, d3', hz]
            | none =>
              simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
                TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d1, d1',
                hy1, d2, d2', hy2, lc2, d3, d3', hz]
      · by_cases d2 : G.degree (TC.mvP G x 0) < 1
        · have d2' : ¬ 1 ≤ G.degree (TC.mvP G x 0) := by omega
          simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
            TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d2, d2']
        have d2' : 1 ≤ G.degree (TC.mvP G x 0) := by omega
        cases hy2 : O (TC.mvP G (TC.mvP G x 0) 0) with
        | some l =>
          simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
            TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d2, d2', hy2]
        | none =>
          by_cases lc2 : sh_revOf (G.rev (TC.mvP G x 0)) 0 = 0
          swap
          · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
              TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d2, d2', hy2,
              lc2]
          by_cases d3 : G.degree (TC.mvP G (TC.mvP G x 0) 0) < 2
          · have d3' : ¬ 2 ≤ G.degree (TC.mvP G (TC.mvP G x 0) 0) := by omega
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
              TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d2, d2', hy2,
              lc2, d3, d3']
          have d3' : 2 ≤ G.degree (TC.mvP G (TC.mvP G x 0) 0) := by omega
          cases hz : O (TC.mvP G (TC.mvP G (TC.mvP G x 0) 0) 1) with
          | some l =>
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
              TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d2, d2', hy2,
              lc2, d3, d3', hz]
          | none =>
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hs, hw, hsl, TC.ws_getS,
              TC.ws_setS, TC.ws_setS_s, FF.sfRec, FF.swalk, eN, hx, d0, d0', hy, lc, d2, d2', hy2,
              lc2, d3, d3', hz]

/-- The occupancy of a round depends only on who is settled where. -/
theorem FF.sf_occ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hQ : TC.PsQ R t) : FF.occAt R (t + 1) = FF.occAt R t := by
  have e : FF.SettledAt R (t + 1) = FF.SettledAt R t := by
    funext j x
    unfold FF.SettledAt
    rw [(hQ j).1]
    exact propext (and_congr_right fun h1 => by rw [(hQ j).2.2 h1])
  funext x
  unfold FF.occAt
  rw [e]

/-- With no designated forward member, the future tree shows the settled agents of the round. -/
theorem FF.sf_wkO {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hnd : ∀ j, ¬ TC.DesigF R t j) : TC.wkO R t home = FF.occAt R t := by
  funext x
  unfold FF.occAt
  split_ifs with hex
  · obtain ⟨h1, hp⟩ := Classical.choose_spec hex
    have e := TC.wk_O_eq R t home h.homes.1 _ (Or.inl h1)
    rw [← h.tree.1 _ h1, hp] at e
    exact e
  · cases hO : TC.wkO R t home x with
    | none => rfl
    | some l =>
      obtain ⟨b, hb, hh, -⟩ := TC.wk_O_some R t home x l hO
      rcases hb with h1 | hD
      · exact absurd ⟨b, h1, (h.tree.1 b h1).trans hh⟩ hex
      · exact absurd hD (hnd b)

theorem FF.sf_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.jport = o.r.jport := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

/-- A member in stage `RET` or `DEC` that has not executed keeps its probe port. -/
theorem FF.sf_jp (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage = 3 ∨ me.r.stage = 4) (h0 : (stepMember deg revN me os).reg.stage ≠ 0) :
    (stepMember deg revN me os).reg.jport = me.r.jport := by
  have h2f : (me.r.stage == 2) = false := by rcases hs with e | e <;> simp [e]
  revert h0
  unfold stepMember
  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals intro h0
  all_goals first
    | rfl
    | exact FF.sf_oreg _ _ _ _ _
    | (rcases TC.wq_exec me with e | e
       · exact absurd e h0
       · rw [e])
    | (exfalso; omega)

/-- What the raw record of member `i` (owner `o` of its head) says at round `T`: its port is the entry
`job - 1` of the probe order, and its record, completed by the rest of the static walk while it is
out, is the one of `FF.swalk`. -/
def FF.SfG {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ) (H : Fin k → Fin n)
    (i o : Fin k) : Prop :=
  (decode (R.lt T i).reg).jport = (probeOrder (R.G.degree (H o)) (sh_revOf (R.G.rev (H o)))
      (decode (R.lt T o).reg)).getD ((decode (R.lt T i).reg).job - 1) 0 ∧
  FF.sfRec (FF.swalk R.G (FF.occAt R T) (TC.mvP R.G (H o) (decode (R.lt T i).reg).jport))
    (if (decode (R.lt T i).reg).stage = 2 then TC.swalk R T H 14 (R.pos T i) (decode (R.lt T i).reg)
      else decode (R.lt T i).reg)

/-- **The raw scout records**, in stages `2`, `3` and (before the acknowledgement) `4`. -/
def FF.SfInv {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) : Prop :=
  ∀ i o, IsMember R T i → (decode (R.lt T i).reg).mode = 0 →
    ((decode (R.lt T i).reg).stage = 2 ∨ (decode (R.lt T i).reg).stage = 3 ∨
      ((decode (R.lt T i).reg).stage = 4 ∧ ¬ TC.Acked R T i)) →
    0 < (decode (R.lt T i).reg).job → R.lab o = (decode (R.lt T i).reg).head → FF.SfG R T H i o

/-- A member in stage `RET`/`DEC` that keeps its probe fields in a quiet round. -/
theorem FF.sf_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hI : FF.SfInv R t home)
    (hQ : TC.PsQ R t) (i o : Fin k) (hi : IsMember R t i)
    (hm : (decode (R.lt t i).reg).mode = 0) (hF : TC.PsF R t i)
    (hjp : (decode (R.lt (t + 1) i).reg).jport = (decode (R.lt t i).reg).jport)
    (hst : (decode (R.lt t i).reg).stage = 3 ∨
      ((decode (R.lt t i).reg).stage = 4 ∧ ¬ TC.Acked R t i))
    (hst' : (decode (R.lt (t + 1) i).reg).stage ≠ 2)
    (hjob' : 0 < (decode (R.lt (t + 1) i).reg).job)
    (hlo' : R.lab o = (decode (R.lt (t + 1) i).reg).head) :
    FF.SfG R (t + 1) (TC.nextHome R (t + 1) home) i o := by
  obtain ⟨ej, ek, eL, eA, eM, eh, -⟩ := hF
  have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans eh
  obtain ⟨o', hlo'', hoT, -⟩ := h.mode.1 i hi hm
  obtain rfl : o' = o := R.hlab (hlo''.trans hlo.symm)
  have hro := h.mode.2.1 i hi hm (by rcases hst with e | ⟨e, -⟩ <;> omega) o' hlo''
  obtain ⟨g1, g2⟩ := hI i o' hi hm (Or.inr hst) (ej ▸ hjob') hlo''
  rw [ite_eq_right (by rcases hst with e | ⟨e, -⟩ <;> omega)] at g2
  obtain ⟨e1, e2⟩ := TC.ws_order R hroot hinit ht h hQ o' hoT hro
  unfold FF.SfG
  rw [ite_eq_right hst', e2, ej, hjp, FF.sf_occ R hQ, e1]
  exact ⟨g1, FF.sf_congr g2 ek eL eA eM⟩

/-- **A walking scout** takes one step of its static walk. -/
theorem FF.sf_walk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hI : FF.SfInv R t home)
    (i o : Fin k) (hi : IsMember R t i) (h2 : (decode (R.lt t i).reg).stage = 2)
    (hreg : decode (R.lt (t + 1) i).reg = finish D k (walk (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg)
    (hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D (walk (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i))).move))
    (hm' : (decode (R.lt (t + 1) i).reg).mode = 0)
    (hjob' : 0 < (decode (R.lt (t + 1) i).reg).job)
    (hlo' : R.lab o = (decode (R.lt (t + 1) i).reg).head) :
    FF.SfG R (t + 1) (TC.nextHome R (t + 1) home) i o := by
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  have hB8 : 8 ≤ k + D + 8 := by omega
  have hDB : D ≤ k + D + 8 := by omega
  have hvw : viewOf (R.lt t i) = ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val,
      decode (R.lt t i).reg⟩ := rfl
  rw [hvw] at hreg hpos
  obtain ⟨-, -, wm, wh, -, -, wj, -⟩ := TC.js_walk (R.G.degree (R.pos t i))
    (sh_revOf (R.G.rev (R.pos t i))) ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val,
      decode (R.lt t i).reg⟩ (sh_osOf (coLights (R.pos t) (R.lt t) i)) h2
  have hsh := h.scout.2 i hi h2
  have hsl1 : 1 ≤ (decode (R.lt t i).reg).slen ∧ (decode (R.lt t i).reg).slen ≤ 5 := by
    rcases hsh with ⟨-, a, -⟩ | ⟨-, ⟨-, a⟩ | ⟨-, a | a⟩⟩ | ⟨-, ⟨-, a⟩ | ⟨-, a | a⟩⟩ | ⟨-, a, b⟩ <;> omega
  obtain ⟨-, wjp⟩ := TC.ws_walk_keep (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    ((R.lt t i).label.getD 0) (R.lt t i).mem.data.val (decode (R.lt t i).reg)
    (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by omega)
  have hlab : ∀ s ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), s.lab ≤ k + D + 8 := by
    intro s hs
    obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t i s hs
    rw [TC.rm_lab]
    have := R.hlabk a
    omega
  have hPB := TC.ws_walk_pb (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    ((R.lt t i).label.getD 0) (R.lt t i).mem.data.val (decode (R.lt t i).reg)
    (sh_osOf (coLights (R.pos t) (R.lt t) i)) (k + D + 8) (TC.pb_of _ _ (hsc i)) hlab
    (fun p => TC.ws_rev_le _ _ _ hDB) hB8 (by omega)
  have hb := TC.rm_le _ _ (hsc i)
  have hjpB : (decode (R.lt t i).reg).jport ≤ k + D + 8 := hsc i _ (by simp [Reg.toList])
  have hm : (decode (R.lt t i).reg).mode = 0 := by
    rw [hreg, (TC.js_fin D k _).2.1, wm] at hm'
    change min (decode (R.lt t i).reg).mode (k + D + 8) = 0 at hm'
    omega
  have hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
    rw [hreg, (TC.js_fin D k _).2.2.2.2.1, wh]
    exact min_eq_left hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hj' : (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job := by
    rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1, wj]; exact min_eq_left hb.1
  have hjp' : (decode (R.lt (t + 1) i).reg).jport = (decode (R.lt t i).reg).jport := by
    rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.1, wjp]; exact min_eq_left hjpB
  have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans hhd
  obtain ⟨hQ, hnd, hnd', eh, eo, -⟩ := TC.ws_carry R hroot hinit ht h i o hi hm (Or.inr h2) hlo
  obtain ⟨g1, g2⟩ := hI i o hi hm (Or.inl h2) (hj' ▸ hjob') hlo
  rw [ite_eq_left h2] at g2
  have hPE0 := TC.ws_fin_pe _ hPB
  rw [← hreg] at hPE0
  unfold FF.SfG
  rw [eo, hj', hjp', FF.sf_occ R hQ, eh]
  refine ⟨g1, ?_⟩
  have e0 : (if (decode (R.lt (t + 1) i).reg).stage = 2 then
      TC.swalk R (t + 1) (TC.nextHome R (t + 1) home) 14 (R.pos (t + 1) i)
        (decode (R.lt (t + 1) i).reg) else decode (R.lt (t + 1) i).reg) =
      TC.swalk R (t + 1) (TC.nextHome R (t + 1) home) 14 (R.pos (t + 1) i)
        (decode (R.lt (t + 1) i).reg) := by
    split_ifs with hs
    · rfl
    · exact (TC.swalk_stop R _ _ 14 _ _ hs).symm
  rw [e0, TC.wk_swalk_congr R t (t + 1) home (TC.nextHome R (t + 1) home)
    (TC.ws_hocc R h hQ hnd hnd')]
  by_cases hw4 : (decode (R.lt t i).reg).wph = 4
  · have e14 : TC.swalk R t home 14 (R.pos t i) (decode (R.lt t i).reg) =
        decode (R.lt t i).reg := by
      show TC.swalk R t home (13 + 1) _ _ = _
      rw [TC.swalk, ite_eq_right (fun hc => hc.2 hw4)]
    have e14' : TC.swalk R t home 14 (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg) =
        decode (R.lt (t + 1) i).reg := by
      show TC.swalk R t home (13 + 1) _ _ = _
      rw [TC.swalk, ite_eq_right]
      rintro ⟨hs2, hw⟩
      apply hw
      rw [← hPE0.2.1]
      exact TC.ws_walk_w4 _ _ _ _ _ _ hw4 (hPE0.1.trans hs2)
    rw [e14] at g2
    rw [e14']
    obtain ⟨e1, e2, e3, e4⟩ := TC.wq_walk4 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) hw4
    obtain ⟨-, -, -, -, -, -, -, -, -, -, p1, p2, p3, p4⟩ := hPE0
    exact FF.sf_congr g2 (p1.symm.trans e1) (p2.symm.trans e2) (p3.symm.trans e3) (p4.symm.trans e4)
  · have hS := TC.wk_walk_S (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      ((R.lt t i).label.getD 0) 0 (R.lt t i).mem.data.val 2 (decode (R.lt t i).reg)
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) (TC.setAt R t home (R.pos t i))
      (TC.wq_setAt_head R h hnd i hi)
    rw [hS.2] at hpos
    rw [hS.1] at hPE0
    have e14 : TC.swalk R t home 14 (R.pos t i) (decode (R.lt t i).reg) =
        TC.swalk R t home 13 (R.pos (t + 1) i) (walk (R.G.degree (R.pos t i))
          (sh_revOf (R.G.rev (R.pos t i))) ⟨0, 2, decode (R.lt t i).reg⟩
          (TC.setAt R t home (R.pos t i))).reg := by
      show TC.swalk R t home (13 + 1) _ _ = _
      rw [TC.swalk, ite_eq_left ⟨h2, hw4⟩, hpos]
    rw [e14, ← TC.ws_stab R t home 13 _ _ (le_trans (TC.ws_mu_le _) (by omega))] at g2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, p1, p2, p3, p4⟩ :=
      TC.ws_swalkPE R t home 14 (R.pos (t + 1) i) _ _ hPE0
    exact FF.sf_congr g2 p1.symm p2.symm p3.symm p4.symm

/-- **The raw scout records after one round.** -/
theorem FF.sf_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hI : FF.SfInv R t home) : FF.SfInv R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro i o hi' hm' hst' hjob' hlo'
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  obtain ⟨out, hout, hreg, hrol, hpos⟩ := TC.rm_act R h.basic i
  have hom : out.reg.mode = 0 := by rw [hreg, (TC.js_fin D k _).2.1] at hm'; omega
  have hoj : 0 < out.reg.job := by
    rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1] at hjob'; omega
  have hjpB : (decode (R.lt t i).reg).jport ≤ k + D + 8 := hsc i _ (by simp [Reg.toList])
  have hstg := (TC.js_fin D k out.reg).1
  rw [← hreg] at hstg
  -- in stages `2`, `3` the agent was a member at `t`
  have mem : out.reg.stage ≠ 4 → IsMember R t i := by
    intro hn4
    rcases hout with rfl | hc
    · unfold IsMember at hi' ⊢; rw [hrol] at hi'; exact hi'
    · by_contra hn
      have h1 : (viewOf (R.lt t i)).role = 1 := by
        have := h.basic.2.1 i
        have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
        unfold IsMember at hn
        show (R.lt t i).mem.data.val = 1
        omega
      rw [TC.rm_step_set _ _ _ _ h1] at hc
      by_cases hro : (stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role = 1
      · rw [hc, hro] at hrol; unfold IsMember at hi'; omega
      · have := TC.wq_settled_stage _ _ _ _ hro
        rw [← hc] at this
        exact hn4 this
  -- a scout that keeps its register and its node
  have kept : IsMember R t i → decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg →
      R.pos (t + 1) i = R.pos t i → ((decode (R.lt t i).reg).stage = 2 ∨
        (decode (R.lt t i).reg).stage = 3) →
      FF.SfG R (t + 1) (TC.nextHome R (t + 1) home) i o := by
    intro hi ek ep hs
    have hm : (decode (R.lt t i).reg).mode = 0 := by rw [← ek]; exact hm'
    rcases hs with h2 | h3
    · have hlo : R.lab o = (decode (R.lt t i).reg).head := by rw [← ek]; exact hlo'
      obtain ⟨hQ, hnd, hnd', eh, eo, -⟩ := TC.ws_carry R hroot hinit ht h i o hi hm (Or.inr h2) hlo
      obtain ⟨g1, g2⟩ := hI i o hi hm (Or.inl h2) (by rw [← ek]; exact hjob') hlo
      unfold FF.SfG
      rw [ek, ep, eo, FF.sf_occ R hQ, eh, TC.wk_swalk_congr R t (t + 1) home
        (TC.nextHome R (t + 1) home) (TC.ws_hocc R h hQ hnd hnd')]
      exact ⟨g1, g2⟩
    · have hF : TC.PsF R t i := by
        unfold TC.PsF
        rw [ek]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact FF.sf_keep R hroot hinit ht h hI (TC.ps_core3 R h i hi h3 hm).1 i o hi hm hF
        (by rw [ek]) (Or.inl h3) (by rw [ek]; omega) hjob' hlo'
  rcases hst' with h2' | h3' | ⟨h4', hnA'⟩
  · have hos : out.reg.stage = 2 := by omega
    have hi := mem (by omega)
    rcases hout with rfl | hc
    · exact kept hi (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) (by rw [hpos]; rfl)
        (Or.inl hos)
    rw [TC.rm_step_mem _ _ (viewOf (R.lt t i)) _ hi] at hc
    have hos' := hos
    have hoj' := hoj
    rw [hc] at hos' hoj'
    rcases TC.ws_cls _ _ _ _ (Or.inr hos') hoj' with e | ⟨hs0, -⟩ | ⟨hs1, e⟩ | ⟨h2, e⟩
    · rw [e] at hc
      subst hc
      exact kept hi (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) (by rw [hpos]; rfl)
        (Or.inl hos)
    · exfalso
      have hr1 : out.role ≠ 1 := by rw [← hrol]; unfold IsMember at hi'; omega
      rcases TC.js_jc (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by rw [← hc]; exact hr1) (by rw [← hc]; exact hom)
        (by rw [← hc]; omega) (by rw [← hc]; omega) with ⟨-, -, v, -, -, hs1', -⟩ | ⟨-, hS, -⟩
      · omega
      · omega
    · -- a scout leaves (stage `1` to `2`)
      change (decode (R.lt t i).reg).stage = 1 at hs1
      have hoR : out.reg = { push (decode (R.lt t i).reg) (sh_revOf (R.G.rev (R.pos t i))
          (decode (R.lt t i).reg).jport) with stage := 2, wph := 1 } := by rw [hc, e]; rfl
      have hoM : out.move = some (decode (R.lt t i).reg).jport := by rw [hc, e]; rfl
      obtain ⟨sl0, -, -⟩ := h.scout.1 i hi hs1
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := TC.ws_p1f (decode (R.lt t i).reg)
        (sh_revOf (R.G.rev (R.pos t i)) (decode (R.lt t i).reg).jport)
      have hm : (decode (R.lt t i).reg).mode = 0 := by rw [hoR, p3] at hom; exact hom
      have hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
        rw [hreg, (TC.js_fin D k _).2.2.2.2.1, hoR, p5]
        exact min_eq_left (TC.rm_le _ _ (hsc i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hjp' : (decode (R.lt (t + 1) i).reg).jport = (decode (R.lt t i).reg).jport := by
        rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, p6]; exact min_eq_left hjpB
      have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans hhd
      obtain ⟨-, -, hnd', eh, -, hho⟩ := TC.ws_carry R hroot hinit ht h i o hi hm (Or.inl hs1) hlo
      have hbase : home o = R.pos t i := by
        rw [hho]; unfold TC.baseOf; rw [ite_eq_right (by omega)]
      have h' := TC.cert_succ R hroot hinit ht h
      refine ⟨(h'.swk.2 i o hi' hm' (Or.inr h2') hjob' hlo').1, ?_⟩
      have hx : R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).jport := by
        rw [hpos, hoM]; rfl
      rw [ite_eq_left h2', hjp', eh, hbase, ← hx, TC.wk_bridge, FF.sf_wkO R h' hnd']
      refine FF.sf_start _ _ _ _ h2' ?_ ?_
      · rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, p2]; omega
      · rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, p7, sl0]; omega
    · rw [hc, e] at hreg hpos
      exact FF.sf_walk R hroot hinit ht h hI i o hi h2 hreg hpos hm' hjob' hlo'
  · have hos : out.reg.stage = 3 := by omega
    have hi := mem (by omega)
    rcases hout with rfl | hc
    · exact kept hi (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) (by rw [hpos]; rfl)
        (Or.inr hos)
    rw [TC.rm_step_mem _ _ (viewOf (R.lt t i)) _ hi] at hc
    rcases TC.ps_cls3 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by rw [← hc]; exact hos)
        (by rw [← hc]; exact hom) with ⟨h3, e⟩ | ⟨h2, e⟩ | hj0
    · rw [e] at hc
      subst hc
      exact kept hi (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) (by rw [hpos]; rfl)
        (Or.inr hos)
    · rw [hc, e] at hreg hpos
      exact FF.sf_walk R hroot hinit ht h hI i o hi h2 hreg hpos hm' hjob' hlo'
    · rw [← hc] at hj0; omega
  · unfold TC.Acked at hnA'
    push Not at hnA'
    obtain ⟨o1, -, hl1, -, hne1⟩ := hnA'
    obtain rfl : o1 = o := R.hlab (hl1.trans hlo'.symm)
    have hs4 : out.reg.stage = 4 := by omega
    obtain ⟨hi, hst, hmi, hhd, -, -⟩ := TC.rm_key R h i out hout hreg hrol hi' hs4 hom o1 hlo' hne1
    have hhead : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.1, hhd]
      exact min_eq_left (TC.rm_le _ _ (hsc i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hjp' : (decode (R.lt (t + 1) i).reg).jport = (decode (R.lt t i).reg).jport := by
      have e : out.reg.jport = (decode (R.lt t i).reg).jport := by
        rcases hout with rfl | hc
        · rfl
        · rw [TC.rm_step_mem _ _ (viewOf (R.lt t i)) _ hi] at hc
          rw [hc]
          exact FF.sf_jp _ _ _ _ hst (by rw [← hc]; omega)
      rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.1, e]; exact min_eq_left hjpB
    rcases hst with h3 | h4
    · obtain ⟨hQ, hF⟩ := TC.ps_core3 R h i hi h3 hmi
      exact FF.sf_keep R hroot hinit ht h hI hQ i o1 hi hmi hF hjp' (Or.inl h3) (by omega) hjob' hlo'
    · obtain ⟨hnA, hQ, hF⟩ := TC.ps_core4 R hroot h i o1 hi' h4' hne1 hi h4 hmi
        (hlo'.trans hhead)
      exact FF.sf_keep R hroot hinit ht h hI hQ i o1 hi hmi hF hjp' (Or.inr ⟨h4, hnA⟩) (by omega)
        hjob' hlo'

/-- The certificate and the raw scout records at every round after the start phase. -/
theorem FF.sf_after {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hpre : ∀ s ≤ t0, Inv R s)
    (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc ∧ FF.SfInv R t home := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨_, _, TC.cert_init R hroot hpre hinit, fun i o _ _ hst => ?_⟩
    exfalso
    have hs0 : (decode (R.lt t0 i).reg).stage = 0 := by
      rcases TC.init_cases R hinit i with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
    omega
  | succ t ht ih =>
    obtain ⟨home, disc, h, hI⟩ := ih
    exact ⟨_, _, TC.cert_succ R hroot hinit ht h, FF.sf_succ R hroot hinit ht h hI⟩

/-- At a full DFS barrier every member is in stage `RET` or `DEC` (from the certificate). -/
theorem FF.sf_all34 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k)
    (hw : FF.FullBarrier R t w) : ∀ j, IsMember R t j →
      (decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4 := by
  classical
  obtain ⟨hwm, hw3, hw0, -, hcard⟩ := hw
  rcases (TC.rm_g1P23 R h w hwm hw3 hw0).2 with hall | hc
  · exact hall
  · intro j hj
    have hsub : (Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧
        ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
        ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))) ⊆
        Finset.univ.filter (fun j => IsMember R t j) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.2.1
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq (by convert hc.trans hcard.symm))
    have hjm : j ∈ Finset.univ.filter (fun j => IsMember R t j) := by simpa using hj
    rw [← heq] at hjm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjm
    exact hjm.2.2

/-- **Scouts at a full barrier** (I4, I5). -/
theorem FF.scoutFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (w : Fin k) (hgood : ∀ s ≤ t, Good R s)
    (hw : FF.FullBarrier R t w) : FF.ScoutFacts R t w := by
  classical
  have _ := hgood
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
  have htt : Nat.find hex ≤ t := by
    by_contra hlt
    have hs3 : (viewOf (R.lt t w)).r.stage = 3 := hw.2.1
    rcases (hpre t (by omega)).2 w with e | e
    · rw [e] at hs3; simp at hs3
    · rw [e, tgtView_stage] at hs3; omega
  obtain ⟨home, disc, h, hI⟩ := FF.sf_after R hroot hpre hinit t htt
  have hall := FF.sf_all34 R h w hw
  obtain ⟨hwm, hw3, hw0, -, -⟩ := hw
  intro v hv m hm hjob
  obtain ⟨o, rfl, hpo, hlo, -⟩ := TC.js_find_agent R t w _ v hv
  have hro := h.mode.2.1 w hwm hw0 (by omega) o hlo
  have hgrp := (TC.rm_g1P23 R h w hwm hw3 hw0).1
  obtain ⟨-, hph⟩ := TC.rm_pos_home R h o _ hlo hro (fun j hj => ⟨hall j hj, hgrp j hj⟩)
  have hho : home o = R.pos t w := hph.symm.trans hpo
  obtain ⟨hm0, hmh⟩ := hgrp m hm
  have hlm : R.lab o = (decode (R.lt t m).reg).head := hlo.trans hmh.symm
  have hst : (decode (R.lt t m).reg).stage = 3 ∨
      ((decode (R.lt t m).reg).stage = 4 ∧ ¬ TC.Acked R t m) := by
    rcases hall m hm with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e, TC.rm_notAcked R h w m hwm hw3 hm e hm0⟩
  obtain ⟨g1, g2⟩ := hI m o hm hm0 (Or.inr hst) hjob hlm
  obtain ⟨a, b⟩ := h.jobx m o hm hm0 (Or.inr (Or.inr hst)) hlm
  have hlen : (decode (R.lt t m).reg).job - 1 < (probeOrder (R.G.degree (home o))
      (sh_revOf (R.G.rev (home o))) (decode (R.lt t o).reg)).length := by
    rcases Nat.lt_or_ge ((decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab m)).card)
        (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).length with c | c
    · have := a (by convert c)
      have e : (decode (R.lt t m).reg).job = (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab m)).card + 1 := by
        convert this
      omega
    · have := b (by convert c)
      omega
  have hdeg := TC.sc_probeOrder_lt hlen
  rw [← g1] at hdeg
  rw [ite_eq_right (by rcases hst with e | ⟨e, -⟩ <;> omega)] at g2
  rw [hho] at g1 g2 hdeg
  exact ⟨g1.symm, hdeg, g2⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
