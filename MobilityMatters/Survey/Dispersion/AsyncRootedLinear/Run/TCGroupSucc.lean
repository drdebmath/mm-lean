module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeRecJ
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCGroupCore
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRetGrpSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCDfsPosSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTgtSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRetDesSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clauses `GroupOk`, `DecCountOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: the group fields and the member count during DEC.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 32 clauses
after the fifth extension ruling of 15 Dec 05:45 on #3722 (clauses 29-31 `TgtOk`, `RetStopOk`, `RetDesOk`
added for fragments E, G, H, F; clauses 21-28 added 14 Dec 23:43; earlier: 16 clauses after
the restub ruling of 14 Dec); the hypothesis `h` now carries all of them).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `GroupOk` holds at round `t + 1` | `TC.group_succ` | from `TC.group_succ_core` (subtask #3941, `Run/TCGroupCore.lean`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DecCountOk` holds at round `t + 1` | `TC.count_succ` | from `TC.count_succ_core` (subtask #3941) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetGrpOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.retGrp_succ` | from `TC.retGrp_succ_core` (subtask #3942, `Run/TCRetGrpSucc.lean`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetRecOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.retRec_succ` | from `TC.retRec_succ_core` (subtask #3942) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DfsPosOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.dfsPos_succ` | from `TC.dfsPos_succ_core` (subtask #3943, `Run/TCDfsPosSucc.lean`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `TgtOk` holds at round `t + 1` (clause added 15 Dec 05:45) | `TC.tgt_succ` | from `TC.tgt_succ_core` (subtask #3944, `Run/TCTgtSucc.lean`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetStopOk` holds at round `t + 1` (clause added 15 Dec 05:45) | `TC.retStop_succ` | PROVED (kept records by `RetStopOk` at `t`; fresh ones are `decideRet`'s kind `6`, `TC.gs_dret6`, with the group size kept, `TC.gs_gsz`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RetDesOk` holds at round `t + 1` (clause added 15 Dec 05:45) | `TC.retDes_succ` | from `TC.retDes_succ_core` (subtask #3945, `Run/TCRetDesSucc.lean`) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Helpers (Retrace stop records) -/

/-- `decideRet`'s stop record: no designee, DFS mode next, the group size kept. -/
theorem TC.gs_dret6 (o : View) (ms : List View) (mode carry G : ℕ)
    (h6 : (decideRet o ms mode carry G).kind = 6) :
    (decideRet o ms mode carry G).new = 0 ∧ (decideRet o ms mode carry G).mode' = 0 ∧
      (decideRet o ms mode carry G).g' = G := by
  unfold decideRet at h6 ⊢
  dsimp only at h6 ⊢
  split_ifs at h6 ⊢ <;> simp_all

/-- A Retrace member in stage `0` keeps its group size for one round. -/
theorem TC.gs_gsz {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hs0 : (decode (R.lt t i).reg).stage = 0) :
    (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz := by
  have hsc := TC.rj_bd h i
  by_cases ha : i ∈ R.act t
  swap
  · rw [(R.hidle t i ha).2]
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hi with h2 | h3
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h3]
  have hB : min (decode (R.lt t i).reg).gsz (k + D + 8) = (decode (R.lt t i).reg).gsz :=
    min_eq_left (hsc _ (by simp [Reg.toList]))
  rw [hdec, (TC.rj_fin D k out.reg).2.2.2.1]
  have h2 : (viewOf (R.lt t i)).r.stage ≠ 2 := by
    change (decode (R.lt t i).reg).stage ≠ 2; omega
  have hm' : (viewOf (R.lt t i)).r.mode ≠ 0 := by
    change (decode (R.lt t i).reg).mode ≠ 0; exact hm
  have ev : (viewOf (R.lt t i)).r = decode (R.lt t i).reg := rfl
  rcases TC.rj_ret (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hm' h2 with
    hk | ⟨-, -, o, -, -, he⟩ | ⟨hs, -, -⟩
  · rw [hstep] at hk; rw [hk]; dsimp only; rw [ev]; exact hB
  · rw [hstep] at he; rw [he]; dsimp only [withDec]; rw [ev]; exact hB
  · exfalso; change (decode (R.lt t i).reg).stage = 4 at hs; omega

/-- **`GroupOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.group_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.GroupOk R (t + 1) :=
  TC.group_succ_core R hroot hinit ht h

/-- **`DecCountOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.count_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DecCountOk R (t + 1) :=
  TC.count_succ_core R hroot hinit ht h

/-- **`RetGrpOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.retGrp_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetGrpOk R (t + 1) :=
  TC.retGrp_succ_core R hroot hinit ht h

/-- **`RetRecOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.retRec_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetRecOk R (t + 1) :=
  TC.retRec_succ_core R hroot hinit ht h

/-- **`DfsPosOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.dfsPos_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DfsPosOk R (t + 1) :=
  TC.dfsPos_succ_core R hroot hinit ht h

/-- **`TgtOk` after one round** (fifth extension, ruling of 15 Dec 05:45): a move record held in `DEC` does not target its own node. Kept records keep their node and target; a fresh forward record targets an unvisited node (`ProbeOk`) from a visited one, backtrack/Retrace-up the parent's home (`OwnTree` I3, `HomesOk`, `DiscOk`), Retrace-down a child's home (I4 or `CarryOk`). -/
theorem TC.tgt_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.TgtOk R (t + 1) :=
  TC.tgt_succ_core R hroot hinit ht h

/-- **`RetStopOk` after one round** (fifth extension, ruling of 15 Dec 05:45): a Retrace stop record is `decideRet`'s kind `6` (`dnew = 0`, `dmode = 0`, `dG = gsz`); the register is frozen in `DEC` (executing kind `6` is the identity). -/
theorem TC.retStop_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetStopOk R (t + 1) := by
  intro i hi' hs' hm' hk'
  by_cases h1 : (R.lt t i).mem.data.val = 1
  · exact absurd (TC.rj_set_mem h i h1 hi') hm'
  have hi : IsMember R t i := by
    have := h.basic.2.1 i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember; omega
  have hsc := TC.rj_bd h i
  rcases TC.rj_mem h i hi with ⟨he, -, -⟩ | h1' | ⟨-, hm0⟩ | ⟨-, -, -, -, -, -, hs0, -⟩ |
      ⟨hm0, hs0, -, -, o, -, -, -, -, -, hrec⟩
  · rw [he] at hs' hm' hk' ⊢
    exact h.rstop i hi hs' hm' hk'
  · exfalso; unfold IsMember at hi'; omega
  · exact absurd hm0 hm'
  · omega
  · have hg := TC.gs_gsz h i hi hm0 hs0
    have hB : min (decode (R.lt t i).reg).gsz (k + D + 8) = (decode (R.lt t i).reg).gsz :=
      min_eq_left (hsc _ (by simp [Reg.toList]))
    generalize hd : decideRet (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
      (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz = d at hrec
    simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at hrec
    obtain ⟨r1, -, r3, -, r5, -, r7, -⟩ := hrec
    have hk6 : d.kind = 6 := by
      rw [hk'] at r1
      have : min d.kind (k + D + 8) = 6 := r1.symm
      omega
    obtain ⟨e1, e2, e3⟩ := TC.gs_dret6 _ _ _ _ _ (hd ▸ hk6)
    rw [hd] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [r3, e1]; simp
    · rw [r7, e2]; simp
    · rw [r5, e3, hg, hB]

/-- **`RetDesOk` after one round** (fifth extension, ruling of 15 Dec 05:45): the designee of a Retrace record stands at its node: `decideRet` picks it among the members at the node, a DEC member there cannot execute while the decider is in stage `0`, and the designee leaves only by settling. -/
theorem TC.retDes_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.RetDesOk R (t + 1) :=
  TC.retDes_succ_core R hroot hinit ht h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
