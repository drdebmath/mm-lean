module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# A Retrace-up decision towards a previous sibling leaves through a valid non-loop port

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 5/6] (rule verification) | `macroMove_ret_sibPort` | PROVED (from `TC.Cert`, incl. `TC.ParPortOk`; the stub hypotheses `hbasic`, `hgroup`, `howner`, `hprior`, `ho`, `hcnt` are not used) |
| (helper) every `mode`/`dmode` of a run of `rootedRule` is at most `2` | `rsModeOk`, `rs_step`, `rs_run` | DEFINED / PROVED |
| (helper) `TC.Cert` on every round from the given end `t0` of the start phase | `retSib_cert` | PROVED (an application of `TC.cert_from`, `Run/TraversalCertificate.lean`) |
| (helper) the statement from `TC.Cert` (OwnMode J1 `CarryOk`, I3, DiscOk, HomesOk) and the validity of parent ports (`hval`, supplied by `TC.Cert.port` = `TC.ParPortOk`) | `macroMove_ret_sibPort_of` | PROVED |

Piece of hub task 3633 (`macroMove_fresh_retrace`, Run/MacroMoveRetrace.lean). The member `i`
decides in stage `ARR` (`0`) of a Retrace step (mode `1` down, `2` up) at a full group, with
`decideRet o ms mode carry gsz`, `o` the minimum-label settled agent at its node. Route: the sibling port provenance: in mode 2 (up) the group's `carry` is the `sib` of the child owner it came from (`decideRet` kind 5, `carry' := o.r.sib`, executed with `dcarry`); `sib` was set at the child's creation to its parent's `last` (`stepMember`, `sib := o.r.last`), i.e. `p + 1` for an earlier forward port `p` at the parent node, valid and non-loop by `hprior`. The group stands at the parent node, which the up move entered through the child's `pPort`.
Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule


/-- The mode fields are at most `2` (`0` DFS, `1` Retrace down, `2` Retrace up). -/
def rsModeOk (r : Reg) : Prop := r.mode ≤ 2 ∧ r.dmode ≤ 2

theorem rs_setS (r : Reg) (i q : ℕ) : (setS r i q).mode = r.mode ∧ (setS r i q).dmode = r.dmode := by
  unfold setS; split <;> exact ⟨rfl, rfl⟩

theorem rs_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.mode = me.r.mode ∧ (walk deg revN me os).reg.dmode = me.r.dmode := by
  unfold walk
  dsimp only
  split <;> (try split) <;> (try split_ifs) <;>
    simp [push, (rs_setS _ _ _).1, (rs_setS _ _ _).2]

theorem rs_dfs (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).mode' ≤ 1 ∧ (decideDfs deg revN o ms G).oreg.mode = o.r.mode ∧
      (decideDfs deg revN o ms G).oreg.dmode = o.r.dmode := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

theorem rs_ret (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).mode' ≤ 2 := by
  unfold decideRet
  dsimp only
  split_ifs <;> simp

theorem rs_execute (me : View) (h : rsModeOk me.r) : rsModeOk (execute me).reg := by
  unfold execute rsModeOk at *
  dsimp only
  split_ifs <;> simp [homeOnly, clearDec, clearScout] <;> omega

theorem rs_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h : rsModeOk me.r) :
    rsModeOk (stepMember deg revN me os).reg := by
  have hw := rs_walk deg revN me os
  unfold stepMember
  dsimp only
  split
  · unfold rsModeOk; rw [hw.1, hw.2]; exact h
  · split
    · split
      · split_ifs <;> simp [rsModeOk, clearScout] <;> exact h
      · split_ifs <;> simp [rsModeOk, push, (rs_setS _ _ _).1, (rs_setS _ _ _).2] <;> exact h
      · split_ifs <;> simp only [rsModeOk, withDec] <;> first | exact h | exact ⟨h.1, le_trans (rs_dfs _ _ _ _ _).1 (by norm_num : (1:ℕ) ≤ 2)⟩
      · split_ifs
        · have := rs_dfs deg revN me (List.filter isMem (me :: os)) me.r.gsz
          simp [rsModeOk, this.2.1, this.2.2]; exact h
        · exact rs_execute me h
        · exact h
      · exact rs_execute me h
      · exact h
    · split
      · exact h
      · split
        · split_ifs
          · simp [rsModeOk, withDec]; exact ⟨h.1, rs_ret _ _ _ _ _⟩
          · exact h
        · split_ifs
          · exact rs_execute me h
          · exact h
        · exact h

theorem rs_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h : rsModeOk me.r) :
    rsModeOk (step deg revN me os).reg := by
  unfold step
  split
  · unfold stepInit; dsimp only; split_ifs <;> simp [rsModeOk]
  · unfold stepSettled; dsimp only
    split
    · exact h
    · split_ifs
      · simp only [rsModeOk, withDec, clearScout]; exact ⟨by omega, le_trans (rs_dfs _ _ _ _ _).1 (by norm_num : (1:ℕ) ≤ 2)⟩
      · simp only [rsModeOk, (rs_dfs _ _ _ _ _).2.1, (rs_dfs _ _ _ _ _).2.2]; exact h
      · exact h
  · exact rs_stepMember _ _ _ _ h
  · exact rs_stepMember _ _ _ _ h
  · exact h

theorem rs_finish (D kk : ℕ) (r : Reg) (h : rsModeOk r) : rsModeOk (finish D kk r) := by
  cases r
  simp only [rsModeOk, finish, Reg.clamp, Reg.ofList, Reg.toList] at h ⊢
  simp
  omega

/-- **Modes stay in range**: along a run of `rootedRule`, every agent's `mode` and `dmode` are at
most `2` (written only by `decideDfs` (`≤ 1`), `decideRet` (`≤ 2`), `execute` (`mode := dmode`),
`homeOnly` and `stepInit` (`0`); every other step keeps them). -/
theorem rs_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, rsModeOk (decode (R.lt t i).reg) := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [R.hlt0 i]
    have : ({ rootedInit D with label := some (R.lab i) } : AMem rootedDs D).reg = encode {} := rfl
    rw [this, decode_encode]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ t ih =>
    intro i
    by_cases hi : i ∈ R.act t
    · have h : (R.lt (t + 1) i).reg = (rootedRule D (R.G.degree (R.pos t i))
          (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.reg :=
        (congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2).trans (sh_relabel_reg _ _)
      rw [h, sh_rule_reg, decode_encode]
      exact rs_finish _ _ _ (rs_step _ _ _ _ (ih i))
    · rw [(R.hidle t i hi).2]
      exact ih i

/-- The traversal certificate on every round from the given end `t0` of the start phase
(`TC.cert_from`). -/
theorem retSib_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc :=
  TC.cert_from R hroot hinit0

/-- **The statement from the certificate and the validity of the parent ports** (`hval`, the
clause requested for `TC.OwnTree` I3 by #3680/#3685): a mode-`2` member in stage `0` with a
positive `carry` stands at the home of a tree agent `a` (OwnMode J1), whose `CarryOk` gives a tree
child `c` of `a` with `pAt + 1 = carry`; I3 puts `home c` behind port `pAt` of `home a`, and homes of
distinct tree agents differ (HomesOk; `c ≠ a` by DiscOk). -/
theorem macroMove_ret_sibPort_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hval : ∀ c a, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par →
      R.lab a + 1 = (decode (R.lt t c).reg).par →
      ∃ hq : (decode (R.lt t c).reg).pAt < D, (decode (R.lt t c).reg).pAt < R.G.degree (home a) ∧
        (decode (R.lt t c).reg).pPort = (R.G.rev (home a) ⟨_, hq⟩).val)
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 0)
    (hmode : (decode (R.lt t i).reg).mode ≠ 0) (hm1 : (decode (R.lt t i).reg).mode ≠ 1)
    (hm2 : (decode (R.lt t i).reg).mode ≤ 2) (hcarry : 0 < (decode (R.lt t i).reg).carry) :
    ∃ hp : ((decode (R.lt t i).reg).carry - 1) < D,
      ((decode (R.lt t i).reg).carry - 1) < R.G.degree (R.pos t i) ∧
      R.G.nbr (R.pos t i) ⟨((decode (R.lt t i).reg).carry - 1), hp⟩ ≠ R.pos t i := by
  obtain ⟨a, hat, hha, -, hcy⟩ := hc.mode.2.2.2.1 i hmem hmode hst
  obtain ⟨c, hct, hcpar, hcpat⟩ := hcy (by omega) hcarry
  have hpar : 0 < (decode (R.lt t c).reg).par := by omega
  obtain ⟨a2, hla2, -, hca, -⟩ := hc.tree.2.2.1 c hct hpar
  have haa : a2 = a := R.hlab (by omega)
  subst haa
  obtain ⟨a3, hla3, hdisc⟩ := hc.disc.2 c hct hpar
  have ha3 : a3 = a2 := R.hlab (by omega)
  subst ha3
  have hne : home a3 ≠ home c := by
    intro he
    have := hc.homes.1 a3 c hat hct he
    subst this
    omega
  obtain ⟨hq, hdeg, -⟩ := hval c a3 hct hpar hla2
  have hl : (decode (R.lt t i).reg).carry - 1 = (decode (R.lt t c).reg).pAt := by omega
  rw [hl, ← hha]
  refine ⟨hq, hdeg, ?_⟩
  have hmv : TC.mvP R.G (home a3) (decode (R.lt t c).reg).pAt =
      R.G.nbr (home a3) ⟨_, hq⟩ := by simp [TC.mvP, toAct, hq, stepTo]
  rw [← hmv, ← hca]
  exact fun h => hne h.symm

open Classical in
theorem macroMove_ret_sibPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry))
    (howner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1))
    {t : ℕ} (ht : t0 ≤ t)
    (hprior : ∀ s, t0 ≤ s → s ≤ t → ∀ j, IsMember R s j →
      (decode (R.lt s j).reg).stage = 4 →
      (decode (R.lt s j).reg).dkind ≠ 6 ∧
      ((decode (R.lt s j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt s j).reg).dport < D,
          (decode (R.lt s j).reg).dport < R.G.degree (R.pos s j) ∧
            R.G.nbr (R.pos s j) ⟨(decode (R.lt s j).reg).dport, hp⟩ ≠ R.pos s j))
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 0)
    (hmode : (decode (R.lt t i).reg).mode ≠ 0) (o : View)
    (ho : ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).find? (fun v => v.lab ==
      ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).map (·.lab)).foldl min ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).headD (viewOf (R.lt t i))).lab))) = some o)
    (hcnt : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [0, 4].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz)
    (hm1 : (decode (R.lt t i).reg).mode ≠ 1) (hcarry : 0 < (decode (R.lt t i).reg).carry) :
    ∃ hp : ((decode (R.lt t i).reg).carry - 1) < D, ((decode (R.lt t i).reg).carry - 1) < R.G.degree (R.pos t i) ∧
      R.G.nbr (R.pos t i) ⟨((decode (R.lt t i).reg).carry - 1), hp⟩ ≠ R.pos t i := by
  -- the group, owner, prior-decision, owner-view and count hypotheses are not needed
  clear hbasic hgroup howner hprior ho hcnt
  obtain ⟨home, disc, hc⟩ := retSib_cert R hroot hinit t ht
  exact macroMove_ret_sibPort_of R hc hc.port i hmem hst hmode hm1 (rs_run R t i).1 hcarry

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
