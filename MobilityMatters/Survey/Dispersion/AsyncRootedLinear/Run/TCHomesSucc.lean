module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCWalkSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clauses `HomesOk`, `ProbeOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: homes, visited nodes and probe soundness.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 28 clauses
after the fourth extension ruling of 14 Dec 23:43 on #3722 (clauses 21-28 added; earlier: 16 clauses after
the restub ruling of 14 Dec); the hypothesis `h` now carries all of them).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `HomesOk` holds at round `t + 1` | `TC.homes_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `ProbeOk` holds at round `t + 1` | `TC.probe_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase; proof `TC.ps_probe`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `WalkOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.walk_succ` | PROVED (from `TC.walk_succ_core`, subtask #3986, `Run/TCWalkSucc.lean`) |
| (helpers) a fresh tree agent decided its own forward designation and its target is unvisited; every member of the deciding group computes the same decision | `TC.hs_fresh`, `TC.hs_same`, `TC.hs_msOk`, `TC.hs_role2`, `TC.hs_vis_succ`, `TC.hs_vis_mono` | PROVED |
| (helpers of `ProbeOk`) quiet rounds: roles, owner fields and settled agents kept while a member is in stage `RET`, an unacknowledged `DEC` or a walk (`TC.ps_qA`, `TC.ps_qB`, `TC.ps_noflip`, `TC.ps_core2/3/4`); a returning scout's record from `WalkOk` (`TC.ps_walkCase`). Thin applications, with statements unchanged: `TC.ps_exec`, `TC.ps_probeOrder`, `TC.ps_resolve_v`, `TC.ps_resolve_P`, `TC.ps_setS`, `TC.ps_walk_fields`, `TC.ps_quiet_member`, `TC.ps_finK`, `TC.ps_settled_keep`, `TC.ps_qB`, `TC.ps_res`, `TC.ps_vis`, `TC.ps_settled_stage`, `TC.ps_os_mem`, `TC.ps_setAt_head` and `TC.ps_walk4` are applications of the `wq_*` lemmas in `Run/TCWalkSucc.lean` (and `TC.ps_walk_S` of `TC.wk_walk_S`); `TC.PsQ` is `TC.WqQ` and `TC.psP` is `TC.wqP`, both by definition, so the `ps_*` names are kept as public aliases for their `wq_*` proofs. `TC.psP` and `TC.ps_resolve_P` have no user outside this file | `TC.ps_*` | PROVED |

Proof of `TC.homes_succ`.  A tree agent of round `t` keeps its home (`TC.tree_keep`).  A fresh tree
agent `c` is a member that decided its own forward designation in stage `RET` (`TC.hs_fresh`): the
whole group stands at the home of the owner `o` of its head (`TC.rm_g1P23`, `TC.rm_pos_home`), its
target is the probe port of a member whose probe resolved to `none` (`TC.ta_fwd`), so the target is
unvisited by `ProbeOk` (all members read the same helpers, `TC.ta_perm_all`, `TC.resolve_perm`).
Every member of that group computes the same decision (`TC.hs_same`, `TC.decideDfs_perm`), and an
older designated forward member holds that decision too (`RecOk` M2, unacknowledged by
`TC.rm_notAcked`); so the fresh agent is the only designated forward member, at round `t` or `t + 1`.
A node visited at `t + 1` is visited at `t` or holds a settled agent at `t + 1`, which stands on its
home.

Proof of `TC.probe_succ` (`TC.ps_probe`).  A member in stage `RET` or an unacknowledged `DEC` at
`t + 1` was so at `t` (or returned from its walk); the round is quiet for its probe: roles, helper
anchors, owner records and settled agents are kept, so `resolve`, `Visited` and the owner's home
and probe order are unchanged and `ProbeOk` at `t` carries over (`TC.ps_fromPF`).  A scout that
returns from its walk enters `RET` with the record `WalkOk` describes (`TC.ps_walkCase`).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem TC.hs_vis_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (x : Fin n) (hx : TC.Visited R (t + 1) x) :
    TC.Visited R t x ∨ ∃ j, (R.lt (t + 1) j).mem.data.val = 1 ∧ R.pos (t + 1) j = x :=
  TC.wk_hs_vis_succ R t x hx

theorem TC.hs_vis_mono {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (x : Fin n) (hx : TC.Visited R t x) : TC.Visited R (t + 1) x := by
  obtain ⟨s, hs, j, hj1, hjp⟩ := hx
  exact ⟨s, by omega, j, hj1, hjp⟩

/-- An unsettled agent never becomes a helper in one round. -/
theorem TC.hs_role2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h2 : (R.lt t c).mem.data.val = 2) : (R.lt (t + 1) c).mem.data.val ≠ 3 :=
  TC.wk_hs_role2 R h c h2

/-- The members a member of a deciding group reads are order-free. -/
theorem TC.hs_msOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hcm : IsMember R t c) (hc3 : (decode (R.lt t c).reg).stage = 3)
    (hG : ∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
      ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
      (decode (R.lt t b).reg).mode = 0 ∧ (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head)
    (o : Fin k) (hlo : R.lab o = (decode (R.lt t c).reg).head) (hho : home o = R.pos t c)
    (w : Fin k) :
    TC.MsOk (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
      (TC.msAt R t w) :=
  TC.wk_hs_msOk R h c hcm hc3 hG o hlo hho w

/-- Every member of a deciding group computes the same DFS decision. -/
theorem TC.hs_same {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hcm : IsMember R t c) (hc3 : (decode (R.lt t c).reg).stage = 3)
    (hG : ∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
      ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
      (decode (R.lt t b).reg).mode = 0 ∧ (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head)
    (o : Fin k) (hlo : R.lab o = (decode (R.lt t c).reg).head) (hho : home o = R.pos t c)
    (w : Fin k) (hw : IsMember R t w) (G : ℕ) :
    decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
        (TC.msAt R t w) G =
      decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
        (TC.msAt R t c) G :=
  TC.decideDfs_perm _ _ _ G
    ((TC.ta_perm_all R t w hw (fun j hj => (hG j hj).1.trans (hG w hw).1.symm)).trans
      (TC.ta_perm_all R t c hcm (fun j hj => (hG j hj).1)).symm)
    (TC.hs_msOk R h c hcm hc3 hG o hlo hho w)

set_option maxHeartbeats 1000000 in
open Classical in
/-- **A fresh tree agent**: it decided its own forward designation in stage `RET`, the group is
gathered at the home of the owner of its head, and its target is unvisited (`ProbeOk`). -/
theorem TC.hs_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R (t + 1) c) (hn : ¬ TC.TreeAg R t c) :
    IsMember R t c ∧ (decode (R.lt t c).reg).stage = 3 ∧ (decode (R.lt t c).reg).mode = 0 ∧
      ¬ TC.Visited R t (TC.nextHome R (t + 1) home c) ∧
      (∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
        ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
        (decode (R.lt t b).reg).mode = 0 ∧
        (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head) ∧
      ∃ o, R.lab o = (decode (R.lt t c).reg).head ∧ home o = R.pos t c ∧
        R.pos t o = R.pos t c ∧ ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) ∧
        (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
          (TC.msAt R t c) (decode (R.lt t c).reg).gsz).new = R.lab c + 1 := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨hD1, hp', -⟩ := TC.tree_fresh R hroot hinit ht h c hc hn
  obtain ⟨hm1, hs1, hk1, hn1⟩ := hD1
  have hm1' : (R.lt (t + 1) c).mem.data.val = 2 ∨ (R.lt (t + 1) c).mem.data.val = 3 := hm1
  have hlabk := R.hlabk c
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  have hnD : ¬ TC.DesigF R t c := fun e => hn (Or.inr (Or.inr e))
  have h2 : (R.lt t c).mem.data.val = 2 := by
    have hn1' : ¬ (R.lt t c).mem.data.val = 1 := fun e => hn (Or.inl e)
    have hn3 : ¬ (R.lt t c).mem.data.val = 3 := fun e => hn (Or.inr (Or.inl e))
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    omega
  have hcm : IsMember R t c := Or.inl h2
  have ha : c ∈ R.act t := by
    by_contra ha
    obtain ⟨_, hl⟩ := R.hidle t c ha
    apply hn
    unfold TC.TreeAg TC.DesigF IsMember at hc ⊢
    rw [hl] at hc
    exact hc
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, e_dport⟩ := TC.tk_fin hdec
  have eV : viewOf (R.lt t c) = ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩ := by
    simp [viewOf, ARun.label_eq R t c]
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
  have hsm : (decode (R.lt t c).reg).stage = 3 ∧ (decode (R.lt t c).reg).mode = 0 := by
    have hM := TC.tk_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep, eV] at hM
    unfold TC.TsM at hM
    dsimp only at hM
    rcases hM with ⟨-, hst, -, -⟩ | hk | ⟨hk, -, -⟩ | ⟨-, -, -, -, -, hdk, -⟩ |
      ⟨-, -, -, -, -, hnd, -⟩ | ⟨hs3, hmode, -⟩ | ⟨h3, -⟩
    · exfalso; rw [e_stage] at hs1; omega
    · exfalso
      subst hk
      have hreg : decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg := by
        rw [hdec]; exact TC.tk_fin_self (hkk c) hsc
      rw [hreg] at hs1 hk1 hn1
      exact hnD ⟨hcm, hs1, hk1, hn1⟩
    · exfalso
      subst hk
      have : (R.lt (t + 1) c).mem.data.val = 1 := hrol
      omega
    · exfalso; rw [e_dkind] at hk1; omega
    · exfalso; rw [e_dkind] at hk1; rw [e_dnew] at hn1; exact hnd ⟨by omega, by omega⟩
    · exact ⟨hs3, hmode⟩
    · exfalso; omega
  obtain ⟨hs3, hmode⟩ := hsm
  have h3v : (viewOf (R.lt t c)).r.stage = 3 := hs3
  have hMv : (viewOf (R.lt t c)).r.mode = 0 := hmode
  obtain ⟨o, hol, -, hho⟩ := h.mode.1 c hcm hmode
  have hbase : TC.baseOf R t c = R.pos t c := by
    unfold TC.baseOf; rw [if_neg (show ¬ (decode (R.lt t c).reg).stage = 2 by omega)]
  rw [hbase] at hho
  have hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3 :=
    h.mode.2.1 c hcm hmode (by omega) o hol
  have hlov : R.lab o = (viewOf (R.lt t c)).r.head := hol
  have hmsv : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem =
      TC.msAt R t c := rfl
  have hn1' : ¬ (R.lt (t + 1) c).mem.data.val = 1 := by omega
  have hnh : TC.nextHome R (t + 1) home c =
      TC.mvP R.G (R.pos t c) (decode (R.lt (t + 1) c).reg).dport := by
    unfold TC.nextHome
    rw [if_neg hn1', if_pos (show TC.Pending R (t + 1) c from ⟨hm1, hs1, hn1, Or.inl hk1⟩), hp']
  cases hf : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).find?
      (fun v => v.lab == (viewOf (R.lt t c)).r.head && (v.role == 1 || isMem v)) with
  | none =>
    exfalso
    have e := TC.rm_cls3n (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) _ _ h3v hMv hf
    rw [hstep] at e
    have : out.reg.stage = 3 := by rw [e]; exact h3v
    rw [e_stage] at hs1; omega
  | some v =>
    obtain ⟨rfl, hpo⟩ := TC.rm_find_some R t c o _ hlov v hf
    have hcls := TC.rm_cls3 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) h3v hMv (viewOf (R.lt t o)) hf
    rw [hstep, hmsv] at hcls
    simp only [TC.rm_viewr, TC.rm_lab] at hcls
    rcases hcls with he | ⟨-, hnd, he⟩ | ⟨hlen, hk2, hnw, -, -, hdo⟩
    · exfalso
      have : out.reg.stage = 3 := by rw [he]; exact hs3
      rw [e_stage] at hs1; omega
    · exfalso
      have ek := congrArg (fun o : Out => o.reg.dkind) he
      have en := congrArg (fun o : Out => o.reg.dnew) he
      simp only [withDec] at ek en
      rw [e_dkind] at hk1
      rw [e_dnew] at hn1
      exact hnd ⟨by omega, by omega⟩
    · unfold TC.DecOf at hdo
      obtain ⟨-, -, hdp, -⟩ := hdo
      obtain ⟨hG1a, hG1b⟩ := TC.rm_g1P23 R h c hcm hs3 hmode
      have hG1 : ∀ j, IsMember R t j → ((decode (R.lt t j).reg).stage = 3 ∨
          (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
          (decode (R.lt t j).reg).head = (decode (R.lt t c).reg).head := by
        intro j hj
        refine ⟨?_, (hG1a j hj).1, (hG1a j hj).2⟩
        rcases hG1b with hall | hcard
        · exact hall j hj
        · exact (TC.rm_allDec R t c (Or.inl hs3) hcm (hlen.trans hcard.symm) j hj).2
      obtain ⟨hpj, -⟩ := TC.rm_pos_home R h o _ hol hro hG1
      have hG : ∀ b, IsMember R t b → R.pos t b = R.pos t c ∧
          ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4) ∧
          (decode (R.lt t b).reg).mode = 0 ∧
          (decode (R.lt t b).reg).head = (decode (R.lt t c).reg).head :=
        fun b hb => ⟨(hpj b hb).trans (hpj c hcm).symm, hG1 b hb⟩
      obtain ⟨m, hm, hjob, hres, hport⟩ := TC.ta_fwd rfl hk2
      obtain ⟨jm, hjmM, -, rfl⟩ := TC.ta_member_at R t c m hm
      have hperm := TC.ta_perm_all R t c hcm (fun j hj => (hG j hj).1)
      have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
        rw [← TC.resolve_perm hperm (TC.ta_anch R h c)]; exact hres
      obtain ⟨hjs, hjm0, hjh⟩ := hG1 jm hjmM
      have hst' : (decode (R.lt t jm).reg).stage = 3 ∨
          ((decode (R.lt t jm).reg).stage = 4 ∧ ¬ TC.Acked R t jm) := by
        rcases hjs with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, TC.rm_notAcked R h c jm hcm hs3 hjmM e hjm0⟩
      have hpr := (h.probe jm o hjmM hjm0 hst' hjob (hol.trans hjh.symm)).1 hres'
      have hdp' : (decode (R.lt (t + 1) c).reg).dport =
          (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).port := by
        rw [e_dport, hdp]
        rcases TC.tk_port _ _ _ _ _ hk2 with e | e
        · have := R.G.degree_le (R.pos t c); omega
        · rw [e]; omega
      refine ⟨hcm, hs3, hmode, ?_, hG, o, hol, hho, hpo, hro, hnw.symm⟩
      rw [hnh, hdp', hport]
      rw [hho] at hpr
      exact hpr

/-- **`HomesOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.homes_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.HomesOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  have keep := fun c hc => TC.tree_keep R hroot hinit ht h c hc
  have fresh := fun c hc hn => TC.hs_fresh R hroot hinit ht h c hc hn
  have nh_self : ∀ j, (R.lt (t + 1) j).mem.data.val = 1 →
      TC.nextHome R (t + 1) home j = R.pos (t + 1) j := by
    intro j hj; unfold TC.nextHome; rw [if_pos hj]
  -- a fresh tree agent is the only designated forward member, old or fresh
  have fr_unique : ∀ c, TC.TreeAg R (t + 1) c → ¬ TC.TreeAg R t c → ∀ j,
      (TC.DesigF R t j ∨ (TC.TreeAg R (t + 1) j ∧ ¬ TC.TreeAg R t j)) → j = c := by
    intro c hc hn j hj
    obtain ⟨hcm, hc3, -, -, hG, o, hlo, hho, hpo, hro, hnew⟩ := fresh c hc hn
    rcases hj with ⟨hjm, hj4, hjk, hjn⟩ | ⟨hj, hjn⟩
    · have hj0 := h.dsync.1 j hjm hj4 (Or.inr (Or.inl hjk))
      have hnA := TC.rm_notAcked R h c j hcm hc3 hjm hj4 hj0
      obtain ⟨hpj, -, -, hjh⟩ := hG j hjm
      have hro2 : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
        rcases hro with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
      have htk : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt := by
        intro heq; apply hnA; intro o' _ hl' _
        obtain rfl : o' = o := R.hlab (hl'.trans (hjh.trans hlo.symm))
        exact heq
      have hM2 := h.recd.2 j o hjm hj4 hj0 (hpo.trans hpj.symm) (hlo.trans hjh.symm) hro2 htk
      have hdn := congrArg Reg.dnew hM2
      simp only [withDec] at hdn
      have hgs : (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).gsz := by
        rcases h.group.2.2.1 j c hjm hcm hj4 (by omega) (by omega) with ⟨e, -⟩ | ⟨e, -⟩
        · exact e.symm
        · omega
      rw [hpj, hgs, TC.hs_same R h c hcm hc3 hG o hlo hho j hjm] at hdn
      exact R.hlab (by omega)
    · obtain ⟨hjm, hj3, -, -, -, o', hlo', -, -, -, hnew'⟩ := fresh j hj hjn
      obtain ⟨hpj, -, -, hjh⟩ := hG j hjm
      have eo : o = o' := R.hlab (hlo.trans (hjh.symm.trans hlo'.symm))
      subst eo
      have hgs : (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).gsz :=
        (h.group.1 j c hjm hcm (by omega) (by omega)).1
      rw [hpj, hgs, TC.hs_same R h c hcm hc3 hG o hlo hho j hjm] at hnew'
      exact R.hlab (by omega)
  have H1 : ∀ c c', TC.TreeAg R (t + 1) c → TC.TreeAg R (t + 1) c' →
      TC.nextHome R (t + 1) home c = TC.nextHome R (t + 1) home c' → c = c' := by
    have oldfr : ∀ a b, TC.TreeAg R t a → TC.TreeAg R (t + 1) b → ¬ TC.TreeAg R t b →
        TC.nextHome R (t + 1) home a ≠ TC.nextHome R (t + 1) home b := by
      intro a b ha hb hbn he
      obtain ⟨-, -, -, hvis, -⟩ := fresh b hb hbn
      obtain ⟨-, -, -, -, -, -, hnh, -⟩ := keep a ha
      rcases ha with ha1 | ha3 | haD
      · exact hvis (by rw [← he, hnh]; exact h.homes.2.1 a (Or.inl ha1))
      · exact hvis (by rw [← he, hnh]; exact h.homes.2.1 a (Or.inr ha3))
      · have e := fr_unique b hb hbn a (Or.inl haD)
        subst e
        exact hbn (Or.inr (Or.inr haD))
    intro c c' hc hc' he
    by_cases hn : TC.TreeAg R t c <;> by_cases hn' : TC.TreeAg R t c'
    · obtain ⟨-, -, -, -, -, -, k1, -⟩ := keep c hn
      obtain ⟨-, -, -, -, -, -, k2, -⟩ := keep c' hn'
      rw [k1, k2] at he
      exact h.homes.1 c c' hn hn' he
    · exact absurd he (oldfr c c' hn hc' hn')
    · exact absurd he.symm (oldfr c' c hn' hc hn)
    · exact (fr_unique c hc hn c' (Or.inr ⟨hc', hn'⟩)).symm
  refine ⟨H1, ?_, ?_, ?_⟩
  · intro c hc
    rcases hc with h1 | h3
    · rw [nh_self c h1]; exact ⟨t + 1, le_rfl, c, h1, rfl⟩
    · obtain ⟨-, hne, -, -⟩ := h.basic
      have hr : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3 := by
        have := hne c
        have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
        by_cases h2 : (R.lt t c).mem.data.val = 2
        · exact absurd h3 (TC.hs_role2 R h c h2)
        · omega
      have hT : TC.TreeAg R t c := by
        rcases hr with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      obtain ⟨-, -, -, -, -, -, k7, -⟩ := keep c hT
      rw [k7]
      exact TC.hs_vis_mono R t _ (h.homes.2.1 c hr)
  · intro x hx
    rcases TC.hs_vis_succ R t x hx with hv | ⟨j, hj1, hjp⟩
    · obtain ⟨c, hc, hcx⟩ := h.homes.2.2.1 x hv
      have hT : TC.TreeAg R t c := by
        rcases hc with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      obtain ⟨-, k2, -, -, -, -, k7, -⟩ := keep c hT
      exact ⟨c, k2 hc, k7.trans hcx⟩
    · exact ⟨j, Or.inl hj1, (nh_self j hj1).trans hjp⟩
  · intro c hD hv
    have hvt : ¬ TC.Visited R t (TC.nextHome R (t + 1) home c) := by
      by_cases hn : TC.TreeAg R t c
      · obtain ⟨-, -, -, -, -, -, k7, k8⟩ := keep c hn
        rw [k7]
        exact h.homes.2.2.2 c (k8 hD).1
      · exact (fresh c (Or.inr (Or.inr hD)) hn).2.2.2.1
    rcases TC.hs_vis_succ R t _ hv with hv' | ⟨j, hj1, hjp⟩
    · exact hvt hv'
    · have e := H1 j c (Or.inl hj1) (Or.inr (Or.inr hD)) ((nh_self j hj1).trans hjp)
      subst e
      have hm : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hD.1
      omega

/-- The owner fields a DFS decision keeps. -/
theorem TC.ps_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage ∧
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode ∧
    (decideDfs deg revN o ms G).oreg.head = o.r.head ∧
    (decideDfs deg revN o ms G).oreg.job = o.r.job ∧
    (decideDfs deg revN o ms G).oreg.rk = o.r.rk ∧
    (decideDfs deg revN o ms G).oreg.rLab = o.r.rLab ∧
    (decideDfs deg revN o ms G).oreg.rQA = o.r.rQA ∧
    (decideDfs deg revN o ms G).oreg.rQM = o.r.rQM ∧
    (decideDfs deg revN o ms G).oreg.dtgt = o.r.dtgt ∧
    (decideDfs deg revN o ms G).oreg.par = o.r.par ∧
    (decideDfs deg revN o ms G).oreg.pPort = o.r.pPort ∧
    (decideDfs deg revN o ms G).oreg.gsz = o.r.gsz := by
  dsimp only [decideDfs]
  split
  · split_ifs <;> simp
  · split
    · split_ifs <;> simp
    · simp

theorem TC.ps_exec (me : View) : (execute me).reg.stage = 0 ∨ (execute me).reg = me.r :=
  TC.wq_exec me

/-- A stage-`3` DFS-mode result of a member step: kept from stage `3`, a walk, or a job-less step. -/
theorem TC.ps_cls3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs3 : (stepMember deg revN me os).reg.stage = 3)
    (hm : (stepMember deg revN me os).reg.mode = 0) :
    (me.r.stage = 3 ∧ stepMember deg revN me os = ⟨me.role, me.r, none⟩) ∨
    (me.r.stage = 2 ∧ stepMember deg revN me os = walk deg revN me os) ∨
    (stepMember deg revN me os).reg.job = 0 := by
  by_cases h2 : me.r.stage = 2
  · right; left
    exact ⟨h2, by simp [stepMember, h2]⟩
  have h2f : (me.r.stage == 2) = false := by simp [h2]
  revert hs3 hm
  unfold stepMember
  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals intro hs3 hm
  all_goals first
    | (left; simp_all; done)
    | (right; right; simp_all; done)
    | skip
  all_goals (exfalso; first
    | (rcases TC.ps_exec me with e | e <;> simp_all [withDec, clearScout, push, setS, TC.ps_oreg]; done)
    | simp_all [withDec, clearScout, push, setS, TC.ps_oreg])

theorem TC.ps_setS (r : Reg) (i q : ℕ) : (setS r i q).fLab = r.fLab ∧ (setS r i q).aPort = r.aPort ∧
    (setS r i q).loop0 = r.loop0 ∧ (setS r i q).par = r.par ∧ (setS r i q).pPort = r.pPort ∧
    (setS r i q).job = r.job ∧ (setS r i q).head = r.head ∧ (setS r i q).mode = r.mode ∧
    (setS r i q).kk = r.kk ∧ (setS r i q).stage = r.stage ∧ (setS r i q).rk = r.rk ∧
    (setS r i q).rLab = r.rLab ∧ (setS r i q).rQA = r.rQA ∧ (setS r i q).rQM = r.rQM ∧
    (setS r i q).gsz = r.gsz ∧ (setS r i q).jport = r.jport ∧ (setS r i q).wph = r.wph ∧
    (setS r i q).slen = r.slen :=
  TC.wq_setS r i q

/-- The fields a scout step keeps. -/
theorem TC.ps_walk_fields (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role ∧
    (walk deg revN me os).reg.fLab = me.r.fLab ∧ (walk deg revN me os).reg.aPort = me.r.aPort ∧
    (walk deg revN me os).reg.loop0 = me.r.loop0 ∧ (walk deg revN me os).reg.par = me.r.par ∧
    (walk deg revN me os).reg.pPort = me.r.pPort ∧ (walk deg revN me os).reg.job = me.r.job ∧
    (walk deg revN me os).reg.head = me.r.head ∧ (walk deg revN me os).reg.mode = me.r.mode ∧
    (walk deg revN me os).reg.kk = me.r.kk :=
  TC.wq_walk_fields deg revN me os

/-- A scout step reads the settled agents only through the label of the first one. -/
theorem TC.ps_walk_S (deg : ℕ) (revN : ℕ → ℕ) (l l' ρ ρ' : ℕ) (r : Reg) (os os' : List View)
    (h : ((os.filter (fun v => v.role == 1)).head?).map (·.lab) =
      ((os'.filter (fun v => v.role == 1)).head?).map (·.lab)) :
    (walk deg revN ⟨l, ρ, r⟩ os).reg = (walk deg revN ⟨l', ρ', r⟩ os').reg ∧
    (walk deg revN ⟨l, ρ, r⟩ os).move = (walk deg revN ⟨l', ρ', r⟩ os').move :=
  TC.wk_walk_S deg revN l l' ρ ρ' r os os' h

/-- A member step outside stage `DEC` that takes no DFS decision keeps the role and the owner fields;
in stage `RET` it keeps everything. -/
theorem TC.ps_quiet_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : me.r.stage ≠ 4)
    (hc : me.r.stage = 3 → me.r.mode = 0 →
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length ≠ me.r.gsz) :
    (stepMember deg revN me os).role = me.role ∧
    (stepMember deg revN me os).reg.fLab = me.r.fLab ∧
    (stepMember deg revN me os).reg.aPort = me.r.aPort ∧
    (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∧
    (stepMember deg revN me os).reg.par = me.r.par ∧
    (stepMember deg revN me os).reg.pPort = me.r.pPort ∧
    (me.r.stage = 3 → stepMember deg revN me os = ⟨me.role, me.r, none⟩) := TC.wq_quiet_member deg revN me os h4 hc

/-- A settled agent changes its tick only when it acknowledges: the first member of its group is in
stage `DEC`, and the group members in stage `DEC` are `gsz` of that member. -/
theorem TC.ps_settled_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : (stepSettled deg revN me os).reg.tick ≠ me.r.tick) :
    ∃ g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab), g0.r.stage = 4 ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz := by
  revert h
  dsimp only [stepSettled]
  cases hhd : (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? with
  | none => intro h; exact absurd rfl h
  | some g0 =>
    dsimp only
    split_ifs with hcond
    · intro _
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      exact ⟨g0, List.mem_of_head? hhd, hcond.2, hcond.1.1⟩
    · intro _
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      exact ⟨g0, List.mem_of_head? hhd, hcond.2, hcond.1.1⟩
    · intro h; exact absurd rfl h

/-- A DFS-mode member in stage `DEC` changes its tick only when it acknowledges as the owner: then
all `gsz` members at its node are in stage `DEC`. -/
theorem TC.ps_member_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : me.r.stage = 4) (hm : me.r.mode = 0)
    (h : (stepMember deg revN me os).reg.tick ≠ me.r.tick) :
    (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz := by
  have h2f : (me.r.stage == 2) = false := by simp [h4]
  revert h
  unfold stepMember
  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals intro h
  all_goals first
    | (simp_all [TC.rm_exec_tick, withDec, clearScout, push, TC.ps_setS]; done)
    | skip

theorem TC.ps_probeOrder (deg : ℕ) (revN : ℕ → ℕ) (r r' : Reg) (h1 : r'.loop0 = r.loop0)
    (h2 : r'.par = r.par) (h3 : r'.pPort = r.pPort) :
    probeOrder deg revN r' = probeOrder deg revN r :=
  TC.wq_probeOrder deg revN r r' h1 h2 h3

theorem TC.ps_resolve_v (ms : List View) (v w : View) (h1 : v.r.rk = w.r.rk)
    (h2 : v.r.rLab = w.r.rLab) (h3 : v.r.rQA = w.r.rQA) (h4 : v.r.rQM = w.r.rQM) :
    resolve ms v = resolve ms w :=
  TC.wq_resolve_v ms v w h1 h2 h3 h4

/-- What `resolve` reads of the members: label, role, and the anchor record of a helper.
Alias of `TC.wqP` in `Run/TCWalkSucc.lean`: the two bodies are identical, so `TC.psP` is
`TC.wqP` by definition (`rfl`); no file outside this one unfolds `TC.psP`. -/
def TC.psP (v : View) : View :=
  TC.wqP v

theorem TC.ps_resolve_P (ms : List View) (v : View) :
    resolve (ms.map TC.psP) v = resolve ms v :=
  TC.wq_resolve_P ms v

/-- Fields a step keeps survive the clamp of `finish`. -/
theorem TC.ps_finK {D kk : ℕ} (r0 r : Reg) (hb : ∀ x ∈ r0.toList, x ≤ kk + D + 8) :
    (r.fLab = r0.fLab → (finish D kk r).fLab = r0.fLab) ∧
    (r.aPort = r0.aPort → (finish D kk r).aPort = r0.aPort) ∧
    (r.loop0 = r0.loop0 → (finish D kk r).loop0 = r0.loop0) ∧
    (r.par = r0.par → (finish D kk r).par = r0.par) ∧
    (r.pPort = r0.pPort → (finish D kk r).pPort = r0.pPort) ∧
    (r.job = r0.job → (finish D kk r).job = r0.job) ∧
    (r.rk = r0.rk → (finish D kk r).rk = r0.rk) ∧
    (r.rLab = r0.rLab → (finish D kk r).rLab = r0.rLab) ∧
    (r.rQA = r0.rQA → (finish D kk r).rQA = r0.rQA) ∧
    (r.rQM = r0.rQM → (finish D kk r).rQM = r0.rQM) ∧
    (r.head = r0.head → (finish D kk r).head = r0.head) ∧
    (r.mode = r0.mode → (finish D kk r).mode = r0.mode) := TC.wq_finK _ _ hb

/-- **A quiet round**: roles are kept, owners (settled agents and helpers) keep their anchor and
probe-order fields, settled agents stay where they are. -/
def TC.PsQ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  TC.WqQ R t

/-- The probe fields of member `i` survive the round. -/
def TC.PsF {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) : Prop :=
  (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job ∧
  (decode (R.lt (t + 1) i).reg).rk = (decode (R.lt t i).reg).rk ∧
  (decode (R.lt (t + 1) i).reg).rLab = (decode (R.lt t i).reg).rLab ∧
  (decode (R.lt (t + 1) i).reg).rQA = (decode (R.lt t i).reg).rQA ∧
  (decode (R.lt (t + 1) i).reg).rQM = (decode (R.lt t i).reg).rQM ∧
  (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
  (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode

/-- A settled agent that is not acknowledging keeps everything (one round). -/
theorem TC.ps_settled_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (j : Fin k)
    (h1 : (R.lt t j).mem.data.val = 1)
    (hno : (decode (R.lt (t + 1) j).reg).tick = (decode (R.lt t j).reg).tick ∨
      ∀ a, IsMember R t a → R.pos t a = R.pos t j → (decode (R.lt t a).reg).stage = 4 →
      (decode (R.lt t a).reg).mode = 0 → (decode (R.lt t a).reg).head = R.lab j →
      (decode (R.lt t j).reg).tick ≠ (decode (R.lt t a).reg).dtgt → False) :
    (R.lt (t + 1) j).mem.data.val = 1 ∧ decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg ∧
      R.pos (t + 1) j = R.pos t j := TC.wq_settled_keep R h j h1 hno

/-- **Quiet round, scout case**: with no member in stage `DEC` and some member outside stages
`RET`/`DEC`, no group takes a decision and nobody acknowledges. -/
theorem TC.ps_qB {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4)
    (hS : ∃ s, IsMember R t s ∧ (decode (R.lt t s).reg).stage ≠ 3 ∧
      (decode (R.lt t s).reg).stage ≠ 4) :
    TC.PsQ R t ∧ ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 3 →
      decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg :=
  TC.wq_qB R h hB1 hS

theorem TC.ps_wd (r : Reg) (d : Dec) :
    (withDec r d).fLab = r.fLab ∧ (withDec r d).aPort = r.aPort ∧ (withDec r d).loop0 = r.loop0 ∧
    (withDec r d).par = r.par ∧ (withDec r d).pPort = r.pPort ∧ (withDec r d).job = r.job ∧
    (withDec r d).rk = r.rk ∧ (withDec r d).rLab = r.rLab ∧ (withDec r d).rQA = r.rQA ∧
    (withDec r d).rQM = r.rQM ∧ (withDec r d).head = r.head ∧ (withDec r d).mode = r.mode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Quiet round, frame case** (`TC.Frame`): roles, owner fields and settled agents are kept, and
every member keeps its probe fields. -/
theorem TC.ps_qA {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.Frame R t x H o) :
    TC.PsQ R t ∧ ∀ j, IsMember R t j → TC.PsF R t j := by
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  have mem : ∀ j, IsMember R t j → (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧
      ((R.lt t j).mem.data.val = 3 →
        (decode (R.lt (t + 1) j).reg).fLab = (decode (R.lt t j).reg).fLab ∧
        (decode (R.lt (t + 1) j).reg).aPort = (decode (R.lt t j).reg).aPort ∧
        (decode (R.lt (t + 1) j).reg).loop0 = (decode (R.lt t j).reg).loop0 ∧
        (decode (R.lt (t + 1) j).reg).par = (decode (R.lt t j).reg).par ∧
        (decode (R.lt (t + 1) j).reg).pPort = (decode (R.lt t j).reg).pPort) ∧ TC.PsF R t j := by
    intro j hj
    obtain ⟨out, hreg, hrole, -, hc⟩ := TC.rm_mstep R h F j hj
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
      TC.ps_finK (D := D) (kk := k) (decode (R.lt t j).reg) out.reg (hsc j)
    unfold TC.PsF
    rw [hreg]
    rcases hc with e | ⟨-, d, e⟩ | ⟨-, h2, d, hd⟩
    · exact ⟨hrole, fun _ => ⟨f1 (by rw [e]), f2 (by rw [e]), f3 (by rw [e]), f4 (by rw [e]),
        f5 (by rw [e])⟩, f6 (by rw [e]), f7 (by rw [e]), f8 (by rw [e]), f9 (by rw [e]),
        f10 (by rw [e]), f11 (by rw [e]), f12 (by rw [e])⟩
    · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := TC.ps_wd (decode (R.lt t j).reg) d
      rw [← e] at w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
      exact ⟨hrole, fun _ => ⟨f1 w1, f2 w2, f3 w3, f4 w4, f5 w5⟩, f6 w6, f7 w7, f8 w8, f9 w9,
        f10 w10, f11 w11, f12 w12⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, ej, ek, eL, eA, eM, -, eh, em⟩ := hd
      refine ⟨hrole, fun h3 => ?_, f6 ej, f7 ek, f8 eL, f9 eA, f10 eM, f11 eh, f12 em⟩
      exfalso
      rw [h2] at h3
      omega
  refine ⟨fun j => ?_, fun j hj => (mem j hj).2.2⟩
  by_cases hj : IsMember R t j
  · obtain ⟨m1, m2, -⟩ := mem j hj
    refine ⟨m1, fun h13 => m2 ?_, fun h1 => ?_⟩
    · rcases h13 with e | e
      · exfalso; rcases hj with e' | e' <;> omega
      · exact e
    · exfalso; rcases hj with e' | e' <;> omega
  · have h1 : (R.lt t j).mem.data.val = 1 := by
      have := h.basic.2.1 j
      have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
      unfold IsMember at hj
      omega
    have hno : (decode (R.lt (t + 1) j).reg).tick = (decode (R.lt t j).reg).tick ∨
        ∀ a, IsMember R t a → R.pos t a = R.pos t j → (decode (R.lt t a).reg).stage = 4 →
        (decode (R.lt t a).reg).mode = 0 → (decode (R.lt t a).reg).head = R.lab j →
        (decode (R.lt t j).reg).tick ≠ (decode (R.lt t a).reg).dtgt → False := by
      by_cases hjo : j = o
      · subst hjo; exact Or.inl F.ot
      · refine Or.inr fun a ha _ _ _ hh _ => hjo (R.hlab ?_)
        rw [F.lo, ← (F.g1 a ha).2.2.2, hh]
    obtain ⟨k1, k2, k3⟩ := TC.ps_settled_keep R h j h1 hno
    rw [k1, k2, h1]
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => k3⟩

theorem TC.ps_filt4 (l : List View) :
    l.filter (fun v => [4].contains v.r.stage) = l.filter (fun v => v.r.stage == 4) :=
  List.filter_congr (fun v _ => by by_cases h : v.r.stage = 4 <;> simp [h])

open Classical in
/-- **The owner does not acknowledge while a member of its group is in stage `RET`**. -/
theorem TC.ps_noflip {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage = 3)
    (hm : (decode (R.lt t i).reg).mode = 0) (o : Fin k)
    (hlo : R.lab o = (decode (R.lt t i).reg).head)
    (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) :
    (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick := by
  rcases TC.rm_otick R h o hro with e | ⟨hfl, j, hj, hj4, hjne⟩
  · exact e
  exfalso
  obtain ⟨hmj, hhj⟩ := (TC.rm_g1P23 R h i hi h3 hm).1 j hj
  have hloj : R.lab o = (decode (R.lt t j).reg).head := hlo.trans hhj.symm
  have hG := TC.rm_g1P1 R h j o hj hj4 hmj hloj hjne
  obtain ⟨hpos, hpo⟩ := TC.rm_pos_home R h o _ hloj hro hG
  have hro2 : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases hro with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  have hnA : ¬ TC.Acked R t j := fun hA =>
    hjne (hA o (hpo.trans (hpos j hj).symm) hloj hro2)
  have hcard : (Finset.univ.filter (fun a => IsMember R t a)).card = (decode (R.lt t j).reg).gsz := by
    rcases (h.deck j hj hj4).1 hmj with k1 | k2 | k3 | k6
    · exact (h.count j ⟨hj, hj4, hmj, Or.inl k1⟩).2 hnA
    · exact (h.count j ⟨hj, hj4, hmj, Or.inr (Or.inl k2)⟩).2 hnA
    · exact (h.count j ⟨hj, hj4, hmj, Or.inr (Or.inr k3)⟩).2 hnA
    · exact h.grp.2 j hj hj4 hmj k6 hnA
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  have htb : (decode (R.lt t o).reg).tick ≤ k + D + 8 := (TC.rm_le _ _ (hsc o)).2.2.2.2.2.2.2.2.2.2.1
  have ha : o ∈ R.act t := by
    by_contra ha
    rw [(R.hidle t o ha).2] at hfl
    omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t o ha (h.basic.1 o) (h.basic.2.1 o)
  have htk : out.reg.tick ≠ (decode (R.lt t o).reg).tick := by
    intro e
    have := (TC.rm_fin D k out.reg).2.2.2.2.1
    rw [← hdec, e, min_eq_left htb] at this
    omega
  have allDec : ∀ w, IsMember R t w → (decode (R.lt t w).reg).stage = 4 →
      ((TC.msAt R t w).filter (fun v => [4].contains v.r.stage)).length =
        (decode (R.lt t w).reg).gsz → False := by
    intro w hw hw4 hlen
    have hgw : (decode (R.lt t w).reg).gsz = (decode (R.lt t j).reg).gsz :=
      (h.group.2.1 w j hw hj hw4 hj4).1
    have := (TC.ta_allDec R t w _ hw hw4 (hcard.trans hgw.symm) hlen i hi).2
    omega
  rcases hro with h1 | h3o
  · have hr1 : (viewOf (R.lt t o)).role = 1 := h1
    rw [TC.rm_step_set _ _ _ _ hr1] at hout
    rw [← hout] at htk
    obtain ⟨g0, hg0, hg4, hlen⟩ := TC.ps_settled_ack _ _ _ _ htk
    have hg0' := List.mem_filter.mp hg0
    obtain ⟨w, -, hpw, rfl⟩ := TC.tk_os_mem R t o g0 hg0'.1
    have hgq : (isMem (viewOf (R.lt t w)) && (viewOf (R.lt t w)).r.mode == 0 &&
        (viewOf (R.lt t w)).r.head == (viewOf (R.lt t o)).lab) = true := hg0'.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hgq
    have hw : IsMember R t w := (TC.isMem_viewOf _).mp hgq.1.1
    have hgrp : ∀ j', R.pos t j' = R.pos t w →
        ((R.lt t j').mem.data.val = 2 ∨ (R.lt t j').mem.data.val = 3) →
        (decode (R.lt t j').reg).mode = 0 ∧ (decode (R.lt t j').reg).head = R.lab o := by
      intro j' _ hj'
      exact ⟨(hG j' hj').2.1, (hG j' hj').2.2.trans hloj.symm⟩
    have hp := TC.ack_perm R t w o hpw.symm hw h1 hgrp
    apply allDec w hw hg4
    unfold TC.msAt
    rw [(hp.filter _).length_eq]
    rw [TC.ps_filt4]
    exact hlen
  · have hom : IsMember R t o := Or.inr h3o
    have hr3 : (viewOf (R.lt t o)).role = 2 ∨ (viewOf (R.lt t o)).role = 3 := Or.inr h3o
    rw [TC.rm_step_mem _ _ _ _ hr3] at hout
    rw [← hout] at htk
    obtain ⟨hso, hmo, -⟩ := hG o hom
    rcases hso with hs3 | hs4
    · rcases TC.rm_member_tick (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
          (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) with e | ⟨-, o', hk, hn⟩ | ⟨e, -⟩
      · exact htk e
      · rw [TC.rm_lab] at hn
        have := TC.rm_desig_role R h.root o hom _ _ o' _ hk hn
        omega
      · exact absurd e (by rw [TC.rm_viewr]; omega)
    · exact allDec o hom hs4 (TC.ps_member_ack _ _ _ _ hs4 hmo htk)

/-- **A member in stage `RET`**: the round is quiet and the member keeps its probe fields. -/
theorem TC.ps_core3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage = 3)
    (hm : (decode (R.lt t i).reg).mode = 0) : TC.PsQ R t ∧ TC.PsF R t i := by
  obtain ⟨o, hlo, -, -⟩ := h.mode.1 i hi hm
  have hro := h.mode.2.1 i hi hm (by omega) o hlo
  obtain ⟨hG1a, -⟩ := TC.rm_g1P23 R h i hi h3 hm
  by_cases hall : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 3 ∨
      (decode (R.lt t j).reg).stage = 4
  · have hG1 : ∀ j, IsMember R t j → ((decode (R.lt t j).reg).stage = 3 ∨
        (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
        (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head :=
      fun j hj => ⟨hall j hj, hG1a j hj⟩
    obtain ⟨hpj, hpo⟩ := TC.rm_pos_home R h o _ hlo hro hG1
    have F : TC.Frame R t (home o) (decode (R.lt t i).reg).head o :=
      { g1 := fun j hj => ⟨hpj j hj, hG1 j hj⟩
        g2 := fun j hj hj4 heq => TC.rm_notAcked R h i j hi h3 hj hj4 (hG1 j hj).2.1
          (fun o' _ hl' _ => by
            have ho : o' = o := R.hlab (hl'.trans ((hG1 j hj).2.2.trans hlo.symm))
            rw [ho]
            exact heq)
        lo := hlo
        po := hpo
        ro := hro
        ot := TC.ps_noflip R h i hi h3 hm o hlo hro }
    obtain ⟨hQ, hF⟩ := TC.ps_qA R h F
    exact ⟨hQ, hF i hi⟩
  · push Not at hall
    obtain ⟨s, hs, hs3, hs4⟩ := hall
    have hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 := by
      intro j hj hj4
      obtain ⟨hmj, hhj⟩ := hG1a j hj
      have hnA := TC.rm_notAcked R h i j hi h3 hj hj4 hmj
      have hne : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt := by
        intro heq
        apply hnA
        intro o' _ hl' _
        have ho : o' = o := R.hlab (hl'.trans (hhj.trans hlo.symm))
        rw [ho]
        exact heq
      rcases ((TC.rm_g1P1 R h j o hj hj4 hmj (hlo.trans hhj.symm) hne) s hs).1 with e | e
      · exact hs3 e
      · exact hs4 e
    obtain ⟨hQ, hK⟩ := TC.ps_qB R h hB1 ⟨s, hs, hs3, hs4⟩
    have e := hK i hi h3
    refine ⟨hQ, ?_⟩
    unfold TC.PsF
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A member in stage `DEC` that stays unacknowledged**: the decision was not acknowledged at `t`,
the round is quiet and the member keeps its probe fields (as `TC.rm_P1`). -/
theorem TC.ps_core4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hi1 : IsMember R (t + 1) i) (h4' : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hne' : (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) i).reg).dtgt)
    (hmi : IsMember R t i) (h4 : (decode (R.lt t i).reg).stage = 4)
    (hMi : (decode (R.lt t i).reg).mode = 0)
    (hlo : R.lab o = (decode (R.lt t i).reg).head) :
    ¬ TC.Acked R t i ∧ TC.PsQ R t ∧ TC.PsF R t i := by
  have hro := h.mode.2.1 i hmi hMi (by omega) o hlo
  have hro2 : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases hro with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  have hdt : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt :=
    TC.rm_agree_dtgt _ _ (agree_persist R hroot t i ⟨hmi, h4⟩ ⟨hi1, h4'⟩)
  have hot0 : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t i).reg).dtgt := by
    intro heq
    rcases TC.rm_otick R h o hro with hk | ⟨-, j, hj, hj4, hjne⟩
    · exact hne' (hk.trans (heq.trans hdt.symm))
    · exact hjne (heq.trans (TC.rm_agree_dtgt _ _ (h.sync.1 i j hmi h4 hj hj4)))
  have hG1 := TC.rm_g1P1 R h i o hmi h4 hMi hlo hot0
  obtain ⟨hpj, hpo'⟩ := TC.rm_pos_home R h o _ hlo hro hG1
  have hpo : R.pos t o = R.pos t i := hpo'.trans (hpj i hmi).symm
  have hM2 := h.recd.2 i o hmi h4 hMi hpo hlo hro2 hot0
  have hdti : (decode (R.lt t i).reg).dtgt = 1 - (decode (R.lt t o).reg).tick := by
    have e := (TC.rm_dtgt_of _ _ ((TC.rm_withDec_iff _ _).mp hM2).2).trans
      (TC.rm_tick _ _ _ _ _)
    rw [TC.rm_viewr] at e
    exact e
  have hot : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick := by
    rcases TC.rm_otick R h o hro with hk | ⟨hk, -⟩
    · exact hk
    · exact absurd (hk.trans (hdti.symm.trans hdt.symm)) hne'
  have F : TC.Frame R t (home o) (decode (R.lt t i).reg).head o :=
    { g1 := fun j hj => ⟨hpj j hj, hG1 j hj⟩
      g2 := fun j hj hj4 => by
        rw [← TC.rm_agree_dtgt _ _ (h.sync.1 i j hmi h4 hj hj4)]
        exact hot0
      lo := hlo
      po := hpo'
      ro := hro
      ot := hot }
  obtain ⟨hQ, hF⟩ := TC.ps_qA R h F
  exact ⟨fun hA => hot0 (hA o hpo hlo hro2), hQ, hF i hmi⟩

/-- **A walking scout**: no member is in stage `DEC` and the round is quiet. -/
theorem TC.ps_core2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (h2 : (decode (R.lt t i).reg).stage = 2)
    (hm : (decode (R.lt t i).reg).mode = 0) :
    (∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4) ∧ TC.PsQ R t := by
  have hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 := by
    intro j hj hj4
    by_cases hmj : (decode (R.lt t j).reg).mode = 0
    · obtain ⟨oj, hloj, -, -⟩ := h.mode.1 j hj hmj
      by_cases hne : (decode (R.lt t oj).reg).tick = (decode (R.lt t j).reg).dtgt
      · have hA : TC.Acked R t j := fun o' _ hl' _ => by
          have ho : o' = oj := R.hlab (hl'.trans hloj.symm)
          rw [ho]
          exact hne
        rcases (h.deck j hj hj4).1 hmj with k1 | k2 | k3 | k6
        · have := ((h.dsync.2 j ⟨hj, hj4, hmj, Or.inl k1⟩ hA) i hi (by omega)).1; omega
        · have := ((h.dsync.2 j ⟨hj, hj4, hmj, Or.inr (Or.inl k2)⟩ hA) i hi (by omega)).1; omega
        · have := ((h.dsync.2 j ⟨hj, hj4, hmj, Or.inr (Or.inr k3)⟩ hA) i hi (by omega)).1; omega
        · rcases ((h.stop j hj hj4 hmj k6) i hi).1 with e | e <;> omega
      · rcases ((TC.rm_g1P1 R h j oj hj hj4 hmj hloj hne) i hi).1 with e | e <;> omega
    · rcases (h.retg j hj hj4 hmj ((h.deck j hj hj4).2.1 hmj)).2.1 i hi (by omega) with
        ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  exact ⟨hB1, (TC.ps_qB R h hB1 ⟨i, hi, by omega, by omega⟩).1⟩

/-- In a quiet round `resolve` reads the same helpers. -/
theorem TC.ps_res {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hQ : TC.PsQ R t) (v : View) : resolve (TC.allMs R (t + 1)) v = resolve (TC.allMs R t) v :=
  TC.wq_res R hQ v

/-- In a quiet round no node becomes visited. -/
theorem TC.ps_vis {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hQ : TC.PsQ R t) (x : Fin n) (hx : TC.Visited R (t + 1) x) : TC.Visited R t x :=
  TC.wq_vis R hQ x hx

theorem TC.ps_settled_stage (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : (stepSettled deg revN me os).role ≠ 1) : (stepSettled deg revN me os).reg.stage = 4 := TC.wq_settled_stage _ _ _ _ h

theorem TC.ps_os_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i a : Fin k) (hne : a ≠ i) (hp : R.pos t a = R.pos t i) :
    viewOf (R.lt t a) ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) :=
  TC.wq_os_mem R t i a hne hp

/-- With no designated forward member, a scout meets at its node the settled agent `setAt` names. -/
theorem TC.ps_setAt_head {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hnd : ∀ j, ¬ TC.DesigF R t j) (i : Fin k) (hi : IsMember R t i) :
    (((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).head?).map (·.lab) =
      (((TC.setAt R t home (R.pos t i)).filter (fun v => v.role == 1)).head?).map (·.lab) := TC.wq_setAt_head R h hnd i hi

theorem TC.ps_walk4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h : me.r.wph = 4) :
    (walk deg revN me os).reg.rk = me.r.rk ∧ (walk deg revN me os).reg.rLab = me.r.rLab ∧
    (walk deg revN me os).reg.rQA = me.r.rQA ∧ (walk deg revN me os).reg.rQM = me.r.rQM :=
  TC.wq_walk4 deg revN me os h

theorem TC.ps_getS_le (r : Reg) (B : ℕ) (hb : ∀ x ∈ r.toList, x ≤ B) (i : ℕ) : getS r i ≤ B := by
  unfold getS
  split
  all_goals first
    | (apply hb; simp [Reg.toList])
    | omega

theorem TC.ps_walk_bd (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (B : ℕ)
    (hb : ∀ x ∈ me.r.toList, x ≤ B) (hl : ∀ s ∈ os, s.lab ≤ B) (h4 : 4 ≤ B) :
    (walk deg revN me os).reg.rk ≤ B ∧ (walk deg revN me os).reg.rLab ≤ B ∧
    (walk deg revN me os).reg.rQA ≤ B ∧ (walk deg revN me os).reg.rQM ≤ B := by
  have hg := TC.ps_getS_le me.r B hb
  obtain ⟨-, hk, hL, hA, hM, -⟩ := TC.rm_le me.r B hb
  have hs : ∀ s, (os.filter (fun v => v.role == 1)).head? = some s → s.lab ≤ B :=
    fun s hs => hl s (List.mem_filter.mp (List.mem_of_head? hs)).1
  have h1B : 1 ≤ B := by omega
  have h2B : 2 ≤ B := by omega
  have h3B : 3 ≤ B := by omega
  dsimp only [walk]
  repeat' split
  all_goals simp_all [push, top, TC.ps_setS]

/-- The conclusion of `ProbeOk` for one member `i` and owner `o`. -/
def TC.PsGoal {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t' : ℕ)
    (home' : Fin k → Fin n) (i o : Fin k) : Prop :=
  (resolve (TC.allMs R t') (viewOf (R.lt t' i)) = none →
      ¬ TC.Visited R t' (TC.mvP R.G (home' o)
        ((probeOrder (R.G.degree (home' o)) (sh_revOf (R.G.rev (home' o)))
          (decode (R.lt t' o).reg)).getD ((decode (R.lt t' i).reg).job - 1) 0))) ∧
    (∀ l, resolve (TC.allMs R t') (viewOf (R.lt t' i)) = some l → ∃ a,
      ((R.lt t' a).mem.data.val = 1 ∨ (R.lt t' a).mem.data.val = 3) ∧ R.lab a = l ∧
      home' a = TC.mvP R.G (home' o)
        ((probeOrder (R.G.degree (home' o)) (sh_revOf (R.G.rev (home' o)))
          (decode (R.lt t' o).reg)).getD ((decode (R.lt t' i).reg).job - 1) 0))

/-- The probed node of an owner is the same one round later in a quiet round. -/
theorem TC.ps_xo {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hQ : TC.PsQ R t)
    (o : Fin k) (hoT : TC.TreeAg R t o)
    (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) (j : ℕ) :
    TC.mvP R.G (TC.nextHome R (t + 1) home o)
        ((probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o))) (decode (R.lt (t + 1) o).reg)).getD j 0) =
      TC.mvP R.G (home o) ((probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
        (decode (R.lt t o).reg)).getD j 0) := by
  rw [(TC.tree_keep R hroot hinit ht h o hoT).2.2.2.2.2.2.1]
  obtain ⟨-, -, e0, e1, e2⟩ := (hQ o).2.1 hro
  rw [TC.ps_probeOrder _ _ _ _ e0 e1 e2]

/-- **Closing a quiet round**: a probe conclusion at round `t` for the node `x` gives the one at
`t + 1`. -/
theorem TC.ps_final {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hQ : TC.PsQ R t)
    (i o : Fin k) (x : Fin n) (r0 : Option ℕ)
    (hx : TC.mvP R.G (TC.nextHome R (t + 1) home o)
        ((probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o))) (decode (R.lt (t + 1) o).reg)).getD
          ((decode (R.lt (t + 1) i).reg).job - 1) 0) = x)
    (hres : resolve (TC.allMs R (t + 1)) (viewOf (R.lt (t + 1) i)) = r0)
    (hN : r0 = none → ¬ TC.Visited R t x)
    (hS : ∀ l, r0 = some l → ∃ a, ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∧
      R.lab a = l ∧ home a = x) :
    TC.PsGoal R (t + 1) (TC.nextHome R (t + 1) home) i o := by
  unfold TC.PsGoal
  rw [hx, hres]
  refine ⟨fun hn hv => hN hn (TC.ps_vis R hQ x hv), fun l hl => ?_⟩
  obtain ⟨a, hra, hla, hha⟩ := hS l hl
  have hT : TC.TreeAg R t a := by
    rcases hra with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  refine ⟨a, by rw [(hQ a).1]; exact hra, hla, ?_⟩
  rw [(TC.tree_keep R hroot hinit ht h a hT).2.2.2.2.2.2.1, hha]

/-- **A member with its probe fields kept** in a quiet round, from `ProbeOk` at `t`. -/
theorem TC.ps_fromPF {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hQ : TC.PsQ R t)
    (i o : Fin k) (hi : IsMember R t i) (hm : (decode (R.lt t i).reg).mode = 0) (hF : TC.PsF R t i)
    (hst : (decode (R.lt t i).reg).stage = 3 ∨
      ((decode (R.lt t i).reg).stage = 4 ∧ ¬ TC.Acked R t i))
    (hjob' : 0 < (decode (R.lt (t + 1) i).reg).job)
    (hlo' : R.lab o = (decode (R.lt (t + 1) i).reg).head) :
    TC.PsGoal R (t + 1) (TC.nextHome R (t + 1) home) i o := by
  obtain ⟨ej, ek, eL, eA, eM, eh, -⟩ := hF
  have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans eh
  obtain ⟨o', hlo'', hoT, -⟩ := h.mode.1 i hi hm
  obtain rfl : o' = o := R.hlab (hlo''.trans hlo.symm)
  have hro := h.mode.2.1 i hi hm (by rcases hst with e | ⟨e, -⟩ <;> omega) o' hlo''
  have hjob : 0 < (decode (R.lt t i).reg).job := ej ▸ hjob'
  have hP := h.probe i o' hi hm hst hjob hlo''
  refine TC.ps_final R hroot hinit ht h hQ i o' _ _ ?_ ?_ hP.1 hP.2
  · rw [TC.ps_xo R hroot hinit ht h hQ o' hoT hro, ej]
  · rw [TC.ps_res R hQ]
    exact TC.ps_resolve_v _ _ _ ek eL eA eM

/-- **A scout returning from its walk** (stage `OUT` to `RET`): its record is the one `WalkOk`
certifies at `t`. -/
theorem TC.ps_walkCase {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hi : IsMember R t i) (h2 : (decode (R.lt t i).reg).stage = 2)
    (hreg : decode (R.lt (t + 1) i).reg = finish D k (walk (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg)
    (h3' : (decode (R.lt (t + 1) i).reg).stage = 3)
    (hm' : (decode (R.lt (t + 1) i).reg).mode = 0)
    (hjob' : 0 < (decode (R.lt (t + 1) i).reg).job)
    (hlo' : R.lab o = (decode (R.lt (t + 1) i).reg).head) :
    TC.PsGoal R (t + 1) (TC.nextHome R (t + 1) home) i o := by
  set w := walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
    (sh_osOf (coLights (R.pos t) (R.lt t) i)) with hw
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  obtain ⟨-, -, -, -, -, -, wj, wh, wm, -⟩ := TC.ps_walk_fields (R.G.degree (R.pos t i))
    (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
  rw [← hw] at wj wh wm
  obtain ⟨fst, fmo, fhe, -, -, fjo, fk, fL, fA, fM, -⟩ := TC.rm_fin D k w.reg
  obtain ⟨bj, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bh, -, bm⟩ := TC.rm_le _ _ (hsc i)
  have hl : ∀ s ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), s.lab ≤ k + D + 8 := by
    intro s hs
    obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t i s hs
    rw [TC.rm_lab]
    have := R.hlabk a
    omega
  obtain ⟨wk, wL, wA, wM⟩ := TC.ps_walk_bd (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) (k + D + 8) (hsc i) hl (by omega)
  rw [← hw] at wk wL wA wM
  have hm : (decode (R.lt t i).reg).mode = 0 := by
    rw [hreg, fmo, wm] at hm'
    change min (decode (R.lt t i).reg).mode (k + D + 8) = 0 at hm'
    omega
  have hj : (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job := by
    rw [hreg, fjo, wj]
    exact min_eq_left bj
  have hh : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
    rw [hreg, fhe, wh]
    exact min_eq_left bh
  have hs3 : w.reg.stage = 3 := by
    rw [hreg, fst] at h3'
    omega
  obtain ⟨hB1, hQ⟩ := TC.ps_core2 R h i hi h2 hm
  have hnd : ∀ j, ¬ TC.DesigF R t j := fun j hD => hB1 j hD.1 hD.2.1
  have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans hh
  obtain ⟨o', hlo'', hoT, -⟩ := h.mode.1 i hi hm
  obtain rfl : o' = o := R.hlab (hlo''.trans hlo.symm)
  have hro := h.mode.2.1 i hi hm (by omega) o' hlo''
  have hjob : 0 < (decode (R.lt t i).reg).job := hj ▸ hjob'
  obtain ⟨hjp, hs2⟩ := h.swk.2 i o' hi hm (Or.inr h2) hjob hlo''
  obtain ⟨-, hWa, hWb⟩ := hs2 h2
  have hPC : ∃ rec : Reg, TC.PConcl R t home rec
      (TC.mvP R.G (home o') (decode (R.lt t i).reg).jport) ∧
      rec.rk = w.reg.rk ∧ rec.rLab = w.reg.rLab ∧ rec.rQA = w.reg.rQA ∧ rec.rQM = w.reg.rQM := by
    by_cases hw4 : (decode (R.lt t i).reg).wph = 4
    · obtain ⟨e1, e2, e3, e4⟩ := TC.ps_walk4 (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hw4
      rw [← hw] at e1 e2 e3 e4
      exact ⟨_, hWb hw4, e1.symm, e2.symm, e3.symm, e4.symm⟩
    · refine ⟨_, hWa hw4, ?_⟩
      have hS := TC.ps_walk_S (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)).lab 0 (viewOf (R.lt t i)).role 2 (decode (R.lt t i).reg)
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) (TC.setAt R t home (R.pos t i))
        (TC.ps_setAt_head R h hnd i hi)
      have e1 : w.reg = (walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          ⟨0, 2, decode (R.lt t i).reg⟩ (TC.setAt R t home (R.pos t i))).reg := hS.1
      have hsw : TC.swalk R t home 14 (R.pos t i) (decode (R.lt t i).reg) = w.reg := by
        show TC.swalk R t home (13 + 1) _ _ = _
        rw [TC.swalk, if_pos ⟨h2, hw4⟩, ← e1]
        exact TC.swalk_stop R t home 13 _ _ (by rw [hs3]; omega)
      rw [hsw]
      exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rec, hpc, r1, r2, r3, r4⟩ := hPC
  apply TC.ps_final R hroot hinit ht h hQ i o' (TC.mvP R.G (home o') (decode (R.lt t i).reg).jport)
    (resolve (TC.allMs R t) ⟨0, 2, rec⟩)
  · rw [TC.ps_xo R hroot hinit ht h hQ o' hoT hro, hj, hjp]
  · rw [TC.ps_res R hQ]
    apply TC.ps_resolve_v
    · show (decode (R.lt (t + 1) i).reg).rk = rec.rk
      rw [hreg, fk, r1]; exact min_eq_left wk
    · show (decode (R.lt (t + 1) i).reg).rLab = rec.rLab
      rw [hreg, fL, r2]; exact min_eq_left wL
    · show (decode (R.lt (t + 1) i).reg).rQA = rec.rQA
      rw [hreg, fA, r3]; exact min_eq_left wA
    · show (decode (R.lt (t + 1) i).reg).rQM = rec.rQM
      rw [hreg, fM, r4]; exact min_eq_left wM
  · exact fun hn => (hpc.1 hn).1
  · intro l hl
    obtain ⟨a, ha, hla, hha⟩ := hpc.2 l hl
    rcases ha with ha | hD
    · exact ⟨a, ha, hla, hha⟩
    · exact absurd hD (hnd a)

/-- **`ProbeOk` after one round** (the proof of `TC.probe_succ`). -/
theorem TC.ps_probe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.ProbeOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  classical
  intro i o hi' hm' hst' hjob' hlo'
  show TC.PsGoal R (t + 1) (TC.nextHome R (t + 1) home) i o
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  obtain ⟨out, hout, hreg, hrol, -⟩ := TC.rm_act R h.basic i
  obtain ⟨fst, fmo, fhe, -, -, fjo, -⟩ := TC.rm_fin D k out.reg
  have hm0 : out.reg.mode = 0 := by
    rw [hreg, fmo] at hm'
    omega
  have hoj : 0 < out.reg.job := by
    rw [hreg, fjo] at hjob'
    omega
  rcases hst' with h3' | ⟨h4', hnA'⟩
  · have hos3 : out.reg.stage = 3 := by
      rw [hreg, fst] at h3'
      omega
    -- a member that keeps its whole light
    have keep3 : decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg →
        (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val →
        TC.PsGoal R (t + 1) (TC.nextHome R (t + 1) home) i o := by
      intro hd hr
      have hi : IsMember R t i := by
        unfold IsMember at hi' ⊢
        rw [← hr]
        exact hi'
      have hF : TC.PsF R t i := by
        unfold TC.PsF
        rw [hd]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hm : (decode (R.lt t i).reg).mode = 0 := by rw [← hd]; exact hm'
      have h3 : (decode (R.lt t i).reg).stage = 3 := by rw [← hd]; exact h3'
      exact TC.ps_fromPF R hroot hinit ht h (TC.ps_core3 R h i hi h3 hm).1 i o hi hm hF
        (Or.inl h3) hjob' hlo'
    rcases hout with rfl | rfl
    · exact keep3 (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) hrol
    · by_cases hr1 : (R.lt t i).mem.data.val = 1
      · exfalso
        have hr1' : (viewOf (R.lt t i)).role = 1 := hr1
        rw [TC.rm_step_set _ _ _ _ hr1'] at hrol hos3
        by_cases hro : (stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
            (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role = 1
        · rw [hro] at hrol
          rcases hi' with e | e <;> omega
        · rw [TC.ps_settled_stage _ _ _ _ hro] at hos3
          omega
      · have hi : IsMember R t i := by
          have := h.basic.2.1 i
          have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
          unfold IsMember
          omega
        have hr23 : (viewOf (R.lt t i)).role = 2 ∨ (viewOf (R.lt t i)).role = 3 := hi
        rw [TC.rm_step_mem _ _ _ _ hr23] at hreg hrol hos3 hm0 hoj
        rcases TC.ps_cls3 _ _ _ _ hos3 hm0 with ⟨-, e⟩ | ⟨h2, e⟩ | hj0
        · rw [e] at hreg hrol
          exact keep3 (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) hrol
        · rw [e] at hreg
          exact TC.ps_walkCase R hroot hinit ht h i o hi h2 hreg h3' hm' hjob' hlo'
        · omega
  · unfold TC.Acked at hnA'
    push Not at hnA'
    obtain ⟨o1, -, hl1, -, hne1⟩ := hnA'
    obtain rfl : o1 = o := R.hlab (hl1.trans hlo'.symm)
    have hs4 : out.reg.stage = 4 := by
      rw [hreg, fst] at h4'
      omega
    obtain ⟨hi, hst, hmi, hhd, -, -⟩ := TC.rm_key R h i out hout hreg hrol hi' hs4 hm0 o1 hlo' hne1
    have hhead : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
      rw [hreg, fhe, hhd]
      exact min_eq_left (TC.rm_le _ _ (hsc i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hst with h3 | h4
    · obtain ⟨hQ, hF⟩ := TC.ps_core3 R h i hi h3 hmi
      exact TC.ps_fromPF R hroot hinit ht h hQ i o1 hi hmi hF (Or.inl h3) hjob' hlo'
    · obtain ⟨hnA, hQ, hF⟩ := TC.ps_core4 R hroot h i o1 hi' h4' hne1 hi h4 hmi
        (hlo'.trans hhead)
      exact TC.ps_fromPF R hroot hinit ht h hQ i o1 hi hmi hF (Or.inr ⟨h4, hnA⟩) hjob' hlo'

/-- **`ProbeOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.probe_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.ProbeOk R (t + 1) (TC.nextHome R (t + 1) home) :=
  TC.ps_probe R hroot hinit ht h

/-- **`WalkOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.walk_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.WalkOk R (t + 1) (TC.nextHome R (t + 1) home) :=
  TC.walk_succ_core R hroot hinit ht h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
