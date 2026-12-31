module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCBasicSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCScoutSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCHomesSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCDiscSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCAnchorsSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCGroupSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCJobsSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCMsOk

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate holds on every round (hub task 3722, for #512)

The joint DFS record invariant of `rootedRule` ([Pattanayak2025OptimalAsync] Alg. 2-6, Thm 2 p. 19):
`TC.Cert R t home disc` (`Run/TraversalCertificateDefs.lean`: owners and their homes, parent, last
and sibling records, discovery stamps, anchors, scouts, group, jobs, decision agreement and
acknowledgement) holds at every round after the start phase (`TC.cert_all`), by initialisation
(`TC.cert_init`) and round preservation (`TC.cert_succ`, clause by clause in the `Run/TC*Succ.lean`
subtasks; simultaneous moves are handled inside each clause, as co-moving members execute one
record).  The projections give the facts owed to the consumers without any uniqueness assumption
taken from a downstream proof:

* #3453: `Good` (`TC.good_of_cert`: agreement, forward targets unvisited, retrace targets free);
* #3517: clauses C3/C4 of `MacroInv` at barriers (`TC.cert_c3c4`);
* #3696: the members are order-free when all scouts are back (`TC.cert_msOk`, with
  `TC.ack_agree` the owner's acknowledgement computes the members' decision).

The refuted charge inequality (#3545, #3723) is not used.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: the certificate holds after the start phase | `TC.cert_init` | PROVED (`Run/TraversalCertificateDefs.lean`, 32 clauses; clause 32 `TC.HelperDepOk` vacuous (no helper at the start); the first part of clause 28 by `TC.walk_init`) |
| the same: one round preserves it | `TC.cert_succ` | PROVED here from the clause theorems of the `Run/TC*Succ.lean` files and their pieces (the file builds with standard axioms only; the 32 clause theorems are listed in `TC.cert_succ`; the remarks on subtasks that follow are the history of the restubbing rulings, and no clause is left open here; clause 32 `TC.HelperDepOk` (sixth extension, ruling 15 Dec on #3941: helpers have `dep = 1`) by `TC.hdep_succ`, proved in this file; clauses 29-31 (fifth extension, ruling 15 Dec 05:45: `TC.TgtOk`, `TC.RetStopOk`, `TC.RetDesOk`, closing fragments E, G, H, F of #3745, `CexRetStop` of #3746 and both `CexRetGrp` fragments of #3853) from `TC.tgt_succ`, `TC.retStop_succ`, `TC.retDes_succ` (#3745, restubbed 15 Dec; imported from `TCGroupSucc`); clauses 21-28 (fourth extension, ruling 14 Dec 23:43: E1-E5 and N1-N7) from `TC.desigAnch_succ`, `TC.loop0_succ` (#3744), `TC.stop_succ` (#3747), `TC.retGrp_succ`, `TC.retRec_succ`, `TC.dfsPos_succ` (#3745), `TC.shape_succ` (#3746), `TC.walk_succ` (#3742), restubbed 15 Dec, open; #3739, #3741, #3742, #3744-#3747 restubbed 14 Dec, open; clause 17 `TC.RootOk` from `TC.ds_root`, `Run/TCDiscSucc.lean`; clauses 18-20 `TC.GrpNode`, `TC.DecKindOk`, `TC.UnsOk` (ruling 14 Dec 19:44) from `TC.grp_succ` (#3842, `Run/TCTreeAck.lean`), `TC.deck_succ` (#3843, `Run/TCModeHead.lean`), `TC.uns_succ` (#3844, `Run/TCModeRec.lean`), restubbed, open) |
| the same: on every round after the start phase | `TC.cert_all` | PROVED here from `TC.cert_from`, `rootedRule_init` |
| the same: on every round from any given round `t0` with `InitState R t0` | `TC.cert_from` | PROVED here from `TC.cert_init`, `TC.cert_succ`, `inv_run` |
| projection to #3453 | `TC.good_of_cert` | PROVED |
| projection to #3517 (C3/C4) | `TC.cert_c3c4` | PROVED |
| projection to #3696 | `TC.cert_msOk` | PROVED in subtask #3748 (`Run/TCMsOk.lean`) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Clause 32 (`TC.HelperDepOk`): proved here -/

theorem TC.hd_setS (r : Reg) (i q : ℕ) : (setS r i q).dep = r.dep := by
  unfold setS; split <;> rfl

theorem TC.hd_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.dep = me.r.dep := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, TC.hd_setS]

theorem TC.hd_exec (me : View) : (execute me).role = 1 ∨ (execute me).reg.dep = me.r.dep := by
  unfold execute
  simp only []
  split_ifs <;> simp [clearDec, clearScout]

theorem TC.hd_oreg_vac (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).vac = true → (decideDfs deg revN o ms G).oreg.dep = 1 := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

theorem TC.hd_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.dep = 1 ∨ (decideDfs deg revN o ms G).oreg.dep = o.r.dep := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

theorem TC.hd_vac (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).vac = true) : (decideDfs deg revN o ms G).oreg.dep = 1 :=
  TC.hd_oreg_vac deg revN o ms G h

/-- One step of a member: settled, or `dep` kept or set to `1`, or the member is the designee of a
forward decision over the members it reads. -/
theorem TC.hd_mem (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = 1 ∨ (stepMember deg revN me os).reg.dep = me.r.dep ∨
      (stepMember deg revN me os).reg.dep = 1 ∨
      ∃ o, ((decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind == 2 &&
        me.lab + 1 == (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new) = true := by
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first
    | exact Or.inr (Or.inl (TC.hd_walk _ _ _ _))
    | (rcases TC.hd_exec me with h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h))
    | exact Or.inr (Or.inr (Or.inr ⟨_, ‹_›⟩))
    | (rcases TC.hd_oreg deg revN me ((me :: os).filter isMem) me.r.gsz with h | h
       · exact Or.inr (Or.inr (Or.inl h))
       · exact Or.inr (Or.inl h))
    | (right; left; simp [withDec, clearScout, push, TC.hd_setS])

/-- **One step keeps `dep = 1` on helpers.** -/
theorem TC.hd_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) (hdep : me.role = 3 → me.r.dep = 1)
    (hlab : ∀ v ∈ os, v.lab ≠ me.lab) (h0 : me.role = 3 → me.lab ≠ 0)
    (hr : (step deg revN me os).role = 3) : (step deg revN me os).reg.dep = 1 := by
  have hc : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  rcases hc with hc | hc | hc
  · have e : step deg revN me os = stepSettled deg revN me os := by simp [step, hc]
    rw [e] at hr ⊢
    revert hr
    unfold stepSettled
    simp only []
    repeat' (first | split_ifs | split)
    all_goals (try (intro hr; simp at hr; done))
    all_goals intro _; simp only [withDec]; exact TC.hd_vac _ _ _ _ _ ‹_›
  · have e : step deg revN me os = stepMember deg revN me os := by simp [step, hc]
    rw [e] at hr ⊢
    rcases TC.bs_stepMember_role deg revN me os with h | h <;> omega
  · have e : step deg revN me os = stepMember deg revN me os := by simp [step, hc]
    rw [e] at hr ⊢
    rcases TC.hd_mem deg revN me os with h | h | h | ⟨o, ho⟩
    · omega
    · rw [h]; exact hdep hc
    · exact h
    · exfalso
      rcases TC.st_desig deg revN o _ _ me.lab ho with hl | ⟨v, hv, hv2, hvl⟩
      · exact h0 hc hl
      · rcases List.mem_cons.1 (List.mem_of_mem_filter hv) with hv' | hv'
        · subst hv'; omega
        · exact hlab v hv' hvl

theorem TC.hd_clamp (B : ℕ) (r : Reg) : (Reg.clamp B r).dep = min r.dep B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- **`HelperDepOk` after one round** (sixth extension, ruling of 15 Dec on #3941): helper
creation (a vacating owner, `TC.hd_vac`), the forward designee (an unsettled agent, `TC.st_desig`),
Retrace settlement (role `1`) and every other member step (`TC.hd_mem`). -/
theorem TC.hdep_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (_hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (_hinit : InitState R t0) (_ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.HelperDepOk R (t + 1) := by
  have hhd := h.hdep
  intro i hi3
  by_cases ha : i ∈ R.act t
  · have e := (R.hact t i ha).2
    have hne := h.basic.2.1 i
    have hrole : 1 ≤ (viewOf (R.lt t i)).role ∧ (viewOf (R.lt t i)).role ≤ 3 := by
      have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
      exact ⟨by show 1 ≤ (R.lt t i).mem.data.val; omega,
        by show (R.lt t i).mem.data.val ≤ 3; omega⟩
    have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by
      simp [viewOf, ARun.label_eq R t i]
    have hdep : (viewOf (R.lt t i)).role = 3 → (viewOf (R.lt t i)).r.dep = 1 := hhd i
    have h0 : (viewOf (R.lt t i)).role = 3 → (viewOf (R.lt t i)).lab ≠ 0 := by
      intro h3 hl
      rw [hlabi] at hl
      have := (h.root i hl).1
      have h3' : (R.lt t i).mem.data.val = 3 := h3
      omega
    have hS := TC.hd_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2 hdep
      (TC.bs_os_lab R t i) h0
    have hR := TC.bs_step_role (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2
    have hreg := sh_rule_reg (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)
    have hmem := sh_rule_role (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)
    generalize teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = kk at hreg
    generalize step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out at hS hR hreg hmem
    have hdec : decode (R.lt (t + 1) i).reg = finish D kk out.reg := by
      rw [e, sh_relabel_reg, hreg, decode_encode]
    have hrol : (R.lt (t + 1) i).mem.data.val = out.role := by
      rw [e, sh_relabel_mem, hmem]
      exact TC.bs_roleFin (by show out.role < 4; omega)
    rw [hdec]
    rw [hrol] at hi3
    simp only [finish, TC.hd_clamp, hS hi3]
    omega
  · have e := (R.hidle t i ha).2
    rw [e] at hi3 ⊢
    exact hhd i hi3

/-- **Round preservation** of the traversal certificate: the thirty-two clauses at round `t + 1`. -/
theorem TC.cert_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.Cert R (t + 1) (TC.nextHome R (t + 1) home) (TC.nextDisc R t disc) :=
  ⟨TC.basic_succ R hroot hinit ht h, TC.tree_succ R hroot hinit ht h,
    TC.scout_succ R hroot hinit ht h, TC.mode_succ R hroot hinit ht h,
    TC.homes_succ R hroot hinit ht h, TC.disc_succ R hroot hinit ht h,
    TC.anchors_succ R hroot hinit ht h, TC.group_succ R hroot hinit ht h,
    TC.jobs_succ R hroot hinit ht h, TC.sync_succ R hroot hinit ht h,
    TC.port_succ R hroot hinit ht h, TC.rec_succ R hroot hinit ht h,
    TC.dsync_succ R hroot hinit ht h, TC.count_succ R hroot hinit ht h,
    TC.probe_succ R hroot hinit ht h, TC.jobx_succ R hroot hinit ht h,
    fun z hz => TC.ds_root R hinit (t + 1) (by omega) z hz,
    TC.grp_succ R hroot hinit ht h, TC.deck_succ R hroot hinit ht h,
    TC.uns_succ R hroot hinit ht h, TC.desigAnch_succ R hroot hinit ht h,
    TC.loop0_succ R hroot hinit ht h, TC.stop_succ R hroot hinit ht h,
    TC.retGrp_succ R hroot hinit ht h, TC.retRec_succ R hroot hinit ht h,
    TC.shape_succ R hroot hinit ht h, TC.dfsPos_succ R hroot hinit ht h,
    TC.walk_succ R hroot hinit ht h, TC.tgt_succ R hroot hinit ht h,
    TC.retStop_succ R hroot hinit ht h, TC.retDes_succ R hroot hinit ht h,
    TC.hdep_succ R hroot hinit ht h⟩

/-- **The certificate on every round from a given end of the start phase**: if `t0` satisfies
`InitState`, a certificate exists at every round `t ≥ t0`. -/
theorem TC.cert_from {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit0 : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have hz : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit0.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hz⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex hz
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
  have hall : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit ht h⟩
  exact fun t ht => hall t (le_trans hle ht)

/-- **The certificate on every round after the start phase** of a run of `rootedRule` from a rooted
start. -/
theorem TC.cert_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) :
    ∃ t0, InitState R t0 ∧ ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  obtain ⟨t0, h0, -⟩ := rootedRule_init R hroot
  exact ⟨t0, h0, TC.cert_from R hroot h0⟩

/-- **Projection to #3453**: the certificate gives `Good` (agreement, forward targets unvisited,
retrace targets free). -/
theorem TC.good_of_cert {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) : Good R t := by
  refine ⟨h.sync.1, ?_, ?_⟩
  · intro i hi hst _ _ hk4 hk5 hdn s hs j hj hpos
    have hk2 : (decode (R.lt t i).reg).dkind = 2 := by
      rcases h.basic.2.2.1 i hi hst hdn.symm with h2 | h4 | h5
      · exact h2
      · exact absurd h4 hk4
      · exact absurd h5 hk5
    have hhome := h.tree.2.1 i ⟨hi, hst, hdn.symm, Or.inl hk2⟩
    exact h.homes.2.2.2 i ⟨hi, hst, hk2, hdn.symm⟩ ⟨s, hs, j, hj, hpos.trans hhome.symm⟩
  · intro i hi hst hk hdn j hj hpos
    have h3 := h.basic.2.2.2 i hi hst hdn.symm hk
    have hhome := h.tree.2.1 i ⟨hi, hst, hdn.symm, Or.inr hk⟩
    have hj' := h.tree.1 j hj
    have := h.homes.1 j i (Or.inl hj) (Or.inr (Or.inl h3)) (hj'.symm.trans (hpos.trans hhome.symm))
    subst this
    omega

/-- **Projection to #3517** (clauses C3/C4 of `MacroInv`): at a barrier, a DFS-mode member stands with
the owner of its head, settled or a member; a Retrace-mode member stands with a settled agent. -/
theorem TC.cert_c3c4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    (Barrier R t → ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
      ∃ o, R.lab o = (decode (R.lt t i).reg).head ∧ R.pos t o = R.pos t i ∧
        ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o)) ∧
    (Barrier R t → ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 →
      ∃ o, R.pos t o = R.pos t i ∧ (R.lt t o).mem.data.val = 1) := by
  have h1 := h.tree.1
  have h6a := h.mode.1
  have hj1 := h.mode.2.2.2.1
  refine ⟨fun hb i hi hm => ?_, fun hb i hi hm => ?_⟩
  · have hs : (decode (R.lt t i).reg).stage = 0 := (hb.2 i i hi hi).2
    obtain ⟨o, hl, ht, hh⟩ := h6a i hi hm
    have hbase : TC.baseOf R t i = R.pos t i := by simp [TC.baseOf, hs]
    rcases ht with h1o | h3o | ⟨hmo, -⟩
    · exact ⟨o, hl, (h1 o h1o).trans (hh.trans hbase), Or.inl h1o⟩
    · have hmo : IsMember R t o := Or.inr h3o
      exact ⟨o, hl, (hb.2 o i hmo hi).1, Or.inr hmo⟩
    · exact ⟨o, hl, (hb.2 o i hmo hi).1, Or.inr hmo⟩
  · have hs : (decode (R.lt t i).reg).stage = 0 := (hb.2 i i hi hi).2
    obtain ⟨a, -, hh, hr, -⟩ := hj1 i hi hm hs
    rcases hr with h1a | ⟨hma, hsa, -⟩
    · exact ⟨a, (h1 a h1a).trans hh, h1a⟩
    · have := (hb.2 a a hma hma).2
      omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
