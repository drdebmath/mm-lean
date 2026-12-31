module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeHead
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeRecI10
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeRecJ

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, `OwnMode` I10/J1/J2 after one round (hub task 3741 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: targets of recorded moves, Retrace owners and
carried siblings after one round.  Piece of `TC.mode_succ` (`Run/TCModeSucc.lean`), from the
20-clause certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`).  Restubbed after the third
extension ruling of 14 Dec 19:44: `h.uns : TC.UnsOk R t` supplies an unsettled agent for a stage-`3`
decider (U1), so `decideDfs`'s `newOwner` is not the default root (the #3844 fragment), and its
preservation `TC.uns_succ` is part of this piece (with the remaining unsettled non-designee after
kind `2`, U2).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnMode` I10, J1 and J2 hold at round `t + 1` | `TC.mode_rec_succ` | PROVED (from `TC.Cert` at round `t`, 31 fields), assembled from `TC.mode_rec_i10` (#3852, `Run/TCModeRecI10.lean`) and `TC.mode_rec_j` (#3853, `Run/TCModeRecJ.lean`) |
| the same: `TC.UnsOk` holds at round `t + 1` | `TC.uns_succ` | PROVED (from `TC.Cert` at round `t`) |
| (helpers) one member step (`TC.UsM`, `TC.us_step`), one round (`TC.UsR`, `TC.us_run`), a vacating owner copies its group's record (`TC.us_vac`, as `TC.ta_ackS`), a role-`2` agent leaves only by an acknowledged forward designation (`TC.us_exec_run`) | `TC.us_*` | PROVED |

Proof of `TC.uns_succ`.  An unsettled agent leaves role `2` only as the designee of an executed
kind-`2` record that its owner acknowledged (`TC.us_exec_run`), and then `DecSyncOk` S4 puts every
member outside `DEC` in stage `0` with the record's mode.  So a DFS record with `dmode = 0` keeps the
unsettled non-designee that U2 gives (`Agree`, `BasicOk`; `TC.us_P`).  U1 at `t + 1`: the member was
in DFS mode outside `DEC` (U1 at `t`, and S4 if that agent leaves), or it executed a record with
`dmode = 0` (`ShapeOk` for kind `1`, `DecKindOk` for kinds `4`/`5`); a vacating owner is in `DEC`.
U2 at `t + 1`: a kept record uses U2 at `t`; a fresh stage-`3` kind-`2` decision with `mode' = 0` has
two unsettled members with distinct labels, so one is not the designee, and it stays unsettled
(S4 would put the deciding member in stage `0`); a fresh kind `1`/`3` decision uses U1 at `t`; a
vacating owner's record is its group's record (`RecOk` M2 and `TC.ack_agree`), so U2 at `t` applies.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The owner condition under which a DFS-mode member executes its record. -/
def TC.UsOwn (me : View) (os : List View) : Prop :=
  (∃ o ∈ me :: os, o.lab = me.r.head ∧ o.r.tick = me.r.dtgt) ∨
    (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true))

/-- In a list with distinct labels and two elements, some element avoids a given label. -/
theorem TC.us_two {l : List View} (hnd : (l.map View.lab).Nodup) (h2 : 2 ≤ l.length) (x : ℕ) :
    ∃ u ∈ l, u.lab ≠ x := by
  match l, hnd, h2 with
  | a :: b :: _, hnd, _ =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    by_cases ha : a.lab = x
    · exact ⟨b, by simp, fun hb => hnd.1.1 (ha.trans hb.symm)⟩
    · exact ⟨a, by simp, ha⟩

/-- A kind-`2` DFS decision in DFS mode (`mode' = 0`) leaves an unsettled member that is not the
designee (`decideDfs`: `mode' = 0` iff at least two unsettled members). -/
theorem TC.us_dfs2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hnd : (ms.map View.lab).Nodup) (hk : (decideDfs deg revN o ms G).kind = 2)
    (hm : (decideDfs deg revN o ms G).mode' = 0) :
    ∃ u ∈ ms, u.role = 2 ∧ (decideDfs deg revN o ms G).new ≠ u.lab + 1 := by
  have hnd' : (((ms.filter (fun m : View => m.role == 2))).map View.lab).Nodup :=
    hnd.sublist (List.Sublist.map _ List.filter_sublist)
  generalize hd : decideDfs deg revN o ms G = d at hk hm ⊢
  have : d.kind = 2 → d.mode' = 0 → 2 ≤ (ms.filter (fun m : View => m.role == 2)).length ∧
      d.new = (((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab) + 1 := by
    rw [← hd]
    unfold decideDfs
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;>
      first | (intro hk; simp at hk; done) | (intro _ hm; simp at hm; done) |
        (intro _ _; exact ⟨by omega, rfl⟩)
  obtain ⟨h2, hn⟩ := this hk hm
  obtain ⟨u, hu, hl⟩ := TC.us_two hnd' h2 (((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab)
  rw [List.mem_filter, beq_iff_eq] at hu
  exact ⟨u, hu.1, hu.2, by rw [hn]; omega⟩

/-- **The shapes of one member step for `UnsOk`.** -/
def TC.UsM (_deg : ℕ) (_revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  (out.role = 1 ∧ me.r.stage = 4 ∧ me.r.dnew = me.lab + 1 ∧ (me.r.mode = 0 → TC.UsOwn me os)) ∨
  (out.role = me.role ∧ out.reg.stage ≠ 4 ∧ out.reg.mode = me.r.mode ∧ me.r.stage ≠ 4) ∨
  (out.role = me.role ∧ out.reg.stage ≠ 4 ∧ me.r.stage = 4 ∧ me.r.dkind ≠ 6 ∧
    (me.r.dkind = 1 → out.reg.mode = me.r.mode) ∧ (me.r.dkind ≠ 1 → out.reg.mode = me.r.dmode)) ∨
  (out.role = me.role ∧ out.reg.stage = 4 ∧ out.reg.mode = me.r.mode ∧ me.r.stage = 4 ∧
    out.reg.dkind = me.r.dkind ∧ out.reg.dnew = me.r.dnew ∧ out.reg.dmode = me.r.dmode) ∨
  (out.role = me.role ∧ out.reg.stage = 4 ∧ out.reg.mode = me.r.mode ∧ me.r.stage = 3 ∧
    me.r.mode = 0 ∧ ((((me :: os).filter isMem).map View.lab).Nodup → out.reg.dkind = 2 →
      out.reg.dmode = 0 → ∃ u ∈ (me :: os).filter isMem, u.role = 2 ∧ out.reg.dnew ≠ u.lab + 1)) ∨
  (out.role = me.role ∧ out.reg.stage = 4 ∧ out.reg.mode = me.r.mode ∧ me.r.stage = 0 ∧
    me.r.mode ≠ 0)

theorem TC.us_keep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.UsM deg revN me os ⟨me.role, me.r, none⟩ := by
  by_cases h : me.r.stage = 4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h, rfl, h, rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inl ⟨rfl, h, rfl, h⟩)

theorem TC.us_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hown : me.r.mode = 0 → TC.UsOwn me os) : TC.UsM deg revN me os (execute me) := by
  unfold TC.UsM execute
  simp only []
  split_ifs with h1 h6 hd
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp, hs, by simp at h1; omega,
      fun _ => rfl, fun h => absurd (by simpa using h1) h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs, rfl, hs, rfl, rfl, rfl⟩)))
  · exact Or.inl ⟨rfl, hs, by simp at hd; omega, hown⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [clearDec, clearScout], hs, by simpa using h6,
      fun h => absurd h (by simpa using h1), fun _ => by simp [clearDec, clearScout]⟩))

theorem TC.us_fresh (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (hS : me.r.stage = 3) (h0 : me.r.mode = 0) (r' : Reg) (hst : r'.stage = 4)
    (hmo : r'.mode = me.r.mode)
    (hk : r'.dkind = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind)
    (hn : r'.dnew = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new)
    (hm : r'.dmode = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).mode') :
    TC.UsM deg revN me os ⟨me.role, r', none⟩ := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hst, hmo, hS, h0, fun hnd h2 hm0 => ?_⟩))))
  rw [hk] at h2; rw [hm] at hm0; rw [hn]
  exact TC.us_dfs2 deg revN o _ _ hnd h2 hm0

set_option maxHeartbeats 1000000 in
/-- Every member step has one of the shapes `TC.UsM`. -/
theorem TC.us_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.UsM deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    have hw := TC.mh_walk deg revN me os h2
    refine Or.inr (Or.inl ⟨TC.bs_walk_role _ _ _ _, (TC.ds_walk_ps deg revN me os h2).2, hw.2.1,
      by omega⟩)
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact TC.us_keep _ _ _ _
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | exact TC.us_keep _ _ _ _
        | exact TC.us_exec _ _ _ _ hS (fun _ => Or.inl (by
            obtain ⟨h1, h2, -⟩ := TC.mh_find_some ‹_›
            exact ⟨_, h1, h2, beq_iff_eq.mp ‹_›⟩))
        | exact TC.us_exec _ _ _ _ hS (fun _ => Or.inr (TC.mh_find_none ‹_›))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [TC.bs_decideDfs_oreg_stage]; exact hS,
            TC.mh_oreg_mode _ _ _ _ _, hS,
            by have hd := sh_decRec_oreg deg revN me ((me :: os).filter isMem) me.r.gsz
               simp only [decRec, List.cons.injEq] at hd; exact hd.1,
            by have hd := sh_decRec_oreg deg revN me ((me :: os).filter isMem) me.r.gsz
               simp only [decRec, List.cons.injEq] at hd; exact hd.2.2.1,
            by have hd := sh_decRec_oreg deg revN me ((me :: os).filter isMem) me.r.gsz
               simp only [decRec, List.cons.injEq] at hd; exact hd.2.2.2.2.2.2.1⟩)))
        | exact TC.us_fresh deg revN me os _ hS h0 _ rfl rfl rfl rfl rfl
        | exact Or.inr (Or.inl ⟨rfl, by simp,
            by simp [clearScout, push, TC.mh_setS_mode, h0], by omega⟩)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact TC.us_keep _ _ _ _
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact TC.us_keep _ _ _ _
        | exact TC.us_exec _ _ _ _ ‹_› (fun h => absurd h h0)
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, ‹_›, h0⟩))))


/-- A step of a settled agent that turns it into a helper: the vacate branch of `stepSettled`. -/
theorem TC.us_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : (stepSettled deg revN me os).role = 3) :
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
      me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
      (stepSettled deg revN me os).reg.dkind = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).kind ∧
      (stepSettled deg revN me os).reg.dnew = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).new ∧
      (stepSettled deg revN me os).reg.dmode = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).mode' := by
  revert h3
  unfold stepSettled
  simp only []
  split
  · intro h; simp at h
  · rename_i g0 hg
    split_ifs with hc hv
    · intro _
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, rfl, rfl⟩
    · intro h; simp at h
    · intro h; simp at h

/-! ## The run -/

/-- The co-located members a member reads are members at its node (as `TC.ta_member_at`). -/
theorem TC.us_mem_at {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (v : View) (hv : v ∈ TC.msAt R t w) :
    ∃ j, IsMember R t j ∧ R.pos t j = R.pos t w ∧ v = viewOf (R.lt t j) := by
  unfold TC.msAt at hv
  obtain ⟨hv, hm⟩ := List.mem_filter.mp hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨w, (TC.isMem_viewOf _).mp hm, rfl, rfl⟩
  · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t w v hv
    exact ⟨a, (TC.isMem_viewOf _).mp hm, hpa, rfl⟩

/-- Helper anchors among the members a member reads are unique (as `TC.ta_anch`). -/
theorem TC.us_anch {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k) :
    ∀ u ∈ TC.msAt R t w, ∀ v ∈ TC.msAt R t w,
      u.role = 3 → v.role = 3 → 2 ≤ u.r.fLab → u.r.fLab = v.r.fLab → u.r.aPort = v.r.aPort →
      u = v := by
  have back (x : Fin n) (q : ℕ) (hq : q < R.G.degree x) :
      TC.mvP R.G (TC.mvP R.G x q) (sh_revOf (R.G.rev x) q) = x := by
    have hd := lt_of_lt_of_le hq (R.G.degree_le x)
    let p : Fin D := ⟨q, hd⟩
    simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
    rw [dite_eq_left (R.G.rev x p).isLt]
    exact R.G.rev_spec x p hq
  have anchor (j : Fin k) (hj : (R.lt t j).mem.data.val = 3)
      (hf : 2 ≤ (decode (R.lt t j).reg).fLab) :
      ∃ b, R.lab b + 2 = (decode (R.lt t j).reg).fLab ∧
        TC.mvP R.G (home b) (decode (R.lt t j).reg).aPort = home j := by
    obtain ⟨hq, hr, b, _, hl, hb⟩ := (h.anchors j (Or.inr hj)).1 hf
    exact ⟨b, hl, by rw [hb, hr]; exact back _ _ hq⟩
  intro u hu v hv ru rv hf he hp
  obtain ⟨j1, -, -, rfl⟩ := TC.us_mem_at R t w u hu
  obtain ⟨j2, -, -, rfl⟩ := TC.us_mem_at R t w v hv
  obtain ⟨x, hx, hxi⟩ := anchor j1 ru hf
  obtain ⟨y, hy, hyj⟩ := anchor j2 rv (he ▸ hf)
  change (decode (R.lt t j1).reg).fLab = (decode (R.lt t j2).reg).fLab at he
  change (decode (R.lt t j1).reg).aPort = (decode (R.lt t j2).reg).aPort at hp
  obtain rfl : x = y := R.hlab (by omega)
  rw [hp] at hxi
  rw [h.homes.1 j1 j2 (Or.inr (Or.inl ru)) (Or.inr (Or.inl rv)) (hxi.symm.trans hyj)]

/-- The labels a member reads are distinct. -/
theorem TC.us_nodup {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (c : Fin k) :
    (((viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem).map
      View.lab).Nodup := by
  apply List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    exact TC.bs_os_lab R t c v hv he
  · rw [← Multiset.coe_nodup, ← Multiset.map_coe, TC.osOf_coe, Multiset.map_map]
    unfold coLights
    rw [Multiset.map_map]
    refine Multiset.Nodup.map_on ?_ (Finset.nodup _)
    intro x _ y _ hxy
    simp only [Function.comp, viewOf, ARun.label_eq R t x, ARun.label_eq R t y,
      Option.getD_some] at hxy
    exact R.hlab hxy

/-- The owner condition of an execution is the acknowledgement `TC.Acked`. -/
theorem TC.us_acked {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (c : Fin k)
    (hown : TC.UsOwn ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩
      (sh_osOf (coLights (R.pos t) (R.lt t) c))) : TC.Acked R t c := by
  intro o ho hlo hro
  have hlv : ∀ a, (viewOf (R.lt t a)).lab = R.lab a := fun a => by
    simp [viewOf, ARun.label_eq R t a]
  rcases hown with ⟨v, hv, hvl, hvt⟩ | hnone
  · rcases List.mem_cons.mp hv with rfl | hv
    · have : o = c := R.hlab (hlo.trans hvl.symm)
      subst this; exact hvt
    · obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t c v hv
      have : o = a := R.hlab (by rw [hlo, ← hvl, hlv])
      subst this; exact hvt
  · exfalso
    have hrb : ((R.lt t o).mem.data.val == 1 || isMem (viewOf (R.lt t o))) = true := by
      rcases hro with e | e
      · simp [e]
      · simp [(TC.isMem_viewOf _).mpr e]
    by_cases hoc : o = c
    · subst hoc
      refine hnone _ List.mem_cons_self ⟨hlo, ?_⟩
      exact hrb
    · exact hnone (viewOf (R.lt t o)) (List.mem_cons_of_mem _ (TC.mh_mem_os R t hoc ho))
        ⟨by rw [hlv]; exact hlo, hrb⟩

/-- **One round of a member for `UnsOk`.** -/
def TC.UsR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    Prop :=
  ((R.lt (t + 1) c).mem.data.val = 1 ∧ (decode (R.lt t c).reg).stage = 4 ∧
    (decode (R.lt t c).reg).dnew = R.lab c + 1 ∧
    ((decode (R.lt t c).reg).mode = 0 → TC.Acked R t c)) ∨
  ((R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val ∧
    (decode (R.lt (t + 1) c).reg).stage ≠ 4 ∧
    (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode ∧
    (decode (R.lt t c).reg).stage ≠ 4) ∨
  ((R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val ∧
    (decode (R.lt (t + 1) c).reg).stage ≠ 4 ∧ (decode (R.lt t c).reg).stage = 4 ∧
    (decode (R.lt t c).reg).dkind ≠ 6 ∧
    ((decode (R.lt t c).reg).dkind = 1 →
      (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode) ∧
    ((decode (R.lt t c).reg).dkind ≠ 1 →
      (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).dmode)) ∨
  ((R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val ∧
    (decode (R.lt (t + 1) c).reg).stage = 4 ∧
    (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode ∧
    (decode (R.lt t c).reg).stage = 4 ∧
    (decode (R.lt (t + 1) c).reg).dkind = (decode (R.lt t c).reg).dkind ∧
    (decode (R.lt (t + 1) c).reg).dnew = (decode (R.lt t c).reg).dnew ∧
    (decode (R.lt (t + 1) c).reg).dmode = (decode (R.lt t c).reg).dmode) ∨
  ((R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val ∧
    (decode (R.lt (t + 1) c).reg).stage = 4 ∧
    (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode ∧
    (decode (R.lt t c).reg).stage = 3 ∧ (decode (R.lt t c).reg).mode = 0 ∧
    ((decode (R.lt (t + 1) c).reg).dkind = 2 → (decode (R.lt (t + 1) c).reg).dmode = 0 →
      ∃ u, IsMember R t u ∧ R.pos t u = R.pos t c ∧ (R.lt t u).mem.data.val = 2 ∧
        (decode (R.lt (t + 1) c).reg).dnew ≠ R.lab u + 1)) ∨
  ((R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val ∧
    (decode (R.lt (t + 1) c).reg).stage = 4 ∧
    (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode ∧
    (decode (R.lt t c).reg).stage = 0 ∧ (decode (R.lt t c).reg).mode ≠ 0)

set_option maxHeartbeats 1000000 in
/-- Every member at round `t` takes one of the rounds `TC.UsR`. -/
theorem TC.us_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hm : IsMember R t c) : TC.UsR R t c := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  obtain ⟨-, hbm, hbk, hbd, -, -, -⟩ := TC.mh_le hsc
  have hbn : (decode (R.lt t c).reg).dnew ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  by_cases ha : c ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t c ha
    unfold TC.UsR
    rw [hl]
    by_cases h4 : (decode (R.lt t c).reg).stage = 4
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4, rfl, h4, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inl ⟨rfl, h4, rfl, h4⟩)
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  have eV : viewOf (R.lt t c) = ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩ := by
    simp [viewOf, ARun.label_eq R t c]
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]
    rcases hm with h' | h'
    · simp only [step, show (viewOf (R.lt t c)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t c)).role = 3 from h']
  have hU := TC.us_step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  have hnd := TC.us_nodup R t c
  rw [hstep] at hU
  rw [eV] at hU hnd
  obtain ⟨-, -, -, -, -, -, f7, f8, f9, -⟩ := TC.tk_fin hdec
  obtain ⟨g1, g2, -⟩ := TC.mh_fin hdec
  have hB : 8 ≤ k + D + 8 := by omega
  unfold TC.UsR
  rw [f7, f8, f9, g1, g2, hrol]
  unfold TC.UsM at hU
  dsimp only at hU
  rcases hU with ⟨h1, hs4, hdn, ho⟩ | ⟨hr, hs, hmo, hs'⟩ | ⟨hr, hs, hs4, hk6, hk1, hk1'⟩ |
    ⟨hr, hs, hmo, hs4, hk, hn, hdm⟩ | ⟨hr, hs, hmo, hs3, h0, hfr⟩ | ⟨hr, hs, hmo, hs0, h0⟩
  · exact Or.inl ⟨h1, hs4, hdn, fun h0 => TC.us_acked R t c (ho h0)⟩
  · exact Or.inr (Or.inl ⟨hr, TC.mh_min_ne (by omega) hs, by rw [hmo]; omega, hs'⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hr, TC.mh_min_ne (by omega) hs, hs4, hk6,
      fun e => by rw [hk1 e]; omega, fun e => by rw [hk1' e]; omega⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, by rw [hs]; omega, by rw [hmo]; omega, hs4,
      by rw [hk]; omega, by rw [hn]; omega, by rw [hdm]; omega⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, by rw [hs]; omega, by rw [hmo]; omega,
      hs3, h0, fun e2 e0 => ?_⟩))))
    obtain ⟨u, hu, hu2, hun⟩ := hfr hnd (TC.mh_min_eq (by omega) e2) (TC.mh_min_eq (by omega) e0)
    rw [← eV] at hu
    obtain ⟨a, ham, hpa, rfl⟩ := TC.us_mem_at R t c u hu
    have hla : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
    rw [hla] at hun
    have := R.hlabk a
    exact ⟨a, ham, hpa, hu2, TC.mh_min_ne (by omega) hun⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, by rw [hs]; omega, by rw [hmo]; omega,
      hs0, h0⟩))))


set_option maxHeartbeats 1000000 in
open Classical in
/-- **A vacating owner copies the record of its group** (as in `TC.ta_ackS`): a settled agent that
becomes a member at `t + 1` holds a `DEC` record whose kind, designee and mode are those of a
DFS-mode member in stage `DEC` at round `t` (`RecOk` M2 and `TC.ack_agree`). -/
theorem TC.us_vac {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hr1 : (R.lt t c).mem.data.val = 1) (hm : IsMember R (t + 1) c) :
    (decode (R.lt (t + 1) c).reg).stage = 4 ∧ ∃ g, IsMember R t g ∧
      (decode (R.lt t g).reg).stage = 4 ∧ (decode (R.lt t g).reg).mode = 0 ∧
      (decode (R.lt (t + 1) c).reg).dkind = (decode (R.lt t g).reg).dkind ∧
      (decode (R.lt (t + 1) c).reg).dnew = (decode (R.lt t g).reg).dnew ∧
      (decode (R.lt (t + 1) c).reg).dmode = (decode (R.lt t g).reg).dmode := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have ha : c ∈ R.act t := by
    by_contra ha
    obtain ⟨-, hl⟩ := R.hidle t c ha
    unfold IsMember at hm
    rw [hl, hr1] at hm
    omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hstep : stepSettled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]
    simp only [step, show (viewOf (R.lt t c)).role = 1 from hr1]
  have h3 : out.role = 3 := by
    have hS := TC.tk_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      (fun h0 => (h.root c (by rw [← hlabc]; exact h0)).2) (TC.bs_os_lab R t c)
    rw [hstep] at hS
    rcases hS.2.2 with e | ⟨e, -⟩
    · exfalso
      unfold IsMember at hm
      rw [hrol, e] at hm
      omega
    · exact e
  have hst4 := (TC.mh_settled _ _ _ _ (by rw [hstep]; exact h3)).2.2.1
  rw [hstep] at hst4
  obtain ⟨-, -, -, -, -, -, f7, f8, f9, -⟩ := TC.tk_fin hdec
  obtain ⟨-, g2, -⟩ := TC.mh_fin hdec
  refine ⟨by rw [f7, hst4]; omega, ?_⟩
  obtain ⟨g0, hg0, hdecs, htick, hg0st, ek, en, em⟩ :=
    TC.us_settled _ _ _ _ (by rw [hstep]; exact h3)
  rw [hstep] at ek en em
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hpos, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs ek en em
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g := fun hA => htk (hA c hpos.symm hghead.symm (Or.inl hr1))
  -- (M2): the record of `g` is the decision `c` recomputes from the members `g` reads
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hpos.symm hghead.symm (Or.inl hr1) htk
  rw [hpos] at hrec
  have hXk := TC.mh_dfs_kind (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
  have hn : (decode (R.lt t g).reg).dnew = X.new := congrArg Reg.dnew hrec
  have hmd : (decode (R.lt t g).reg).dmode = X.mode' := congrArg Reg.dmode hrec
  -- the members: all at the node, in `DEC`, in DFS mode with head `lab c`
  have hcount : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rcases hXk with h1 | h1 | h1 | h1
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inl (hk.trans h1)⟩).2 hnackg
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inl (hk.trans h1))⟩).2 hnackg
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inr (hk.trans h1))⟩).2 hnackg
    · exact h.grp.2 g hgM hgs4 hgm0 (hk.trans h1) hnackg
  have hS : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab &&
        v.r.stage == 4) (viewOf (R.lt t a))) = true)).card = (decode (R.lt t g).reg).gsz := by
    rw [← hdecs, List.filter_filter, os_filter_length, TC.coLights_filter, Multiset.card_map,
      Finset.card_val]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    simp only [Bool.and_eq_true]
    exact and_congr_right fun _ => and_congr_right fun _ => and_comm
  have hsub : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab &&
        v.r.stage == 4) (viewOf (R.lt t a))) = true)) ⊆
      Finset.univ.filter (fun a => IsMember R t a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
    exact (TC.isMem_viewOf _).mp ha.2.2.1.1.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcount])
  have hall : ∀ a, IsMember R t a → R.pos t a = R.pos t c ∧ (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = R.lab c ∧ (decode (R.lt t a).reg).stage = 4 := by
    intro a ha
    have hm : a ∈ Finset.univ.filter (fun a => IsMember R t a) := by simpa using ha
    rw [← heq] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨hm.2.1, hm.2.2.1.1.2, ?_, hm.2.2.2⟩
    rw [← hlabc]; exact hm.2.2.1.2
  have hdt : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      (decode (R.lt t a).reg).dtgt = (decode (R.lt t g).reg).dtgt := by
    intro a ha hsa
    have he := congrArg (fun l => l.getD 3 0) (h.sync.1 a g ha hsa hgM hgs4)
    simp only [decRec] at he
    simpa using he
  have hnack : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      R.pos t a = R.pos t c → (decode (R.lt t a).reg).head = R.lab c → ¬ TC.Acked R t a := by
    intro a ha hsa hpa hha hA
    exact htk ((hA c hpa.symm hha.symm (Or.inl hr1)).trans (hdt a ha hsa))
  -- the members `g` reads are order-free
  have hgrp : ∀ a, R.pos t a = R.pos t g → ((R.lt t a).mem.data.val = 2 ∨
      (R.lt t a).mem.data.val = 3) →
      (decode (R.lt t a).reg).mode = 0 ∧ (decode (R.lt t a).reg).head = R.lab c :=
    fun a _ ha => ⟨(hall a ha).2.1, (hall a ha).2.2.1⟩
  have member (v : View)
      (hv : v ∈ (viewOf (R.lt t g) :: sh_osOf (coLights (R.pos t) (R.lt t) g)).filter isMem) :
      ∃ a, IsMember R t a ∧ v = viewOf (R.lt t a) := by
    obtain ⟨a, ha, -, rfl⟩ := TC.us_mem_at R t g v hv
    exact ⟨a, ha, rfl⟩
  have homei : R.pos t c = home c := h.tree.1 c hr1
  have hok : TC.MsOk (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c))
      ((viewOf (R.lt t g) :: sh_osOf (coLights (R.pos t) (R.lt t) g)).filter isMem) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hl
      obtain ⟨x, _, rfl⟩ := member a ha
      obtain ⟨y, _, rfl⟩ := member b hb
      simp only [viewOf, ARun.label_eq, Option.getD_some] at hl
      rw [R.hlab hl]
    · intro a ha b hb ra rb hf he hp'
      exact TC.us_anch R h g a ha b hb ra rb hf he hp'
    · intro a ha b hb hj' he
      obtain ⟨x, hx, rfl⟩ := member a ha
      obtain ⟨y, hy, rfl⟩ := member b hb
      rw [h.jobs.1 x y hx hy hj' he]
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := member a ha
      obtain ⟨hpx, hmx, hhx, hsx⟩ := hall x hx
      have jx := h.jobx x c hx hmx (Or.inr (Or.inr (Or.inr ⟨hsx, hnack x hx hsx hpx hhx⟩)))
        hhx.symm
      rw [← homei] at jx
      show (decode (R.lt t x).reg).job ≤ (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).length
      obtain ⟨jx1, jx2⟩ := jx
      by_cases hlt : (decode (R.lt t c).reg).ptr +
          (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab x)).card <
          (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (decode (R.lt t c).reg)).length
      · have := jx1 hlt; omega
      · have := jx2 (Nat.le_of_not_lt hlt); omega
  have hagree := TC.ack_agree R t g c hpos.symm hgM hr1 hgrp (R.G.degree (R.pos t c))
    (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t g).reg).gsz hok
  have hXF : X = decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
        (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
        (decode (R.lt t g).reg).gsz :=
    hX.symm.trans hagree.symm
  have hsg := sh_run_selfOk R t g
  rw [hkk g] at hsg
  obtain ⟨-, -, hbk, hbd, -, -, -⟩ := TC.mh_le hsg
  have hbn : (decode (R.lt t g).reg).dnew ≤ k + D + 8 := hsg _ (by simp [Reg.toList])
  refine ⟨g, hgM, hgs4, hgm0, ?_, ?_, ?_⟩
  · rw [f8, ek, ← hXF, ← hk]; omega
  · rw [f9, en, ← hXF, ← hn]; omega
  · rw [g2, em, ← hXF, ← hmd]; omega

/-- A role-`2` agent that leaves role `2` executes its own forward designation, acknowledged. -/
theorem TC.us_exec_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (j : Fin k)
    (hj2 : (R.lt t j).mem.data.val = 2) (hc : (R.lt (t + 1) j).mem.data.val ≠ 2) :
    TC.DfsRec R t j ∧ (decode (R.lt t j).reg).dkind = 2 ∧
      (decode (R.lt t j).reg).dnew = R.lab j + 1 ∧ TC.Acked R t j := by
  have hjm : IsMember R t j := Or.inl hj2
  rcases TC.us_run R h j hjm with ⟨-, hs4, hdn, hA⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ |
    ⟨hr, -⟩
  · have hk2 : (decode (R.lt t j).reg).dkind = 2 := by
      rcases h.basic.2.2.1 j hjm hs4 hdn with e | e | e
      · exact e
      · have := h.basic.2.2.2 j hjm hs4 hdn (Or.inl e); omega
      · have := h.basic.2.2.2 j hjm hs4 hdn (Or.inr e); omega
    have hm0 := h.dsync.1 j hjm hs4 (Or.inr (Or.inl hk2))
    exact ⟨⟨hjm, hs4, hm0, Or.inr (Or.inl hk2)⟩, hk2, hdn, hA hm0⟩
  all_goals exact absurd (hr.trans hj2) hc

/-- A DFS record with `dmode = 0` leaves an unsettled agent at `t + 1` that it does not
designate (`UnsOk` U2 and `Agree`). -/
theorem TC.us_P {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : TC.DfsRec R t i) (hd0 : (decode (R.lt t i).reg).dmode = 0) :
    ∃ j, (R.lt (t + 1) j).mem.data.val = 2 ∧
      ((decode (R.lt t i).reg).dkind = 2 → (decode (R.lt t i).reg).dnew ≠ R.lab j + 1) := by
  obtain ⟨j, hj2, hjn⟩ := h.uns.2 i hi hd0
  refine ⟨j, ?_, hjn⟩
  by_contra hc
  obtain ⟨⟨hjm, hjs, -, -⟩, hk2, hdn, -⟩ := TC.us_exec_run R h j hj2 hc
  have he := h.sync.1 i j hi.1 hi.2.1 hjm hjs
  simp only [decRec, List.cons.injEq] at he
  exact hjn (he.1.trans hk2) (he.2.2.1.trans hdn)

/-- When a role-`2` agent leaves role `2`, every member outside `DEC` is in stage `0` with the
record's mode (`DecSyncOk` S4). -/
theorem TC.us_S4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (j : Fin k)
    (hj2 : (R.lt t j).mem.data.val = 2) (hc : (R.lt (t + 1) j).mem.data.val ≠ 2) (m : Fin k)
    (hm : IsMember R t m) (hs : (decode (R.lt t m).reg).stage ≠ 4) :
    (decode (R.lt t m).reg).stage = 0 ∧
      (decode (R.lt t m).reg).mode = (decode (R.lt t j).reg).dmode := by
  obtain ⟨hD, -, -, hA⟩ := TC.us_exec_run R h j hj2 hc
  obtain ⟨hs0, -, hmo, -⟩ := h.dsync.2 j hD hA m hm hs
  exact ⟨hs0, hmo⟩

/-- A DFS-mode member outside `DEC` at round `t` gives an unsettled agent at `t + 1`. -/
theorem TC.us_A {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hm0 : (decode (R.lt t i).reg).mode = 0)
    (hs : (decode (R.lt t i).reg).stage ≠ 4) : ∃ j, (R.lt (t + 1) j).mem.data.val = 2 := by
  obtain ⟨j0, hj0⟩ := h.uns.1 i hi hm0 hs
  by_cases hc : (R.lt (t + 1) j0).mem.data.val = 2
  · exact ⟨j0, hc⟩
  obtain ⟨-, hmo⟩ := TC.us_S4 R h j0 hj0 hc i hi hs
  obtain ⟨hD, -⟩ := TC.us_exec_run R h j0 hj0 hc
  obtain ⟨j, hj, -⟩ := TC.us_P R h j0 hD (by rw [← hmo]; exact hm0)
  exact ⟨j, hj⟩

/-- **`OwnMode` I10, J1 and J2 after one round**: from the certificate at round `t` (after the
start phase), the targets of recorded DFS and Retrace moves, the owners at Retrace members' nodes and
the carried siblings are as `TC.OwnMode` requires at `t + 1`. -/
theorem TC.mode_rec_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode = 0 →
      (decode (R.lt (t + 1) i).reg).stage = 4 →
      ((decode (R.lt (t + 1) i).reg).dkind = 2 ∨ (decode (R.lt (t + 1) i).reg).dkind = 3) → ∃ a,
        R.lab a = (decode (R.lt (t + 1) i).reg).dhead ∧
        ((decode (R.lt (t + 1) i).reg).dkind = 2 → (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1) ∧
        ((TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
            TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport) ∨
          ((decode (R.lt (t + 1) i).reg).dkind = 2 ∧ (R.lt (t + 1) a).mem.data.val = 2 ∧
            (decode (R.lt (t + 1) a).reg).stage = 3 ∧ (decode (R.lt (t + 1) a).reg).mode = 0 ∧
            R.pos (t + 1) a = R.pos (t + 1) i))) ∧
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
      (decode (R.lt (t + 1) i).reg).stage = 0 →
      ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a = R.pos (t + 1) i ∧
        ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a) ∧
        TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).mode (decode (R.lt (t + 1) i).reg).carry) ∧
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
      (decode (R.lt (t + 1) i).reg).stage = 4 →
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) →
      ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
          TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport ∧
        ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a ∨
          (IsMember R (t + 1) a ∧ (decode (R.lt (t + 1) a).reg).stage = 0 ∧
            (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 ∧ R.pos (t + 1) a = R.pos (t + 1) i)) ∧
        TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode (decode (R.lt (t + 1) i).reg).dcarry) := by
  exact ⟨TC.mode_rec_i10 R hroot hinit ht h, TC.mode_rec_j R hroot hinit ht h⟩

/-- **An unsettled agent remains after one round** (clause 20, ruling 14 Dec 19:44): an unsettled
agent stops being unsettled only as the designee of an executed kind-`2` record; a kind-`2` record with
`dmode = 0` was decided with at least two unsettled members (`decideDfs`: `mode' = 0` iff
`unsettled.length ≥ 2`), so an unsettled non-designee remains; kinds `1`/`3`/`6` settle nobody and a
vacating owner adds a helper. -/
theorem TC.uns_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.UnsOk R (t + 1) := by
  have hrole : ∀ i, IsMember R (t + 1) i → (R.lt t i).mem.data.val = 1 ∨ IsMember R t i := by
    intro i _
    have := h.basic.2.1 i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember
    omega
  refine ⟨fun i hi hm0 hs => ?_, fun i hi hd0 => ?_⟩
  · rcases hrole i hi with hr1 | him
    · exact absurd (TC.us_vac R h i hr1 hi).1 hs
    · rcases TC.us_run R h i him with ⟨h1, -⟩ | ⟨-, -, hmo, hs'⟩ | ⟨-, -, hs4, hk6, hk1, hk1'⟩ |
        ⟨-, e4, -⟩ | ⟨-, e4, -⟩ | ⟨-, e4, -⟩
      · exfalso; unfold IsMember at hi; omega
      · exact TC.us_A R h i him (by rw [← hmo]; exact hm0) hs'
      · obtain ⟨hD, hd0⟩ : TC.DfsRec R t i ∧ (decode (R.lt t i).reg).dmode = 0 := by
          by_cases e1 : (decode (R.lt t i).reg).dkind = 1
          · have hm0' : (decode (R.lt t i).reg).mode = 0 := by rw [← hk1 e1]; exact hm0
            have hsh := h.shape.2.2.2.1 i him hs4 e1
            exact ⟨⟨him, hs4, hm0', Or.inl e1⟩, by rw [hsh.2.2.1]; exact hm0'⟩
          · have hd0 : (decode (R.lt t i).reg).dmode = 0 := by rw [← hk1' e1]; exact hm0
            have hdk := h.deck i him hs4
            by_cases hmi : (decode (R.lt t i).reg).mode = 0
            · rcases hdk.1 hmi with e | e | e | e
              · exact absurd e e1
              · exact ⟨⟨him, hs4, hmi, Or.inr (Or.inl e)⟩, hd0⟩
              · exact ⟨⟨him, hs4, hmi, Or.inr (Or.inr e)⟩, hd0⟩
              · exact absurd e hk6
            · exfalso
              rcases hdk.2.1 hmi with e | e | e
              · exact hdk.2.2 (Or.inl e) hd0
              · exact hdk.2.2 (Or.inr e) hd0
              · exact hk6 e
        obtain ⟨j, hj, -⟩ := TC.us_P R h i hD hd0
        exact ⟨j, hj⟩
      all_goals exact absurd e4 hs
  · obtain ⟨hi, hs4, hm0, hk⟩ := hi
    rcases hrole i hi with hr1 | him
    · obtain ⟨-, g, hgm, hgs, hgm0, ek, en, em⟩ := TC.us_vac R h i hr1 hi
      obtain ⟨j, hj, hjn⟩ := TC.us_P R h g ⟨hgm, hgs, hgm0, by rw [← ek]; exact hk⟩
        (by rw [← em]; exact hd0)
      exact ⟨j, hj, fun e => by rw [en]; exact hjn (by rw [← ek]; exact e)⟩
    · rcases TC.us_run R h i him with ⟨h1, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ |
        ⟨-, -, hmo, hs4', ek, en, em⟩ | ⟨-, -, hmo, hs3, hm0', hfr⟩ | ⟨-, -, hmo, -, hmi⟩
      · exfalso; unfold IsMember at hi; omega
      · exact absurd hs4 e
      · exact absurd hs4 e
      · obtain ⟨j, hj, hjn⟩ := TC.us_P R h i
          ⟨him, hs4', by rw [← hmo]; exact hm0, by rw [← ek]; exact hk⟩ (by rw [← em]; exact hd0)
        exact ⟨j, hj, fun e => by rw [en]; exact hjn (by rw [← ek]; exact e)⟩
      · by_cases e2 : (decode (R.lt (t + 1) i).reg).dkind = 2
        · obtain ⟨u, -, -, hu2, hun⟩ := hfr e2 hd0
          refine ⟨u, ?_, fun _ => hun⟩
          by_contra hc
          have := (TC.us_S4 R h u hu2 hc i him (by omega)).1
          omega
        · obtain ⟨j, hj⟩ := TC.us_A R h i him hm0' (by omega)
          exact ⟨j, hj, fun e => absurd e e2⟩
      · exact absurd (hmo.symm.trans hm0) hmi

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
