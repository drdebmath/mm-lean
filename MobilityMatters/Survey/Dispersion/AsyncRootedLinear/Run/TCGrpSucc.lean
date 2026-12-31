module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCMsOk

@[expose] public section

/-!
# Runs of `rootedRule`: `TC.GrpNode` after one round (#3842 piece)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `TC.GrpNode` holds at round `t + 1` | `TC.grp_succ_core` | PROVED (used by `TC.grp_succ` in `Run/TCTreeAck.lean`) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

private theorem grp_fin_fields {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.tick = min r.tick (k + D + 8) ∧ r'.stage = min r.stage (k + D + 8) ∧
    r'.gsz = min r.gsz (k + D + 8) ∧ r'.head = min r.head (k + D + 8) ∧
    r'.mode = min r.mode (k + D + 8) ∧ r'.dkind = min r.dkind (k + D + 8) ∧
    r'.dtgt = min r.dtgt (k + D + 8) := by
  subst h; cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

private theorem grp_selfOk_fields {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (c : Fin k) (hkk : (decode (R.lt t c).reg).kk = k) :
    (decode (R.lt t c).reg).tick ≤ k + D + 8 ∧ (decode (R.lt t c).reg).stage ≤ k + D + 8 ∧
    (decode (R.lt t c).reg).gsz ≤ k + D + 8 ∧ (decode (R.lt t c).reg).head ≤ k + D + 8 ∧
    (decode (R.lt t c).reg).mode ≤ k + D + 8 ∧ (decode (R.lt t c).reg).dkind ≤ k + D + 8 ∧
    (decode (R.lt t c).reg).dtgt ≤ k + D + 8 := by
  have hsc := sh_run_selfOk R t c
  rw [hkk] at hsc
  exact ⟨hsc _ (by simp [Reg.toList]), hsc _ (by simp [Reg.toList]), hsc _ (by simp [Reg.toList]),
    hsc _ (by simp [Reg.toList]), hsc _ (by simp [Reg.toList]), hsc _ (by simp [Reg.toList]),
    hsc _ (by simp [Reg.toList])⟩

private theorem grp_decideDfs_oreg_fields (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View)
    (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.tick = 1 - o.r.tick ∧
    (decideDfs deg revN o ms G).oreg.head = o.r.head ∧
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode ∧
    (decideDfs deg revN o ms G).oreg.gsz = o.r.gsz ∧
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage := by
  dsimp only [decideDfs]
  split
  · split_ifs <;> simp
  · split
    · split_ifs <;> simp
    · simp

private theorem grp_split_kind {x : ℕ} (h : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6) :
    (x = 1 ∨ x = 2 ∨ x = 3) ∨ x = 6 := by
  rcases h with h | h | h | h <;> simp [h]

private theorem grp_exec_tick (me : View) : (execute me).reg.tick = me.r.tick := by
  dsimp only [execute]; split_ifs <;> simp [clearScout, clearDec, homeOnly]

private theorem grp_exec_stay (me : View) (hm : (execute me).role = 2 ∨ (execute me).role = 3)
    (hs : (execute me).reg.stage = 4) :
    (execute me).reg = me.r ∧ (execute me).move = none := by
  dsimp only [execute] at hm hs ⊢
  split_ifs at hm hs ⊢ <;> simp_all [clearScout, clearDec]

private theorem grp_stepSettled_tick_keep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hno : ∀ g0 ∈ os.filter (fun v => isMem v && (v.r.mode == 0) && (v.r.head == me.lab)),
      g0.r.stage = 4 → me.r.tick = g0.r.dtgt) :
    (stepSettled deg revN me os).reg.tick = me.r.tick := by
  dsimp only [stepSettled]
  cases hhd : (os.filter (fun v => isMem v && (v.r.mode == 0) && (v.r.head == me.lab))).head? with
  | none => rfl
  | some g0 =>
    dsimp only
    split_ifs with hcond hvac
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      exact hcond.1.2 (hno g0 (List.mem_of_head? hhd) hcond.2)
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      exact hcond.1.2 (hno g0 (List.mem_of_head? hhd) hcond.2)
    · rfl

private theorem grp_stepMember_tick (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage = 0 ∨ (me.r.stage = 4 ∧ (me.r.mode = 0 → me.r.tick = me.r.dtgt))) :
    (stepMember deg revN me os).reg.tick = me.r.tick := by
  dsimp only [stepMember]
  have h2f : (me.r.stage == 2) = false := by
    rcases hs with h0 | ⟨h4, -⟩
    · simp [h0]
    · simp [h4]
  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  by_cases hm0 : me.r.mode = 0
  · simp only [hm0, beq_self_eq_true, ↓reduceIte]
    rcases hs with h0 | ⟨h4, ht⟩
    · simp only [h0]
      cases List.find? (fun v => (v.lab == me.r.head) && ((v.role == 1) || isMem v)) (me :: os) with
      | none => rfl
      | some _ => simp only; split_ifs <;> simp [clearScout]
    · simp only [h4]
      cases List.find? (fun v => (v.lab == me.r.head) && ((v.role == 1) || isMem v)) (me :: os) with
      | none => exact grp_exec_tick me
      | some _ =>
        simp only
        have hne : (me.r.tick != me.r.dtgt) = false := by simp [ht hm0]
        simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact grp_exec_tick me
        · rfl
  · have hm0f : (me.r.mode == 0) = false := by simp [hm0]
    simp only [hm0f, Bool.false_eq_true, ↓reduceIte]
    cases List.find? (fun v => v.lab ==
        (List.map (fun x => x.lab) (List.filter (fun v => v.role == 1) (me :: os))).foldl min
          ((List.filter (fun v => v.role == 1) (me :: os)).headD me).lab)
        (List.filter (fun v => v.role == 1) (me :: os)) with
    | none => rfl
    | some _ =>
      rcases hs with h0 | ⟨h4, -⟩
      · simp only [h0]; split_ifs <;> simp [withDec]
      · simp only [h4]; split_ifs
        · exact grp_exec_tick me
        · rfl

private theorem grp_stepMember_stage4_mode0_head (deg : ℕ) (revN : ℕ → ℕ) (me : View)
    (os : List View) (hs : me.r.stage = 4) (hm : me.r.mode = 0)
    (hrole : (stepMember deg revN me os).role = 2 ∨ (stepMember deg revN me os).role = 3)
    (hs' : (stepMember deg revN me os).reg.stage = 4) :
    (stepMember deg revN me os).reg.head = me.r.head := by
  dsimp only [stepMember] at hrole hs' ⊢
  simp only [hs, hm, show (4 == 2) = false by decide, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte] at hrole hs' ⊢
  cases hown : List.find? (fun v => (v.lab == me.r.head) && ((v.role == 1) || isMem v)) (me :: os) with
  | none =>
    simp only [hown] at hrole hs' ⊢
    rw [(grp_exec_stay me hrole hs').1]
  | some _ =>
    simp only [hown] at hrole hs' ⊢
    split_ifs at hrole hs' ⊢
    · exact (grp_decideDfs_oreg_fields deg revN me ((me :: os).filter isMem) me.r.gsz).2.1
    · rw [(grp_exec_stay me hrole hs').1]
    · rfl

private theorem grp_stepMember_mode_ne0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hm : me.r.mode ≠ 0) (hs2 : me.r.stage ≠ 2)
    (hrole : (stepMember deg revN me os).role = 2 ∨ (stepMember deg revN me os).role = 3)
    (hs' : (stepMember deg revN me os).reg.stage = 4) :
    (stepMember deg revN me os).reg.mode = me.r.mode := by
  dsimp only [stepMember] at hrole hs' ⊢
  have h2f : (me.r.stage == 2) = false := by simp [hs2]
  have h0f : (me.r.mode == 0) = false := by simp [hm]
  simp only [h2f, h0f, Bool.false_eq_true, ↓reduceIte] at hrole hs' ⊢
  cases hown : List.find? (fun v => v.lab ==
      (List.map (fun x => x.lab) (List.filter (fun v => v.role == 1) (me :: os))).foldl min
        ((List.filter (fun v => v.role == 1) (me :: os)).headD me).lab)
      (List.filter (fun v => v.role == 1) (me :: os)) with
  | none => rfl
  | some _ =>
    rw [hown] at hrole hs'
    cases hst : me.r.stage with
    | zero =>
      simp only [hst] at hrole hs' ⊢
      split_ifs <;> simp [withDec]
    | succ s =>
      cases s with
      | zero => rfl
      | succ s =>
        cases s with
        | zero => rfl
        | succ s =>
          cases s with
          | zero => rfl
          | succ s =>
            cases s with
            | zero =>
              simp only [hst] at hrole hs' ⊢
              split_ifs at hrole hs' ⊢
              · rw [(grp_exec_stay me hrole hs').1]
              · rfl
            | succ _ => rfl

private theorem grp_stepMember_stage01_mode0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hm : me.r.mode = 0) (hs : me.r.stage = 0 ∨ me.r.stage = 1 ∨ 5 ≤ me.r.stage) :
    (stepMember deg revN me os).reg.stage ≠ 4 := by
  dsimp only [stepMember]
  have h2f : (me.r.stage == 2) = false := by
    rcases hs with h0 | h1 | h5
    · simp [h0]
    · simp [h1]
    · simp only [beq_eq_false_iff_ne]; omega
  simp only [h2f, hm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rcases hs with h0 | h1 | h5
  · simp only [h0]
    cases List.find? (fun v => (v.lab == me.r.head) && ((v.role == 1) || isMem v)) (me :: os) with
    | none => simp [h0]
    | some _ => simp only; split_ifs <;> simp [h0]
  · simp only [h1]; split_ifs <;> simp [h1]
  · match hst : me.r.stage with
    | 0 | 1 | 2 | 3 | 4 => omega
    | s + 5 => simp [hst]

private theorem grp_stepMember_stage3_mode0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage = 3) (hm : me.r.mode = 0) :
    (stepMember deg revN me os).role = me.role ∧
    (stepMember deg revN me os).move = none ∧
    (stepMember deg revN me os).reg.mode = 0 ∧
    (stepMember deg revN me os).reg.head = me.r.head ∧
    (stepMember deg revN me os).reg.gsz = me.r.gsz ∧
    ((stepMember deg revN me os).reg.stage = 4 →
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length =
        me.r.gsz) := by
  dsimp only [stepMember]
  simp only [hs, hm, show (3 == 2) = false by decide, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  cases List.find? (fun v => (v.lab == me.r.head) && ((v.role == 1) || isMem v)) (me :: os) with
  | none => simp [hs, hm]
  | some _ =>
    simp only
    split_ifs with hlen hfwd
    · simp only [beq_iff_eq] at hlen
      exact ⟨rfl, rfl, by simp [withDec, hm], by simp [withDec], by simp [withDec], fun _ => hlen⟩
    · simp only [beq_iff_eq] at hlen
      exact ⟨rfl, rfl, by simp [withDec, hm], by simp [withDec], by simp [withDec], fun _ => hlen⟩
    · simp only [beq_iff_eq] at hlen
      exact ⟨rfl, rfl, by simp [withDec, hm], by simp [withDec], by simp [withDec], fun _ => hlen⟩
    · exact ⟨rfl, rfl, hm, rfl, rfl, fun h4 => by simp [hs] at h4⟩

open Classical in
private theorem grp_filter_os_len {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (c : Fin k) (q : View → Bool) :
    ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter q).length =
      (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
        q (viewOf (R.lt t a)) = true)).card := by
  rw [← Multiset.coe_card, TC.coe_filter, TC.osOf_coe, TC.coLights_filter, Multiset.card_map]
  rfl

open Classical in
private theorem grp_filter_msAt_len {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (w : Fin k) (hw : IsMember R t w) (q : View → Bool) :
    ((TC.msAt R t w).filter q).length =
      (Finset.univ.filter (fun a => R.pos t a = R.pos t w ∧ IsMember R t a ∧
        q (viewOf (R.lt t a)) = true)).card := by
  have hmemw : isMem (viewOf (R.lt t w)) = true := (TC.isMem_viewOf (R.lt t w)).2 hw
  have hms : (TC.msAt R t w).filter q =
      (if q (viewOf (R.lt t w)) = true then [viewOf (R.lt t w)] else []) ++
        ((sh_osOf (coLights (R.pos t) (R.lt t) w)).filter (fun v => isMem v && q v)) := by
    simp only [TC.msAt, List.filter_cons, hmemw, ↓reduceIte, List.filter_filter]
    split_ifs with hq
    · simp [Bool.and_comm]
    · simp [Bool.and_comm]
  rw [hms, List.length_append, grp_filter_os_len]
  have htail : (Finset.univ.filter (fun a => a ≠ w ∧ R.pos t a = R.pos t w ∧
      (isMem (viewOf (R.lt t a)) && q (viewOf (R.lt t a))) = true)) =
      (Finset.univ.filter (fun a => R.pos t a = R.pos t w ∧ IsMember R t a ∧
        q (viewOf (R.lt t a)) = true)).erase w := by
    ext a
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Bool.and_eq_true, TC.isMem_viewOf, IsMember]
  rw [htail]
  split_ifs with hq
  · have hw_in : w ∈ Finset.univ.filter (fun a => R.pos t a = R.pos t w ∧ IsMember R t a ∧
        q (viewOf (R.lt t a)) = true) := by simp [hw, hq]
    have hcard := Finset.card_erase_add_one hw_in
    simp only [List.length_singleton]; omega
  · have hw_nin : w ∉ Finset.univ.filter (fun a => R.pos t a = R.pos t w ∧ IsMember R t a ∧
        q (viewOf (R.lt t a)) = true) := by simp [hq]
    rw [Finset.erase_eq_of_notMem hw_nin]
    simp

private theorem grp_owner_eq_pos {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    {a b : Fin k} (ha : IsMember R t a) (hma : (decode (R.lt t a).reg).mode = 0)
    (hsa : (decode (R.lt t a).reg).stage ≠ 2) (hb : IsMember R t b)
    (hmb : (decode (R.lt t b).reg).mode = 0) (hsb : (decode (R.lt t b).reg).stage ≠ 2)
    (hhead : (decode (R.lt t a).reg).head = (decode (R.lt t b).reg).head) :
    R.pos t a = R.pos t b := by
  obtain ⟨oa, hloa, -, hoa⟩ := h.mode.1 a ha hma
  obtain ⟨ob, hlob, -, hob⟩ := h.mode.1 b hb hmb
  have heq : oa = ob := R.hlab (by omega)
  subst heq
  simp only [TC.baseOf, hsa, hsb, ↓reduceIte] at hoa hob
  rw [← hoa, hob]

/-- A settled agent that vacates in round `t` is already acknowledged at `t + 1`. -/
private theorem grp_settled_not_unacked {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (h1 : (R.lt t i).mem.data.val = 1) (hi1 : IsMember R (t + 1) i) :
    TC.Acked R (t + 1) i := by
  by_cases ha : i ∈ R.act t
  · obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
    have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by simp [viewOf, ARun.label_eq R t i]
    have hstep : stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
      simpa [step, viewOf, h1] using hout
    dsimp only [stepSettled] at hstep
    cases hhd : (List.filter (fun v => isMem v && (v.r.mode == 0) &&
        (v.r.head == (viewOf (R.lt t i)).lab))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).head? with
    | none =>
      rw [hhd] at hstep; subst hstep
      dsimp only at hrol; rcases hi1 with h2 | h3 <;> omega
    | some g0 =>
      rw [hhd] at hstep; dsimp only at hstep
      split_ifs at hstep with hcond hvac
      · subst hstep
        have hg0_mem : g0 ∈ List.filter (fun v => isMem v && (v.r.mode == 0) &&
            (v.r.head == (viewOf (R.lt t i)).lab))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := List.mem_of_head? hhd
        rw [List.mem_filter] at hg0_mem
        obtain ⟨a, -, -, ha_eq⟩ := TC.tk_os_mem R t i g0 hg0_mem.1
        have hhead_le : R.lab i ≤ k + D + 8 := by
          have hhd_eq : g0.r.head = R.lab i := by
            have := hg0_mem.2; simp only [Bool.and_eq_true, beq_iff_eq] at this
            rw [← hlabi]; exact this.2
          rw [← hhd_eq, ha_eq]
          exact (grp_selfOk_fields R t a (h.basic.1 a)).2.2.2.1
        obtain ⟨ftick, -, -, fhead, -, -, fdtgt⟩ := grp_fin_fields hdec
        simp only [withDec, clearScout, hlabi] at ftick fhead fdtgt
        have hhead1 : (decode (R.lt (t + 1) i).reg).head = R.lab i := by
          rw [fhead, min_eq_left hhead_le]
        have htick1 : (decode (R.lt (t + 1) i).reg).tick = (decode (R.lt (t + 1) i).reg).dtgt := by
          rw [ftick, fdtgt]
        intro o _ hlo _
        have hoi : o = i := R.hlab (by rw [hlo, hhead1])
        subst hoi; exact htick1
      · subst hstep; dsimp only at hrol; rcases hi1 with h2 | h3 <;> omega
      · subst hstep; dsimp only at hrol; rcases hi1 with h2 | h3 <;> omega
  · obtain ⟨-, hl⟩ := R.hidle t i ha
    rcases hi1 with h2 | h3 <;> rw [hl] at * <;> omega

/-- An already acknowledged DFS-mode DEC record that stays in stage `4` stays acknowledged. -/
private theorem grp_acked_persist {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 4)
    (hm : (decode (R.lt t i).reg).mode = 0)
    (hk : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6)
    (hi1 : IsMember R (t + 1) i) (hst1 : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hack : TC.Acked R t i) :
    TC.Acked R (t + 1) i := by
  have hdec_eq : decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t i).reg) :=
    agree_persist R hroot t i ⟨hi, hst⟩ ⟨hi1, hst1⟩
  have hdtgt1 : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt := by
    simp only [decRec, List.cons.injEq] at hdec_eq; exact hdec_eq.2.2.2.1
  have hhead1 : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
    by_cases ha : i ∈ R.act t
    · obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
      obtain ⟨-, fstage, -, fhead, -, -, -⟩ := grp_fin_fields hdec
      have hself := grp_selfOk_fields R t i (h.basic.1 i)
      have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
        rcases hi with h2 | h3
        · simpa [step, viewOf, h2] using hout
        · simpa [step, viewOf, h3] using hout
      have hrol' : out.role = 2 ∨ out.role = 3 := by
        rcases hi1 with h2 | h3
        · exact Or.inl (hrol ▸ h2)
        · exact Or.inr (hrol ▸ h3)
      have hst' : out.reg.stage = 4 := by omega
      rw [← hstep] at hrol' hst'
      have hhd := grp_stepMember_stage4_mode0_head (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hst hm hrol' hst'
      rw [hstep] at hhd
      rw [fhead, hhd]; exact min_eq_left hself.2.2.2.1
    · rw [(R.hidle t i ha).2]
  intro o _ hlo _
  rw [hhead1] at hlo
  rw [hdtgt1]
  obtain ⟨o0, hlo0, -, ho0⟩ := h.mode.1 i hi hm
  have ho_eq : o = o0 := R.hlab (by omega)
  subst ho_eq
  have ho_role := h.mode.2.1 i hi hm (by omega) o hlo
  have htick_t : (decode (R.lt t o).reg).tick = (decode (R.lt t i).reg).dtgt ∧
      ((R.lt t o).mem.data.val = 1 ∨
        ((R.lt t o).mem.data.val = 3 ∧
          ((decode (R.lt t o).reg).stage = 0 ∨ (decode (R.lt t o).reg).stage = 4))) := by
    rcases ho_role with ho1 | ho3
    · have hpos_o : R.pos t o = R.pos t i := by
        rw [h.tree.1 o ho1]; simpa [TC.baseOf, hst] using ho0
      exact ⟨hack o hpos_o hlo (Or.inl ho1), Or.inl ho1⟩
    · rcases grp_split_kind hk with hk123 | hk6
      · have hdfs : TC.DfsRec R t i := ⟨hi, hst, hm, hk123⟩
        by_cases hso : (decode (R.lt t o).reg).stage = 4
        · have hpos_o := (h.dpos i hdfs).1 o (Or.inr ho3) hso
          exact ⟨hack o hpos_o hlo (Or.inr (Or.inr ho3)), Or.inr ⟨ho3, Or.inr hso⟩⟩
        · have hso0 := (h.dsync.2 i hdfs hack o (Or.inr ho3) hso).1
          exact ⟨h.sync.2 i o hi hst hm hk123 ⟨o, Or.inr ho3, by omega, hso⟩ hlo,
            Or.inr ⟨ho3, Or.inl hso0⟩⟩
      · have hstop_o := h.stop i hi hst hm hk6 o (Or.inr ho3)
        have hso4 : (decode (R.lt t o).reg).stage = 4 := hstop_o.2.2.2 hack
        have hpos_o : R.pos t o = R.pos t i :=
          grp_owner_eq_pos R h (Or.inr ho3) hstop_o.2.1 (by omega) hi hm (by omega) hstop_o.2.2.1
        exact ⟨hack o hpos_o hlo (Or.inr (Or.inr ho3)), Or.inr ⟨ho3, Or.inr hso4⟩⟩
  rw [← htick_t.1]
  by_cases hao : o ∈ R.act t
  swap
  · rw [(R.hidle t o hao).2]
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t o hao (h.basic.1 o) (h.basic.2.1 o)
  have ftick := (grp_fin_fields hdec).1
  have hself_o := (grp_selfOk_fields R t o (h.basic.1 o)).1
  rcases htick_t.2 with ho1 | ⟨ho3, hso⟩
  · have hstep : stepSettled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) = out := by
      simpa [step, viewOf, ho1] using hout
    have htk := grp_stepSettled_tick_keep (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) (fun g0 hg0 hsa => by
        rw [List.mem_filter] at hg0
        obtain ⟨a, -, -, ha_eq⟩ := TC.tk_os_mem R t o g0 hg0.1
        have hma : IsMember R t a := by
          have := hg0.2; simp only [Bool.and_eq_true] at this
          rw [ha_eq, TC.isMem_viewOf] at this; exact this.1.1
        have hsa' : (decode (R.lt t a).reg).stage = 4 := by rw [ha_eq] at hsa; exact hsa
        have hagr := h.sync.1 a i hma hsa' hi hst
        simp only [decRec, List.cons.injEq] at hagr
        rw [ha_eq]; dsimp only [viewOf]; rw [htick_t.1, ← hagr.2.2.2.1])
    rw [hstep] at htk
    rw [ftick, htk]; exact min_eq_left hself_o
  · have hstep : stepMember (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) = out := by
      simpa [step, viewOf, ho3] using hout
    have htick_pre : (viewOf (R.lt t o)).r.stage = 0 ∨
        ((viewOf (R.lt t o)).r.stage = 4 ∧
          ((viewOf (R.lt t o)).r.mode = 0 →
            (viewOf (R.lt t o)).r.tick = (viewOf (R.lt t o)).r.dtgt)) := by
      rcases hso with h0 | h4
      · exact Or.inl h0
      · refine Or.inr ⟨h4, fun _ => ?_⟩
        have hagr := h.sync.1 o i (Or.inr ho3) h4 hi hst
        simp only [decRec, List.cons.injEq] at hagr
        simp only [viewOf]; rw [htick_t.1, ← hagr.2.2.2.1]
    have htk := grp_stepMember_tick (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) htick_pre
    rw [hstep] at htk
    rw [ftick, htk]; exact min_eq_left hself_o

open Classical in
/-- All group properties at round `t` forced by an unacked DFS-mode DEC member `i` at `t + 1`. -/
private theorem grp_t_state_of_open {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi1 : IsMember R (t + 1) i) (hst1 : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hm1 : (decode (R.lt (t + 1) i).reg).mode = 0)
    (hk1 : (decode (R.lt (t + 1) i).reg).dkind = 1 ∨ (decode (R.lt (t + 1) i).reg).dkind = 2 ∨
      (decode (R.lt (t + 1) i).reg).dkind = 3 ∨ (decode (R.lt (t + 1) i).reg).dkind = 6)
    (hna1 : ¬ TC.Acked R (t + 1) i) :
    IsMember R t i ∧
    ((decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4) ∧
    (decode (R.lt t i).reg).mode = 0 ∧
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
    (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧
    R.pos (t + 1) i = R.pos t i ∧
    (∀ a, IsMember R t a →
      ((decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4) ∧
      (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = (decode (R.lt t i).reg).head ∧
      R.pos t a = R.pos t i ∧
      ((decode (R.lt t a).reg).stage = 4 → ¬ TC.Acked R t a)) ∧
    (Finset.univ.filter (fun a => IsMember R t a)).card = (decode (R.lt t i).reg).gsz ∧
    ((decode (R.lt t i).reg).stage = 4 →
      (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt) := by
  have hi : IsMember R t i := by
    have hlt := (R.lt t i).mem.data.isLt
    have hne := h.basic.2.1 i
    have hne1 : (R.lt t i).mem.data.val ≠ 1 := fun h1 =>
      hna1 (grp_settled_not_unacked R h i h1 hi1)
    unfold IsMember; unfold rootedDs at hlt; omega
  have hself_i := grp_selfOk_fields R t i (h.basic.1 i)
  have hi_step : ((decode (R.lt t i).reg).stage = 3 ∧
      ((TC.msAt R t i).filter (fun v => [3, 4].contains v.r.stage)).length =
        (decode (R.lt t i).reg).gsz ∨
      ((decode (R.lt t i).reg).stage = 4 ∧ ¬ TC.Acked R t i ∧
        ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
          (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6))) ∧
      (decode (R.lt t i).reg).mode = 0 ∧
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
      (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧
      R.pos (t + 1) i = R.pos t i := by
    by_cases ha : i ∈ R.act t
    swap
    · obtain ⟨hp, hl⟩ := R.hidle t i ha
      have hst : (decode (R.lt t i).reg).stage = 4 := by rwa [hl] at hst1
      have hm : (decode (R.lt t i).reg).mode = 0 := by rwa [hl] at hm1
      have hk : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
          (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6 := by
        rwa [hl] at hk1
      have hna : ¬ TC.Acked R t i := fun hack =>
        hna1 (grp_acked_persist R hroot h i hi hst hm hk hi1 hst1 hack)
      exact ⟨Or.inr ⟨hst, hna, hk⟩, hm, by rw [hl], by rw [hl], hp⟩
    obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
    obtain ⟨ftick, fstage, fgsz, fhead, fmode, -, -⟩ := grp_fin_fields hdec
    have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
      rcases hi with h2 | h3
      · simpa [step, viewOf, h2] using hout
      · simpa [step, viewOf, h3] using hout
    have hrol' : out.role = 2 ∨ out.role = 3 := by
        rcases hi1 with h2 | h3
        · exact Or.inl (hrol ▸ h2)
        · exact Or.inr (hrol ▸ h3)
    have hst' : out.reg.stage = 4 := by omega
    by_cases hs2 : (decode (R.lt t i).reg).stage = 2
    · exfalso
      have hw : out = walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
        simpa [stepMember, viewOf, hs2] using hstep.symm
      have hne4 := (TC.tk_walk_f (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hs2).2.2.2.2
      rw [← hw] at hne4; exact hne4 hst'
    by_cases hm0 : (decode (R.lt t i).reg).mode = 0
    swap
    · exfalso
      have hmode_le : (decode (R.lt t i).reg).mode ≤ k + D + 8 := hself_i.2.2.2.2.1
      rw [← hstep] at hrol' hst'
      have hmo_eq := grp_stepMember_mode_ne0 (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hm0 hs2 hrol' hst'
      rw [hstep] at hmo_eq; simp only [viewOf] at hmo_eq; omega
    by_cases hs3 : (decode (R.lt t i).reg).stage = 3
    · have h3 := grp_stepMember_stage3_mode0 (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hs3 hm0
      rw [hstep] at h3
      refine ⟨Or.inl ⟨hs3, h3.2.2.2.2.2 hst'⟩, hm0, ?_, ?_, by rw [hpos, h3.2.1]; rfl⟩
      · rw [fhead, h3.2.2.2.1]; exact min_eq_left hself_i.2.2.2.1
      · rw [fgsz, h3.2.2.2.2.1]; exact min_eq_left hself_i.2.2.1
    by_cases hs4 : (decode (R.lt t i).reg).stage = 4
    swap
    · exfalso
      have hother : (decode (R.lt t i).reg).stage = 0 ∨ (decode (R.lt t i).reg).stage = 1 ∨
          5 ≤ (decode (R.lt t i).reg).stage := by omega
      have hne4 := grp_stepMember_stage01_mode0 (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hm0 hother
      rw [hstep] at hne4; exact hne4 hst'
    -- `stage = 4`, `mode = 0`.
    have hk_t := (h.deck i hi hs4).1 hm0
    have hna_t : ¬ TC.Acked R t i := fun hack =>
      hna1 (grp_acked_persist R hroot h i hi hs4 hm0 hk_t hi1 hst1 hack)
    have hs4v : (viewOf (R.lt t i)).r.stage = 4 := hs4
    have hm0v : (viewOf (R.lt t i)).r.mode = 0 := hm0
    dsimp only [stepMember] at hstep
    simp only [hs4v, hm0v, show (4 == 2) = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] at hstep
    cases hown : List.find? (fun v => (v.lab == (viewOf (R.lt t i)).r.head) &&
        ((v.role == 1) || isMem v))
        (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) with
    | none =>
      simp only [hown] at hstep; subst hstep
      have hex := grp_exec_stay (viewOf (R.lt t i)) hrol' hst'
      refine ⟨Or.inr ⟨hs4, hna_t, hk_t⟩, hm0, ?_, ?_, by rw [hpos, hex.2]; rfl⟩
      · rw [fhead, hex.1]; exact min_eq_left hself_i.2.2.2.1
      · rw [fgsz, hex.1]; exact min_eq_left hself_i.2.2.1
    | some ow =>
      simp only [hown] at hstep
      split_ifs at hstep with hselfack hexec
      · exfalso
        subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hselfack
        have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by simp [viewOf, ARun.label_eq R t i]
        have hli_hd : R.lab i = (decode (R.lt t i).reg).head := by
          rw [← hlabi]; exact hselfack.1.1.1
        have hrecd := h.recd.2 i i hi hs4 hm0 rfl hli_hd (Or.inr hi) hselfack.2
        have horeg := grp_decideDfs_oreg_fields (R.G.degree (R.pos t i))
          (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (TC.msAt R t i) (decode (R.lt t i).reg).gsz
        have hdtgt_eq : (decode (R.lt t i).reg).dtgt = 1 - (decode (R.lt t i).reg).tick := by
          have h1 := congrArg Reg.dtgt hrecd
          simp only [withDec] at h1
          rw [h1, horeg.1]; rfl
        have hdec_eq := agree_persist R hroot t i ⟨hi, hs4⟩ ⟨hi1, hst1⟩
        have hdtgt1 : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt := by
          simp only [decRec, List.cons.injEq] at hdec_eq; exact hdec_eq.2.2.2.1
        have horeg2 := grp_decideDfs_oreg_fields (R.G.degree (R.pos t i))
          (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)
          (viewOf (R.lt t i)).r.gsz
        have htick1 : (decode (R.lt (t + 1) i).reg).tick = 1 - (decode (R.lt t i).reg).tick := by
          rw [ftick]; dsimp only; rw [horeg2.1]; exact min_eq_left (by omega)
        have hhead1 : (decode (R.lt (t + 1) i).reg).head = R.lab i := by
          rw [fhead]; dsimp only; rw [horeg2.2.1]; dsimp only [viewOf]; rw [← hli_hd]
          exact min_eq_left (by rw [hli_hd]; exact hself_i.2.2.2.1)
        apply hna1
        intro o _ hlo _
        have hoi : o = i := R.hlab (by rw [hlo, hhead1])
        subst hoi; rw [htick1, hdtgt1, hdtgt_eq]
      · subst hstep
        have hex := grp_exec_stay (viewOf (R.lt t i)) hrol' hst'
        refine ⟨Or.inr ⟨hs4, hna_t, hk_t⟩, hm0, ?_, ?_, by rw [hpos, hex.2]; rfl⟩
        · rw [fhead, hex.1]; exact min_eq_left hself_i.2.2.2.1
        · rw [fgsz, hex.1]; exact min_eq_left hself_i.2.2.1
      · subst hstep
        refine ⟨Or.inr ⟨hs4, hna_t, hk_t⟩, hm0, ?_, ?_, by rw [hpos]; rfl⟩
        · rw [fhead]; exact min_eq_left hself_i.2.2.2.1
        · rw [fgsz]; exact min_eq_left hself_i.2.2.1
  -- Helper for any unacked DFS-mode stage-4 member `b` at round `t`.
  have hfrom_dec : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 →
      (decode (R.lt t b).reg).mode = 0 → ¬ TC.Acked R t b →
      (∀ a, IsMember R t a →
        ((decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4) ∧
        (decode (R.lt t a).reg).mode = 0 ∧
        (decode (R.lt t a).reg).head = (decode (R.lt t b).reg).head ∧
        R.pos t a = R.pos t b ∧
        ((decode (R.lt t a).reg).stage = 4 → ¬ TC.Acked R t a)) ∧
      (Finset.univ.filter (fun a => IsMember R t a)).card = (decode (R.lt t b).reg).gsz := by
    intro b hb hsb4 hmb0 hnab
    have hkb := (h.deck b hb hsb4).1 hmb0
    rcases grp_split_kind hkb with hk123 | hk6
    · have hdfs : TC.DfsRec R t b := ⟨hb, hsb4, hmb0, hk123⟩
      refine ⟨fun a ha => ?_, (h.count b hdfs).2 hnab⟩
      have hsa34 : (decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4 := by
        by_contra hne34; push Not at hne34
        apply hnab; intro o _ hlo _
        exact h.sync.2 b o hb hsb4 hmb0 hk123 ⟨a, ha, hne34.1, hne34.2⟩ hlo
      have hma_hd : (decode (R.lt t a).reg).mode = 0 ∧
          (decode (R.lt t a).reg).head = (decode (R.lt t b).reg).head := by
        rcases hsa34 with ha3 | ha4
        · rcases h.group.2.2.1 b a hb ha hsb4 (by omega) (by rcases hk123 with h1 | h2 | h3 <;> omega) with
            ⟨-, hm_a, hhd_a, -⟩ | ⟨h0, -⟩
          · exact ⟨by omega, hhd_a⟩
          · omega
        · have hc2 := h.group.2.1 b a hb ha hsb4 ha4
          exact ⟨by omega, hc2.2.2.1.symm⟩
      have hpos_a : R.pos t a = R.pos t b :=
        grp_owner_eq_pos R h ha hma_hd.1 (by omega) hb hmb0 (by omega) hma_hd.2
      refine ⟨hsa34, hma_hd.1, hma_hd.2, hpos_a, fun ha4 hacka => hnab ?_⟩
      have hagr := h.sync.1 a b ha ha4 hb hsb4
      simp only [decRec, List.cons.injEq] at hagr
      intro o hposo hlo hro
      rw [← hagr.2.2.2.1]
      exact hacka o (by rw [hposo, ← hpos_a]) (by rw [hlo, ← hma_hd.2]) hro
    · refine ⟨fun a ha => ?_, h.grp.2 b hb hsb4 hmb0 hk6 hnab⟩
      have hstop_a := h.stop b hb hsb4 hmb0 hk6 a ha
      have hpos_a : R.pos t a = R.pos t b :=
        grp_owner_eq_pos R h ha hstop_a.2.1 (by omega) hb hmb0 (by omega) hstop_a.2.2.1
      refine ⟨hstop_a.1, hstop_a.2.1, hstop_a.2.2.1, hpos_a, fun ha4 hacka => hnab ?_⟩
      have hagr := h.sync.1 a b ha ha4 hb hsb4
      simp only [decRec, List.cons.injEq] at hagr
      intro o hposo hlo hro
      rw [← hagr.2.2.2.1]
      exact hacka o (by rw [hposo, ← hpos_a]) (by rw [hlo, ← hstop_a.2.2.1]) hro
  obtain ⟨hcases, hm0, hhead1, hgsz1, hpos1⟩ := hi_step
  have hdtgt_pers : (decode (R.lt t i).reg).stage = 4 →
      (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt := fun hst4 => by
    have hdec_eq := agree_persist R hroot t i ⟨hi, hst4⟩ ⟨hi1, hst1⟩
    simp only [decRec, List.cons.injEq] at hdec_eq; exact hdec_eq.2.2.2.1
  rcases hcases with ⟨hst3, hlen3⟩ | ⟨hst4, hna4, -⟩
  · have hall : ∀ a, IsMember R t a →
        ((decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4) ∧
        (decode (R.lt t a).reg).mode = 0 ∧
        (decode (R.lt t a).reg).head = (decode (R.lt t i).reg).head ∧
        R.pos t a = R.pos t i ∧
        ((decode (R.lt t a).reg).stage = 4 → ¬ TC.Acked R t a) := by
      by_cases hex4 : ∃ b, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4
      · obtain ⟨b, hb, hsb4⟩ := hex4
        have hmb0 : (decode (R.lt t b).reg).mode = 0 := by
          by_contra hmb_ne
          have hkb := (h.deck b hb hsb4).2.1 hmb_ne
          have hret := (h.retg b hb hsb4 hmb_ne hkb).2.1 i hi (by omega)
          rcases hret with ⟨h0, -⟩ | ⟨h0, -⟩ <;> omega
        have hnab : ¬ TC.Acked R t b := fun hackb => by
          have hkb := (h.deck b hb hsb4).1 hmb0
          rcases grp_split_kind hkb with hk123 | hk6
          · have := (h.dsync.2 b ⟨hb, hsb4, hmb0, hk123⟩ hackb i hi (by omega)).1; omega
          · have := (h.stop b hb hsb4 hmb0 hk6 i hi).2.2.2 hackb; omega
        have hfb := (hfrom_dec b hb hsb4 hmb0 hnab).1
        have hbi := hfb i hi
        intro a ha
        have hba := hfb a ha
        exact ⟨hba.1, hba.2.1, by rw [hba.2.2.1, hbi.2.2.1], by rw [hba.2.2.2.1, hbi.2.2.2.1],
          hba.2.2.2.2⟩
      · push Not at hex4
        have hcard : (Finset.univ.filter (fun a => IsMember R t a)).card =
            (decode (R.lt t i).reg).gsz := h.group.2.2.2 hex4 i hi
        rw [grp_filter_msAt_len R t i hi] at hlen3
        have hsub : Finset.univ.filter (fun a => R.pos t a = R.pos t i ∧ IsMember R t a ∧
            ([3, 4].contains (viewOf (R.lt t a)).r.stage) = true) ⊆
            Finset.univ.filter (fun a => IsMember R t a) := by
          intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2.1
        have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hlen3, hcard])
        intro a ha
        have ha_in : a ∈ Finset.univ.filter (fun a => R.pos t a = R.pos t i ∧ IsMember R t a ∧
            ([3, 4].contains (viewOf (R.lt t a)).r.stage) = true) := by
          rw [heq_set]; simp [ha]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_cons,
          List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, viewOf] at ha_in
        have hc1 := h.group.1 i a hi ha (by omega) (hex4 a ha)
        exact ⟨ha_in.2.2, by omega, (hc1.2.2.1 hm0).symm, ha_in.1,
          fun ha4 => absurd ha4 (hex4 a ha)⟩
    have hcard_eq : (Finset.univ.filter (fun a => IsMember R t a)).card =
        (decode (R.lt t i).reg).gsz := by
      rw [← hlen3, grp_filter_msAt_len R t i hi]
      apply congrArg Finset.card
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_cons,
        List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, viewOf]
      constructor
      · intro ha; exact ⟨(hall a ha).2.2.2.1, ha, (hall a ha).1⟩
      · intro ha; exact ha.2.1
    exact ⟨hi, Or.inl hst3, hm0, hhead1, hgsz1, hpos1, hall, hcard_eq, hdtgt_pers⟩
  · have hfi := hfrom_dec i hi hst4 hm0 hna4
    exact ⟨hi, Or.inr hst4, hm0, hhead1, hgsz1, hpos1, hfi.1, hfi.2, hdtgt_pers⟩

open Classical in
/-- No settled agent vacates in a round with an unacked DFS-mode DEC member at `t + 1`. -/
private theorem grp_no_vac {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i)
    (hst_i : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4)
    (hm0 : (decode (R.lt t i).reg).mode = 0)
    (hhead1 : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head)
    (hna1 : ¬ TC.Acked R (t + 1) i)
    (hall : ∀ a, IsMember R t a →
      ((decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4) ∧
      (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = (decode (R.lt t i).reg).head ∧
      R.pos t a = R.pos t i ∧
      ((decode (R.lt t a).reg).stage = 4 → ¬ TC.Acked R t a))
    (hdtgt_pers : (decode (R.lt t i).reg).stage = 4 →
      (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt)
    (j : Fin k) (hj1 : (R.lt t j).mem.data.val = 1) (hj1m : IsMember R (t + 1) j) : False := by
  by_cases haj : j ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t j haj
    rcases hj1m with h2 | h3 <;> rw [hl] at * <;> omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t j haj (h.basic.1 j) (h.basic.2.1 j)
  have hstep : stepSettled (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
    simpa [step, viewOf, hj1] using hout
  dsimp only [stepSettled] at hstep
  cases hhd : (List.filter (fun v => isMem v && (v.r.mode == 0) &&
      (v.r.head == (viewOf (R.lt t j)).lab))
      (sh_osOf (coLights (R.pos t) (R.lt t) j))).head? with
  | none => rw [hhd] at hstep; subst hstep; dsimp only at hrol; rcases hj1m with h2 | h3 <;> omega
  | some g0 =>
    rw [hhd] at hstep; dsimp only at hstep
    split_ifs at hstep with hcond hvac
    · subst hstep
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      have hg0_mem := List.mem_of_head? hhd
      rw [List.mem_filter] at hg0_mem
      obtain ⟨a, -, ha_pos, ha_eq⟩ := TC.tk_os_mem R t j g0 hg0_mem.1
      have hma : IsMember R t a := by
        have := hg0_mem.2; simp only [Bool.and_eq_true] at this
        rw [ha_eq, TC.isMem_viewOf] at this; exact this.1.1
      have hsa4 : (decode (R.lt t a).reg).stage = 4 := by rw [ha_eq] at hcond; exact hcond.2
      have hma_all := hall a hma
      have hlabj : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
      have hlj : R.lab j = (decode (R.lt t i).reg).head := by
        have := hg0_mem.2; simp only [Bool.and_eq_true, beq_iff_eq] at this
        rw [ha_eq, hlabj] at this
        simp only [viewOf] at this
        rw [← this.2, hma_all.2.2.1]
      rcases hst_i with hst3 | hst4
      · have hcard_a : (Finset.univ.filter (fun x => IsMember R t x)).card =
            (decode (R.lt t a).reg).gsz := by
          have hka := (h.deck a hma hsa4).1 hma_all.2.1
          rcases grp_split_kind hka with hk123 | hk6
          · exact (h.count a ⟨hma, hsa4, hma_all.2.1, hk123⟩).2 (hma_all.2.2.2.2 hsa4)
          · exact h.grp.2 a hma hsa4 hma_all.2.1 hk6 (hma_all.2.2.2.2 hsa4)
        have hc := hcond.1.1
        rw [List.filter_filter, grp_filter_os_len, ha_eq] at hc
        have hlt : (decode (R.lt t a).reg).gsz <
            (Finset.univ.filter (fun x => IsMember R t x)).card := by
          rw [← show (viewOf (R.lt t a)).r.gsz = (decode (R.lt t a).reg).gsz from rfl, ← hc]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, by simp [hi], ?_⟩; simp [viewOf, hst3]
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
              TC.isMem_viewOf] at hx ⊢
            exact hx.2.2.2.1.1
        omega
      · have hagr := h.sync.1 a i hma hsa4 hi hst4
        simp only [decRec, List.cons.injEq] at hagr
        have htick_ne : (decode (R.lt t j).reg).tick ≠ (decode (R.lt t i).reg).dtgt := by
          rw [ha_eq] at hcond; simp only [viewOf] at hcond; rw [← hagr.2.2.2.1]; exact hcond.1.2
        have hpos_j : R.pos t j = R.pos t i := by rw [← ha_pos, hma_all.2.2.2.1]
        have hrecd := h.recd.2 i j hi hst4 hm0 hpos_j hlj (Or.inl hj1) htick_ne
        have horeg_i := grp_decideDfs_oreg_fields (R.G.degree (R.pos t i))
          (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t j)) (TC.msAt R t i)
          (decode (R.lt t i).reg).gsz
        have hdtgt_i : (decode (R.lt t i).reg).dtgt = 1 - (decode (R.lt t j).reg).tick := by
          have h1 := congrArg Reg.dtgt hrecd
          simp only [withDec] at h1
          rw [h1, horeg_i.1]; rfl
        have horeg_j := grp_decideDfs_oreg_fields (R.G.degree (R.pos t j))
          (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
          (List.filter (fun v => isMem v && (v.r.mode == 0) &&
            (v.r.head == (viewOf (R.lt t j)).lab)) (sh_osOf (coLights (R.pos t) (R.lt t) j)))
          g0.r.gsz
        have ftick := (grp_fin_fields hdec).1
        simp only [withDec, clearScout, horeg_j.1] at ftick
        have htick1_j : (decode (R.lt (t + 1) j).reg).tick =
            1 - (decode (R.lt t j).reg).tick := by
          rw [ftick]; exact min_eq_left (by omega)
        apply hna1
        intro o _ hlo _
        have hoj : o = j := R.hlab (by rw [hlo, hhead1, ← hlj])
        subst hoj
        rw [htick1_j, hdtgt_pers hst4, hdtgt_i]
    · subst hstep; dsimp only at hrol; rcases hj1m with h2 | h3 <;> omega
    · subst hstep; dsimp only at hrol; rcases hj1m with h2 | h3 <;> omega

open Classical in
/-- Every member at `t` stays a member at `t + 1` with `mode = 0` and `head = head_1 i`. -/
private theorem grp_mem_keep {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i)
    (hst_i : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4)
    (hm0 : (decode (R.lt t i).reg).mode = 0)
    (hhead1 : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head)
    (hna1 : ¬ TC.Acked R (t + 1) i)
    (hall : ∀ a, IsMember R t a →
      ((decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4) ∧
      (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = (decode (R.lt t i).reg).head ∧
      R.pos t a = R.pos t i ∧
      ((decode (R.lt t a).reg).stage = 4 → ¬ TC.Acked R t a))
    (hdtgt_pers : (decode (R.lt t i).reg).stage = 4 →
      (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt)
    (j : Fin k) (hj : IsMember R t j) :
    IsMember R (t + 1) j ∧
    (decode (R.lt (t + 1) j).reg).mode = 0 ∧
    (decode (R.lt (t + 1) j).reg).head = (decode (R.lt (t + 1) i).reg).head := by
  have hj_all := hall j hj
  by_cases haj : j ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t j haj
    refine ⟨by unfold IsMember; rw [hl]; exact hj, by rw [hl]; exact hj_all.2.1,
      by rw [hl, hhead1]; exact hj_all.2.2.1⟩
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t j haj (h.basic.1 j) (h.basic.2.1 j)
  obtain ⟨ftick, -, -, fhead, fmode, -, -⟩ := grp_fin_fields hdec
  have hself_j := grp_selfOk_fields R t j (h.basic.1 j)
  have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
    rcases hj with h2 | h3
    · simpa [step, viewOf, h2] using hout
    · simpa [step, viewOf, h3] using hout
  rcases hj_all.1 with hj3 | hj4
  · have h3 := grp_stepMember_stage3_mode0 (R.G.degree (R.pos t j))
      (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
      (sh_osOf (coLights (R.pos t) (R.lt t) j)) hj3 hj_all.2.1
    rw [hstep] at h3
    simp only [viewOf] at h3
    refine ⟨by unfold IsMember; rw [hrol, h3.1]; exact hj,
      by rw [fmode, h3.2.2.1]; simp,
      by rw [fhead, h3.2.2.2.1, min_eq_left hself_j.2.2.2.1, hhead1, hj_all.2.2.1]⟩
  · have hnaj : ¬ TC.Acked R t j := hj_all.2.2.2.2 hj4
    have hown_ex : ∃ o, R.pos t o = R.pos t j ∧ R.lab o = (decode (R.lt t j).reg).head ∧
        ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) ∧
        (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt := by
      by_contra hnone; push Not at hnone
      exact hnaj (fun o hp hl hr => hnone o hp hl hr)
    obtain ⟨o0, ho0_pos, ho0_lab, ho0_role, ho0_tick⟩ := hown_ex
    have hj4v : (viewOf (R.lt t j)).r.stage = 4 := hj4
    have hmjv : (viewOf (R.lt t j)).r.mode = 0 := hj_all.2.1
    dsimp only [stepMember] at hstep
    simp only [hj4v, hmjv, show (4 == 2) = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] at hstep
    cases hown : List.find? (fun v => (v.lab == (viewOf (R.lt t j)).r.head) &&
        ((v.role == 1) || isMem v))
        (viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)) with
    | none =>
      exfalso
      have hmem_o0 : viewOf (R.lt t o0) ∈
          viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j) := by
        by_cases heq : o0 = j
        · subst heq; exact List.mem_cons_self
        · right
          have hco : R.lt t o0 ∈ coLights (R.pos t) (R.lt t) j :=
            Multiset.mem_map.2 ⟨o0, by simp [heq, ho0_pos], rfl⟩
          have hmap : viewOf (R.lt t o0) ∈ (coLights (R.pos t) (R.lt t) j).map viewOf :=
            Multiset.mem_map_of_mem viewOf hco
          rw [← TC.osOf_coe] at hmap; exact hmap
      have hpred := List.find?_eq_none.mp hown (viewOf (R.lt t o0)) hmem_o0
      have hlo0 : (viewOf (R.lt t o0)).lab = R.lab o0 := by simp [viewOf, ARun.label_eq R t o0]
      have hro0 : ((viewOf (R.lt t o0)).role == 1 || isMem (viewOf (R.lt t o0))) = true := by
        rcases ho0_role with h1 | hm
        · simp [viewOf, h1]
        · simp [(TC.isMem_viewOf (R.lt t o0)).2 hm]
      have hpred' : ((viewOf (R.lt t o0)).lab == (viewOf (R.lt t j)).r.head &&
          ((viewOf (R.lt t o0)).role == 1 || isMem (viewOf (R.lt t o0)))) = true := by
        have hhd0 : (viewOf (R.lt t j)).r.head = (decode (R.lt t j).reg).head := rfl
        rw [hlo0, ho0_lab, hhd0, hro0]; simp
      exact hpred hpred'
    | some ow =>
      simp only [hown] at hstep
      split_ifs at hstep with hselfack hexec
      · exfalso
        subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hselfack
        have hlabj : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
        have hlj : R.lab j = (decode (R.lt t i).reg).head := by
          have h1 : (viewOf (R.lt t j)).lab = (decode (R.lt t j).reg).head := hselfack.1.1.1
          rw [← hlabj, h1, hj_all.2.2.1]
        rcases hst_i with hst3 | hst4
        · have hcard_j : (Finset.univ.filter (fun x => IsMember R t x)).card =
              (decode (R.lt t j).reg).gsz := by
            have hkj := (h.deck j hj hj4).1 hj_all.2.1
            rcases grp_split_kind hkj with hk123 | hk6
            · exact (h.count j ⟨hj, hj4, hj_all.2.1, hk123⟩).2 hnaj
            · exact h.grp.2 j hj hj4 hj_all.2.1 hk6 hnaj
          have hlen4 := hselfack.1.2
          have hlen4' : ((TC.msAt R t j).filter (fun v => [4].contains v.r.stage)).length =
              (decode (R.lt t j).reg).gsz := hlen4
          rw [grp_filter_msAt_len R t j hj] at hlen4'
          have hsub : Finset.univ.filter (fun x => R.pos t x = R.pos t j ∧ IsMember R t x ∧
              ([4].contains (viewOf (R.lt t x)).r.stage) = true) ⊂
              Finset.univ.filter (fun x => IsMember R t x) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i, by simp [hi], ?_⟩; simp [viewOf, hst3]
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2.1
          have hlt := Finset.card_lt_card hsub
          rw [hlen4', hcard_j] at hlt; omega
        · have hagr := h.sync.1 j i hj hj4 hi hst4
          simp only [decRec, List.cons.injEq] at hagr
          have htick_ne : (decode (R.lt t j).reg).tick ≠ (decode (R.lt t i).reg).dtgt := by
            rw [← hagr.2.2.2.1]; exact hselfack.2
          have hrecd := h.recd.2 i j hi hst4 hm0 hj_all.2.2.2.1 hlj (Or.inr hj) htick_ne
          have horeg_i := grp_decideDfs_oreg_fields (R.G.degree (R.pos t i))
            (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t j)) (TC.msAt R t i)
            (decode (R.lt t i).reg).gsz
          have hdtgt_i : (decode (R.lt t i).reg).dtgt = 1 - (decode (R.lt t j).reg).tick := by
            have h1 := congrArg Reg.dtgt hrecd
            simp only [withDec] at h1
            rw [h1, horeg_i.1]; rfl
          have horeg_j := grp_decideDfs_oreg_fields (R.G.degree (R.pos t j))
            (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
            ((viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).filter isMem)
            (viewOf (R.lt t j)).r.gsz
          have htick1_j : (decode (R.lt (t + 1) j).reg).tick =
              1 - (decode (R.lt t j).reg).tick := by
            rw [ftick]; dsimp only; rw [horeg_j.1]; exact min_eq_left (by omega)
          apply hna1
          intro o _ hlo _
          have hoj : o = j := R.hlab (by rw [hlo, hhead1, ← hlj])
          subst hoj
          rw [htick1_j, hdtgt_pers hst4, hdtgt_i]
      · exfalso
        have how_mem := List.mem_of_find?_eq_some hown
        have how_pred := List.find?_some hown
        simp only [Bool.and_eq_true, beq_iff_eq] at how_pred
        have how_eq : ow = viewOf (R.lt t o0) := by
          rcases List.mem_cons.mp how_mem with rfl | htail
          · have hlj0 : R.lab j = R.lab o0 := by
              have hljv : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
              rw [← hljv, how_pred.1]; exact ho0_lab.symm
            rw [R.hlab hlj0]
          · obtain ⟨a, -, -, ha_eq⟩ := TC.tk_os_mem R t j ow htail
            have hla0 : R.lab a = R.lab o0 := by
              have hlav : (viewOf (R.lt t a)).lab = R.lab a := by
                simp [viewOf, ARun.label_eq R t a]
              rw [← hlav, ← ha_eq, how_pred.1]; exact ho0_lab.symm
            rw [ha_eq, R.hlab hla0]
        simp only [beq_iff_eq] at hexec
        rw [how_eq] at hexec
        exact ho0_tick hexec
      · subst hstep
        refine ⟨by unfold IsMember; rw [hrol]; exact hj,
          by rw [fmode]; dsimp only; rw [show (viewOf (R.lt t j)).r.mode = 0 from hj_all.2.1]; simp,
          by rw [fhead]; dsimp only; rw [show (viewOf (R.lt t j)).r.head = (decode (R.lt t j).reg).head from rfl, min_eq_left hself_j.2.2.2.1, hhead1, hj_all.2.2.1]⟩

open Classical in
/-- Unified step lemma for an unacked DFS-mode DEC member `i` at `t + 1`. -/
private theorem grp_open_step {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi1 : IsMember R (t + 1) i) (hst1 : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hm1 : (decode (R.lt (t + 1) i).reg).mode = 0)
    (hk1 : (decode (R.lt (t + 1) i).reg).dkind = 1 ∨ (decode (R.lt (t + 1) i).reg).dkind = 2 ∨
      (decode (R.lt (t + 1) i).reg).dkind = 3 ∨ (decode (R.lt (t + 1) i).reg).dkind = 6)
    (hna1 : ¬ TC.Acked R (t + 1) i) :
    (∀ j, IsMember R (t + 1) j ↔ IsMember R t j) ∧
    (∀ j, IsMember R (t + 1) j →
      (decode (R.lt (t + 1) j).reg).mode = 0 ∧
      (decode (R.lt (t + 1) j).reg).head = (decode (R.lt (t + 1) i).reg).head) ∧
    (Finset.univ.filter (fun j => IsMember R (t + 1) j)).card =
      (decode (R.lt (t + 1) i).reg).gsz := by
  obtain ⟨hi, hst_i, hm0, hhead1, hgsz1, hpos1, hall, hcard_t, hdtgt_pers⟩ :=
    grp_t_state_of_open R hroot h i hi1 hst1 hm1 hk1 hna1
  have hno_vac : ∀ j, (R.lt t j).mem.data.val = 1 → ¬ IsMember R (t + 1) j :=
    fun j hj1 hj1m => grp_no_vac R h i hi hst_i hm0 hhead1 hna1 hall hdtgt_pers j hj1 hj1m
  have hmem_keep : ∀ j, IsMember R t j →
      IsMember R (t + 1) j ∧
      (decode (R.lt (t + 1) j).reg).mode = 0 ∧
      (decode (R.lt (t + 1) j).reg).head = (decode (R.lt (t + 1) i).reg).head :=
    fun j hj => grp_mem_keep R h i hi hst_i hm0 hhead1 hna1 hall hdtgt_pers j hj
  have hiff : ∀ j, IsMember R (t + 1) j ↔ IsMember R t j := by
    intro j
    constructor
    · intro hj1m
      have hlt := (R.lt t j).mem.data.isLt
      have hne := h.basic.2.1 j
      have hne1 : (R.lt t j).mem.data.val ≠ 1 := fun h1 => hno_vac j h1 hj1m
      unfold IsMember; unfold rootedDs at hlt; omega
    · exact fun hj => (hmem_keep j hj).1
  refine ⟨hiff, fun j hj1m => (hmem_keep j ((hiff j).1 hj1m)).2, ?_⟩
  rw [hgsz1, ← hcard_t]
  apply congrArg Finset.card; ext j; simp [hiff]

/-- **The group at an open DFS-mode decision after one round** (clause 18, ruling 14 Dec 19:44):
`TC.GrpNode` holds at round `t + 1`. -/
theorem TC.grp_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.GrpNode R (t + 1) := by
  have _ := hinit; have _ := ht
  refine ⟨fun i j hi1 hst1 hm1 hk1 hna1 hj1 _ => ?_,
    fun i hi1 hst1 hm1 hk6 hna1 => ?_⟩
  · exact (grp_open_step R hroot h i hi1 hst1 hm1 hk1 hna1).2.1 j hj1
  · exact (grp_open_step R hroot h i hi1 hst1 hm1 (Or.inr (Or.inr (Or.inr hk6))) hna1).2.2

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
