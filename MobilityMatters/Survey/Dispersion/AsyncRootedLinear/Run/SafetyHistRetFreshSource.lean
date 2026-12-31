module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: where a fresh designated retrace member comes from (hub task 3551 split)

Piece of `ret_fresh` (hub task 3551, `Run/SafetyHistRetFresh.lean`): a fresh retrace decision targets
a node with no settled agent.  `ret_fresh` is assembled (compiled) from `RF.ret_fresh_source`,
`RF.parent_exact`, `RF.no_settle_home` and `FF.locFacts` (#3655): the target of `i` is its home `x`
(`FF.HomeAt`), and nobody is settled on `x` at round `t + 1`.  Model: fair SSYNC atomic LCM (finding A1).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 6 for `rootedRule`: a fresh designated retrace member decided `decideRet` at round `t` in stage `ARR` at a retrace barrier, did not move, and its port is `pAt` of its own record (kind `4`) or `pPort` of the settled owner (kind `5`) | `RF.ret_fresh_source` | PROVED (step analysis, as `FF.fwd_fresh_source` (#3659): start phase by `Inv`, then `TC.Cert` (#3722) for `kk = k`; idle agents and kept `DEC` records (`agree_persist`) contradict `hprev`; the active step by `RS.stepFresh`; the designee of `decideRet` is `i` itself by distinct labels (`RS.ret_new`); the clamp of `finish` keeps the port by `sh_run_selfOk`; `hgood`, `hagree` unused) |
| (helper) one step: a settled agent never writes a Retrace record; a member writes a Retrace record of kind `4`/`5` outside `DEC` only by the stage-`0` Retrace decision at a full count of stages `0`/`4`, without moving | `RS.settled`, `RS.member`, `RS.stepFresh` | PROVED |
| (helper) the designee of `decideRet` and its port (kind `4`: `par`/`pAt` of the helper; kind `5`: `par`/`pPort` of the settled agent); `decideDfs` kinds are `1, 2, 3, 6` | `RS.ret_new`, `RS.dfs_kind` | PROVED |
| (helper) the count of members in stages `0`/`4` at a node, from the views | `RS.member_count` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## One step of `rootedRule` that writes a fresh Retrace record -/

/-- The kind of a `decideDfs` record is always one of `1, 2, 3, 6`, whatever the degree, reverse-port map, own view, member views and count. Proved by unfolding `decideDfs` and splitting on every branch. -/
theorem RS.dfs_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

/-- A `decideDfs` record is never of kind `4` or `5` (the Retrace kinds); this follows from `RS.dfs_kind`. It rules out the DFS branches in `RS.member` and `RS.settled`. -/
theorem RS.dfs_not45 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).kind = 4 ∨ (decideDfs deg revN o ms G).kind = 5) : False := by
  rcases RS.dfs_kind deg revN o ms G with e | e | e | e <;> omega

/-- Designee of `decideRet`: if `decideRet o ms mode carry G` designates `x` (`new = x + 1`), then the designee is a member view `v` with role `3` (a helper) among the views `ms`, with label `x`, and either `v.par = o.lab + 1` and `v.pAt` is the decided port, or `o.par = v.lab + 1` and the decided port is `o.pPort`. Here `o` is the deciding view; at its uses (`RS.stepFresh`, `RF.ret_fresh_source`) it is the settled agent (role `1`) at the node. In the module table these two disjuncts are the Retrace kinds `4` and `5`; the statement itself does not mention kinds. Used in `RF.ret_fresh_source` to identify the designee as the agent itself. -/
theorem RS.ret_new (o : View) (ms : List View) (mode carry G x : ℕ)
    (h : (decideRet o ms mode carry G).new = x + 1) :
    (∃ v ∈ ms, v.role = 3 ∧ v.lab = x ∧ v.r.par = o.lab + 1 ∧
        v.r.pAt = (decideRet o ms mode carry G).port) ∨
      (∃ v ∈ ms, v.role = 3 ∧ v.lab = x ∧ o.r.par = v.lab + 1 ∧
        (decideRet o ms mode carry G).port = o.r.pPort) := by
  unfold decideRet at h ⊢
  dsimp only at h ⊢
  generalize (if (mode == 1) = true then o.r.last else carry) = w at h ⊢
  by_cases hw0 : 0 < w
  · simp only [hw0, ↓reduceIte] at h ⊢
    left
    generalize hf : List.find? (fun h => h.r.par == o.lab + 1 && h.r.pAt == w - 1)
      (List.filter (fun h => h.role == 3) ms) = d at h ⊢
    cases d with
    | none => simp at h
    | some v =>
      simp only [Option.map_some, Option.getD_some] at h
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hvm, hvr⟩ := List.mem_filter.1 hm
      exact ⟨v, hvm, by simpa using hvr, by omega, hp.1, hp.2⟩
  · simp only [hw0, ↓reduceIte] at h ⊢
    by_cases hp0 : (o.r.par == 0) = true
    · simp only [hp0, ↓reduceIte] at h; simp at h
    · simp only [hp0, ↓reduceIte, Bool.false_eq_true] at h ⊢
      right
      generalize hf : List.find? (fun h => h.lab + 1 == o.r.par)
        (List.filter (fun h => h.role == 3) ms) = d at h ⊢
      cases d with
      | none => simp at h
      | some v =>
        simp only [Option.map_some, Option.getD_some] at h
        have hm := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [beq_iff_eq] at hp
        obtain ⟨hvm, hvr⟩ := List.mem_filter.1 hm
        exact ⟨v, hvm, by simpa using hvr, by omega, hp.symm, by first | rfl | trivial⟩

/-- One step of a member (`stepMember`) that moves to stage `4` (DEC) from a stage other than `4` and writes a Retrace record (kind `4` or `5`) is the stage-`0` Retrace decision. The member is in stage `0` with mode `≠ 0`, some agent `o` in `me :: os` has role `1` (`o` is the settled agent at the node), the members in stages `0`/`4` number exactly `gsz`, and the step output is `withDec me.r (decideRet o ...)` with no move. The case split discards the DFS branches with `RS.dfs_not45`. Used by `RS.stepFresh`. -/
theorem RS.member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hns : me.r.stage ≠ 4)
    (hst : (stepMember deg revN me os).reg.stage = 4)
    (hk : (stepMember deg revN me os).reg.dkind = 4 ∨ (stepMember deg revN me os).reg.dkind = 5) :
    me.r.stage = 0 ∧ me.r.mode ≠ 0 ∧ ∃ o, o ∈ me :: os ∧ o.role = 1 ∧
      (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length = me.r.gsz ∧
      stepMember deg revN me os = ⟨me.role, withDec me.r (decideRet o ((me :: os).filter isMem)
        me.r.mode me.r.carry me.r.gsz), none⟩ := by
  generalize hout : stepMember deg revN me os = out at *
  unfold stepMember at hout
  dsimp only at hout
  split at hout
  · exfalso
    rename_i h2
    have := (TC.ds_walk_ps deg revN me os (by simpa using h2)).2
    rw [hout] at this; exact this hst
  split at hout
  · split at hout
    all_goals (repeat' split at hout)
    all_goals subst hout
    all_goals (try (exfalso; simp_all; done))
    all_goals (exfalso; simp only [withDec] at hk; exact RS.dfs_not45 _ _ _ _ _ hk)
  · all_goals (repeat' split at hout)
    all_goals subst hout
    all_goals (try (exfalso; simp_all; done))
    rename_i hmode _ o hfind _ hs0 hcnt
    have hmo := List.mem_of_find?_eq_some hfind
    obtain ⟨hmo1, hmo2⟩ := List.mem_filter.1 hmo
    exact ⟨hs0, by simpa using hmode, o, hmo1, by simpa using hmo2, by simpa using hcnt, rfl⟩

/-- A settled agent never writes a Retrace record (kind `4`/`5`) as a member. -/
theorem RS.settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hro : (stepSettled deg revN me os).role = 2 ∨ (stepSettled deg revN me os).role = 3)
    (hk : (stepSettled deg revN me os).reg.dkind = 4 ∨ (stepSettled deg revN me os).reg.dkind = 5) :
    False := by
  generalize hout : stepSettled deg revN me os = out at *
  unfold stepSettled at hout
  dsimp only at hout
  repeat' split at hout
  all_goals subst hout
  all_goals (try (simp at hro; done))
  simp only [withDec] at hk
  exact RS.dfs_not45 _ _ _ _ _ hk

/-- **One step that writes a Retrace record** (kind `4`/`5`) into a member not in stage `DEC`: the
stage-`0` Retrace decision of a member in mode `≠ 0` at a full count, with a settled agent `o`. -/
theorem RS.stepFresh (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : me.role = 1 ∨ me.role = 2 ∨ me.role = 3)
    (hnp : (me.role = 2 ∨ me.role = 3) → me.r.stage ≠ 4)
    (hro : (step deg revN me os).role = 2 ∨ (step deg revN me os).role = 3)
    (hst : (step deg revN me os).reg.stage = 4)
    (hk : (step deg revN me os).reg.dkind = 4 ∨ (step deg revN me os).reg.dkind = 5) :
    (me.role = 2 ∨ me.role = 3) ∧ me.r.stage = 0 ∧ me.r.mode ≠ 0 ∧ ∃ o, o ∈ me :: os ∧ o.role = 1 ∧
      (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length = me.r.gsz ∧
      step deg revN me os = ⟨me.role, withDec me.r (decideRet o ((me :: os).filter isMem)
        me.r.mode me.r.carry me.r.gsz), none⟩ := by
  rcases h1 with h | h | h
  · have e : step deg revN me os = stepSettled deg revN me os := by simp [step, h]
    rw [e] at hro hk
    exact (RS.settled deg revN me os hro hk).elim
  · have e : step deg revN me os = stepMember deg revN me os := by simp [step, h]
    rw [e] at hst hk ⊢
    exact ⟨Or.inl h, RS.member deg revN me os (hnp (Or.inl h)) hst hk⟩
  · have e : step deg revN me os = stepMember deg revN me os := by simp [step, h]
    rw [e] at hst hk ⊢
    exact ⟨Or.inr h, RS.member deg revN me os (hnp (Or.inr h)) hst hk⟩

/-- Clamping a register to bound `B` gives `dport = min r.dport B`. Used in `RF.ret_fresh_source` to relate the stored port after `finish` to the port the step decided. -/
theorem RS.clamp_dport (B : ℕ) (r : Reg) : (Reg.clamp B r).dport = min r.dport B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- The members at `i`'s node in stages `0`/`4`, counted over the views `i` reads. -/
theorem RS.member_count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (hm : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3)
    (hs : (decode (R.lt t i).reg).stage = 0) :
    (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4))).card =
    (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [0, 4].contains v.r.stage)).length := by
  classical
  have hme : ([0, 4].contains (viewOf (R.lt t i)).r.stage && isMem (viewOf (R.lt t i))) = true := by
    have hs' : (viewOf (R.lt t i)).r.stage = 0 := hs
    rw [(TC.isMem_viewOf _).mpr hm, hs']; rfl
  rw [List.filter_filter]
  simp only [List.filter_cons, hme, ↓reduceIte, List.length_cons]
  rw [os_filter_length, TC.coLights_filter, Multiset.card_map, Finset.card_val]
  rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter _) (a := i) (by simp)]
  apply congrArg Finset.card
  ext a
  by_cases hai : a = i
  · subst hai
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, iff_true]
    exact ⟨hm, Or.inl hs⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hai, false_or,
      ne_eq, not_false_eq_true]
    simp [isMem, viewOf]
    exact fun _ => and_comm

/-- **The source of a fresh retrace designation**: `i` was a helper in stage `ARR` (`0`), mode `≠ 0`, at a
retrace barrier (the members at its node in stages `0`/`4` are `gsz` many), it did not move, and a settled
agent `o` at its node gave the port: kind `4`, `par i = lab o + 1` and `pAt i` is the port; kind `5`,
`par o = lab i + 1` and `pPort o` is the port. -/
theorem RF.ret_fresh_source {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hgood : ∀ s ≤ t, Good R s) (hagree : Agree R (t + 1))
    (hprev : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧
      ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt t i).reg).dnew))
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    ((R.lt t i).mem.data.val = 3 ∧ (decode (R.lt t i).reg).stage = 0 ∧
      (decode (R.lt t i).reg).mode ≠ 0 ∧
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
        ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
        ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4))).card =
        (decode (R.lt t i).reg).gsz) ∧ R.pos (t + 1) i = R.pos t i ∧
      ∃ o, R.pos t o = R.pos t i ∧ (R.lt t o).mem.data.val = 1 ∧
        (((decode (R.lt t i).reg).par = R.lab o + 1 ∧
            (decode (R.lt t i).reg).pAt = (decode (R.lt (t + 1) i).reg).dport) ∨
          ((decode (R.lt t o).reg).par = R.lab i + 1 ∧
            (decode (R.lt t o).reg).pPort = (decode (R.lt (t + 1) i).reg).dport)) := by
  classical
  -- the history premises are not needed: the step analysis uses the certificate (#3722)
  have _hga : (∀ s ≤ t, Good R s) ∧ Agree R (t + 1) := ⟨hgood, hagree⟩
  clear _hga hgood hagree
  -- the start phase: nobody is a member in stage `DEC`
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
  swap
  · exfalso
    rcases (hpre (t + 1) (by omega)).2 i with e | e
    · have hr : (viewOf (R.lt (t + 1) i)).role = 0 := by rw [e]
      have hr' : (R.lt (t + 1) i).mem.data.val = 0 := hr
      rcases hcur.1 with h | h <;> omega
    · have hs : (viewOf (R.lt (t + 1) i)).r.stage = 0 := by rw [e]; exact tgtView_stage k _
      have hs' : (decode (R.lt (t + 1) i).reg).stage = 0 := hs
      have := hcur.2.1
      omega
  -- the traversal certificate at round `t`
  have hall : ∀ s, Nat.find hex ≤ s → ∃ home disc, TC.Cert R s home disc := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit⟩
    | succ s hs ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit hs h⟩
  obtain ⟨home, disc, h⟩ := hall t htt
  have hkk := h.basic.1
  have hne := h.basic.2.1
  -- an idle agent keeps its light
  by_cases ha : i ∈ R.act t
  swap
  · exfalso
    rw [(R.hidle t i ha).2] at hcur
    exact hprev hcur
  -- a member in stage `DEC` keeps its record (`agree_persist`)
  by_cases hp : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4
  · exfalso
    have e := agree_persist R hroot t i hp ⟨hcur.1, hcur.2.1⟩
    simp only [decRec, List.cons.injEq] at e
    obtain ⟨hk, -, hn, -⟩ := e
    apply hprev
    rw [← hk, ← hn]
    exact ⟨hp.1, hp.2, hcur.2.2⟩
  -- the active step
  have e := R.hact t i ha
  have hrole : 1 ≤ (viewOf (R.lt t i)).role ∧ (viewOf (R.lt t i)).role ≤ 3 := by
    have := hne i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    exact ⟨by show 1 ≤ (R.lt t i).mem.data.val; omega,
      by show (R.lt t i).mem.data.val ≤ 3; omega⟩
  have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by
    simp [viewOf, ARun.label_eq R t i]
  have hreg := sh_rule_reg (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
    (coLights (R.pos t) (R.lt t) i)
  have hmem := sh_rule_role (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
    (coLights (R.pos t) (R.lt t) i)
  have hteam : teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = k := by
    have hn0 : ((viewOf (R.lt t i)).role == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [teamSize, hn0, Bool.false_eq_true, ↓reduceIte]
    exact hkk i
  rw [hteam] at hreg
  have hR := TC.bs_step_role (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2
  have hdec : decode (R.lt (t + 1) i).reg = finish D k (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg := by
    rw [e.2, sh_relabel_reg, hreg, decode_encode]
  have hrol : (R.lt (t + 1) i).mem.data.val = (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i))).role := by
    rw [e.2, sh_relabel_mem, hmem]
    exact TC.bs_roleFin (by show _ < 4; omega)
  have hmove : (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
      (coLights (R.pos t) (R.lt t) i)).2 = toAct D (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i))).move := rfl
  obtain ⟨hc1, hc2, hc3, hc7⟩ := hcur
  have hdp : (decode (R.lt (t + 1) i).reg).dport = min (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg.dport (k + D + 8) := by
    rw [hdec]; simp only [finish, RS.clamp_dport]
  rw [hdec] at hc2 hc3 hc7
  rw [hrol] at hc1
  simp only [finish, sh_stage_clamp, TC.bs_clamp_dkind, TC.bs_clamp_dnew] at hc2 hc3 hc7
  rw [hdp]
  have hlabk := R.hlabk i
  have hlab0 : ∀ v ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), v.lab ≠ (viewOf (R.lt t i)).lab :=
    TC.bs_os_lab R t i
  obtain ⟨hm, hs0, hmode, o, hoin, hor, hcnt, hS⟩ :=
    RS.stepFresh (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by omega)
      (fun hm hs => hp ⟨hm, hs⟩) hc1 (by omega) (by omega)
  rw [hS] at hc7 ⊢
  simp only [withDec] at hc7 ⊢
  have hnew : (decideRet o ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
      isMem) (viewOf (R.lt t i)).r.mode (viewOf (R.lt t i)).r.carry (viewOf (R.lt t i)).r.gsz).new =
      R.lab i + 1 := by omega
  -- the designee is `i` itself (labels are distinct)
  have hme : ∀ v ∈ (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem,
      v.lab = R.lab i → v = viewOf (R.lt t i) := by
    intro v hv hvl
    rcases List.mem_cons.1 (List.mem_of_mem_filter hv) with hv' | hv'
    · exact hv'
    · exact absurd (hvl.trans hlabi.symm) (hlab0 v hv')
  -- the settled agent `o` is another agent at the node
  have ho : o ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) := by
    rcases List.mem_cons.1 hoin with hv' | hv'
    · exfalso; rw [hv'] at hor; omega
    · exact hv'
  obtain ⟨m, hm', hvm⟩ := mem_os.1 ho
  unfold coLights at hm'
  obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.1 hm'
  have ha'' := (Finset.mem_filter.1 (Finset.mem_def.2 ha')).2
  subst hvm
  have hla : (viewOf (R.lt t a)).lab = R.lab a := by
    simp [viewOf, ARun.label_eq R t a]
  have hra : (R.lt t a).mem.data.val = 1 := hor
  have hBi : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8 := by
    intro x hx; have := sh_run_selfOk R t i x hx; rw [hkk i] at this; exact this
  have hBa : ∀ x ∈ (decode (R.lt t a).reg).toList, x ≤ k + D + 8 := by
    intro x hx; have := sh_run_selfOk R t a x hx; rw [hkk a] at this; exact this
  rcases RS.ret_new _ _ _ _ _ (R.lab i) hnew with ⟨v, hv, hv3, hvl, hpar, hpat⟩ |
      ⟨v, hv, hv3, hvl, hpar, hpp⟩
  · have hvi := hme v hv hvl
    subst hvi
    have hpb0 : (decode (R.lt t i).reg).pAt ≤ k + D + 8 := hBi _ (by simp [Reg.toList])
    have hpb : (viewOf (R.lt t i)).r.pAt ≤ k + D + 8 := hpb0
    refine ⟨⟨hv3, hs0, hmode, ?_⟩, ?_, a, ha''.2, hra, Or.inl ⟨?_, ?_⟩⟩
    · rw [RS.member_count R t i hm hs0]; exact hcnt
    · rw [e.1, hmove, hS]; rfl
    · have : (viewOf (R.lt t i)).r.par = (viewOf (R.lt t a)).lab + 1 := hpar
      rw [hla] at this; exact this
    · show (viewOf (R.lt t i)).r.pAt = _
      rw [← hpat]; omega
  · have hvi := hme v hv hvl
    subst hvi
    have hpb0 : (decode (R.lt t a).reg).pPort ≤ k + D + 8 := hBa _ (by simp [Reg.toList])
    have hpb : (viewOf (R.lt t a)).r.pPort ≤ k + D + 8 := hpb0
    refine ⟨⟨hv3, hs0, hmode, ?_⟩, ?_, a, ha''.2, hra, Or.inr ⟨?_, ?_⟩⟩
    · rw [RS.member_count R t i hm hs0]; exact hcnt
    · rw [e.1, hmove, hS]; rfl
    · have : (viewOf (R.lt t a)).r.par = (viewOf (R.lt t i)).lab + 1 := hpar
      rw [hlabi] at this; exact this
    · show (viewOf (R.lt t a)).r.pPort = _
      rw [hpp]; omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
