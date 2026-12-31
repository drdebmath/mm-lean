module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh designated forward member decided in stage RET (hub task 3549 split)

Piece of `fwd_fresh` (hub task 3549, `Run/SafetyHistFwdFresh.lean`): a fresh forward decision targets an
unvisited node (P25 Lemma 8, probe soundness).  `fwd_fresh` is assembled (compiled) from
`FF.fwd_fresh_source`, `FF.dfs_fresh_target` and the four fact lemmas `FF.locFacts`, `FF.anchorFacts`,
`FF.groupFacts`, `FF.scoutFacts`; definitions in `Run/SafetyHistFwdFreshDefs.lean`.

| source | Lean name | status |
|---|---|---|
| (helper) `rootedRule` step analysis: a member designated forward at `t + 1` but not at `t` took a kind-`2` DFS decision at `t` in stage `3` at a full barrier, without moving | `FF.fwd_fresh_source` | PROVED (step analysis: start phase by `Inv`, then `TC.Cert` for `kk = k` and the root record `TC.ds_root`; idle agents and kept `DEC` records (`agree_persist`) contradict `hprev`; the active step by `FS.stepFresh`) |
| (helper) one step: a settled agent never writes a fresh designated record (a vacating owner is not its own designee; label `0` has no parent) | `FS.settled`, `FS.vac_not_desig` | PROVED |
| (helper) one step: a member writes a fresh designated record of kind `≠ 1, 4, 5, 6` only by the stage-`3` DFS decision at a full count, of kind `2`, without moving | `FS.member`, `FS.stepFresh` | PROVED |
| (helper) the count of members in stages `3`/`4` at a node, from the views | `FS.count` | PROVED |

Checked before the split by a scratch simulator of `rootedRule` (1590 runs, graphs up to 12 nodes
with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts;
`ownscratch/lane3/3549/SimG.lean`): the facts were never violated (201k full barriers, 465k scout
records, 44k depth-2 anchor chains).  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## One step of `rootedRule` that writes a fresh designated forward record -/

/-- A stage-`RET` decision (`decideRet`) always has kind `4`, `5` or `6`.  `FS.member` uses it to rule out the RET branches of `stepMember`, since the record it analyses has a kind other than `4, 5, 6`. -/
theorem FS.ret_kind (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).kind = 4 ∨ (decideRet o ms mode carry G).kind = 5 ∨
      (decideRet o ms mode carry G).kind = 6 := by
  unfold decideRet
  dsimp only
  split_ifs <;> simp

/-- Every entry of `probeOrder deg revN o`, read with default `0` (so also out of range), is at most `deg`: in range by `TC.sc_probeOrder_lt`, out of range the default `0` is used.  Helper of `FS.dfs_port`. -/
theorem FS.po_le (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) (i : ℕ) :
    (probeOrder deg revN o).getD i 0 ≤ deg := by
  by_cases hi : i < (probeOrder deg revN o).length
  · exact (TC.sc_probeOrder_lt hi).le
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-- The port chosen by a kind-`2` DFS decision (`decideDfs`) is at most the degree `deg` of the node.  `FF.fwd_fresh_source` uses it to show that clamping the recorded port to the degree leaves it unchanged. -/
theorem FS.dfs_port (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 2 → (decideDfs deg revN o ms G).port ≤ deg := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp
  all_goals exact FS.po_le _ _ _ _

/-- The member step that writes a fresh designated record of a kind other than `1, 4, 5, 6`. -/
theorem FS.member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hns : me.r.stage ≠ 4)
    (hst : (stepMember deg revN me os).reg.stage = 4)
    (hk1 : (stepMember deg revN me os).reg.dkind ≠ 1) (hk4 : (stepMember deg revN me os).reg.dkind ≠ 4)
    (hk5 : (stepMember deg revN me os).reg.dkind ≠ 5) (hk6 : (stepMember deg revN me os).reg.dkind ≠ 6)
    (hn : (stepMember deg revN me os).reg.dnew ≠ 0) :
    me.r.stage = 3 ∧ me.r.mode = 0 ∧ ∃ o,
      (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
      (stepMember deg revN me os).reg.dport =
        (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).port ∧
      (stepMember deg revN me os).move = none ∧
      (stepMember deg revN me os).role = me.role := by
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
    all_goals first
      | (simp only [withDec] at hn
         exact ⟨‹me.r.stage = 3›, by simpa using ‹(me.r.mode == 0) = true›, _,
           ‹List.find? _ (me :: os) = some _›,
           by simpa using ‹((List.filter (fun v => [3, 4].contains v.r.stage) (List.filter isMem (me :: os))).length == me.r.gsz) = true›,
           (TC.bs_decideDfs_new _ _ _ _ _).resolve_right hn, rfl, rfl, rfl⟩)
  · all_goals (repeat' split at hout)
    all_goals subst hout
    all_goals (try (exfalso; simp_all; done))
    all_goals (exfalso; simp only [withDec] at hk4 hk5 hk6
               exact (FS.ret_kind _ _ _ _ _).elim hk4 (fun h => h.elim hk5 hk6))

/-- A vacating owner is never the designee of its own forward decision. -/
theorem FS.vac_not_desig (deg : ℕ) (revN : ℕ → ℕ) (me : View) (ms : List View) (G : ℕ)
    (hlab : ∀ v ∈ ms, v.lab ≠ me.lab) (hroot : me.lab = 0 → me.r.par = 0)
    (hv : (decideDfs deg revN me ms G).vac = true)
    (hn : (decideDfs deg revN me ms G).new = me.lab + 1) : False := by
  have hk2 : (decideDfs deg revN me ms G).kind = 2 :=
    (TC.bs_decideDfs_new deg revN me ms G).resolve_right (by omega)
  obtain ⟨y, hy, hy'⟩ := TC.ds_decideDfs_new deg revN me ms G hk2
  have hyl : y = me.lab := by omega
  rcases hy' with h0 | ⟨v, hvm, -, hvl⟩
  · have hf := TC.ds_decideDfs_vac deg revN me ms G (hroot (hyl ▸ h0))
    rw [hf] at hv
    exact Bool.false_ne_true hv
  · exact hlab v hvm (hvl.trans hyl)

/-- A settled agent never writes a fresh designated member record. -/
theorem FS.settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hlab : ∀ v ∈ os, v.lab ≠ me.lab) (hroot : me.lab = 0 → me.r.par = 0)
    (hro : (stepSettled deg revN me os).role = 2 ∨ (stepSettled deg revN me os).role = 3)
    (hn : (stepSettled deg revN me os).reg.dnew = me.lab + 1) : False := by
  generalize hout : stepSettled deg revN me os = out at *
  unfold stepSettled at hout
  dsimp only at hout
  repeat' split at hout
  all_goals subst hout
  all_goals (try (simp at hro; done))
  simp only [withDec] at hn
  exact FS.vac_not_desig _ _ _ _ _ (fun v hv => hlab v (List.mem_of_mem_filter hv)) hroot
    ‹_› hn

/-- **One step that writes a fresh designated record** of a kind other than `1, 4, 5, 6` is the
stage-`3` DFS decision of a member at a full count, of kind `2`, without a move. -/
theorem FS.stepFresh (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : me.role = 1 ∨ me.role = 2 ∨ me.role = 3)
    (hlab : ∀ v ∈ os, v.lab ≠ me.lab) (hroot : me.role = 1 → me.lab = 0 → me.r.par = 0)
    (hnp : (me.role = 2 ∨ me.role = 3) → me.r.stage ≠ 4)
    (hro : (step deg revN me os).role = 2 ∨ (step deg revN me os).role = 3)
    (hst : (step deg revN me os).reg.stage = 4)
    (hk1 : (step deg revN me os).reg.dkind ≠ 1) (hk4 : (step deg revN me os).reg.dkind ≠ 4)
    (hk5 : (step deg revN me os).reg.dkind ≠ 5) (hk6 : (step deg revN me os).reg.dkind ≠ 6)
    (hn : (step deg revN me os).reg.dnew = me.lab + 1) :
    (me.role = 2 ∨ me.role = 3) ∧ me.r.stage = 3 ∧ me.r.mode = 0 ∧ ∃ o,
      (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
      (step deg revN me os).reg.dport =
        (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).port ∧
      (step deg revN me os).move = none := by
  rcases h1 with h | h | h
  · have e : step deg revN me os = stepSettled deg revN me os := by simp [step, h]
    rw [e] at hro hn
    exact (FS.settled deg revN me os hlab (hroot h) hro hn).elim
  · have e : step deg revN me os = stepMember deg revN me os := by simp [step, h]
    rw [e] at hst hk1 hk4 hk5 hk6 hn ⊢
    obtain ⟨a, b, o, c, d, f, g, i, -⟩ :=
      FS.member deg revN me os (hnp (Or.inl h)) hst hk1 hk4 hk5 hk6 (by omega)
    exact ⟨Or.inl h, a, b, o, c, d, f, g, i⟩
  · have e : step deg revN me os = stepMember deg revN me os := by simp [step, h]
    rw [e] at hst hk1 hk4 hk5 hk6 hn ⊢
    obtain ⟨a, b, o, c, d, f, g, i, -⟩ :=
      FS.member deg revN me os (hnp (Or.inr h)) hst hk1 hk4 hk5 hk6 (by omega)
    exact ⟨Or.inr h, a, b, o, c, d, f, g, i⟩

/-- Clamping a register to bound `B` (`Reg.clamp B`) replaces its recorded port `dport` by `min r.dport B`.  Used in `FF.fwd_fresh_source` to read the port of the next-round light. -/
theorem FS.clamp_dport (B : ℕ) (r : Reg) : (Reg.clamp B r).dport = min r.dport B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- The members at `i`'s node in stages `3`/`4`, counted over the views `i` reads. -/
theorem FS.count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (hm : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3)
    (hs : (decode (R.lt t i).reg).stage = 3) :
    (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))).card =
    (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length := by
  classical
  have hme : ([3, 4].contains (viewOf (R.lt t i)).r.stage && isMem (viewOf (R.lt t i))) = true := by
    have hs' : (viewOf (R.lt t i)).r.stage = 3 := hs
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

/-- **A fresh designated forward member decided at round `t` in stage `RET`** (reduction): it saw a
full barrier, did not move, and recorded the port of a kind-`2` decision of its owner view. -/
theorem FF.fwd_fresh_source {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hgood : ∀ s ≤ t, Good R s) (hagree : Agree R (t + 1))
    (hprev : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt t i).reg).dkind ≠ 4 ∧
      (decode (R.lt t i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew))
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧ (decode (R.lt (t + 1) i).reg).dkind ≠ 1 ∧
      (decode (R.lt (t + 1) i).reg).dkind ≠ 6 ∧ (decode (R.lt (t + 1) i).reg).dkind ≠ 4 ∧
      (decode (R.lt (t + 1) i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    FF.FullBarrier R t i ∧ R.pos (t + 1) i = R.pos t i ∧ ∃ o, FF.ownerOf R t i = some o ∧
      (FF.decOf R t i o).kind = 2 ∧
      (decode (R.lt (t + 1) i).reg).dport = (FF.decOf R t i o).port := by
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
  have hR := TC.bs_step_role (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2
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
  obtain ⟨hc1, hc2, hc3, hc6, hc4, hc5, hc7⟩ := hcur
  rw [hdec] at hc2 hc3 hc4 hc5 hc6 hc7
  rw [hrol] at hc1
  simp only [finish, sh_stage_clamp, TC.bs_clamp_dkind, TC.bs_clamp_dnew] at hc2 hc3 hc4 hc5 hc6 hc7
  have hlabk := R.hlabk i
  have hlab0 : ∀ v ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), v.lab ≠ (viewOf (R.lt t i)).lab :=
    TC.bs_os_lab R t i
  obtain ⟨hm, hs3, hm0, o, ho, hcnt, hk2, hport, hmv⟩ :=
    FS.stepFresh (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by omega) hlab0
      (fun _ hl => (TC.ds_root R hinit t htt i (hlabi ▸ hl)).2)
      (fun hm hs => hp ⟨hm, hs⟩) hc1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hlabi]; omega)
  have hdeg := R.G.degree_le (R.pos t i)
  have hpb := FS.dfs_port _ _ _ _ _ hk2
  refine ⟨⟨hm, hs3, hm0, ?_, ?_⟩, ?_, o, ho, hk2, ?_⟩
  · have hmo := List.mem_of_find?_eq_some ho
    have hpo := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, isMem] at hpo
    rcases List.mem_cons.1 hmo with rfl | hos
    · refine ⟨i, rfl, hlabi.symm.trans hpo.1, ?_⟩
      rcases hm with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · obtain ⟨m, hm', hvm⟩ := mem_os.1 hos
      unfold coLights at hm'
      obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.1 hm'
      have ha'' := (Finset.mem_filter.1 (Finset.mem_def.2 ha')).2
      subst hvm
      have hla : (viewOf (R.lt t a)).lab = R.lab a := by
        simp [viewOf, ARun.label_eq R t a]
      refine ⟨a, ha''.2, hla.symm.trans hpo.1, ?_⟩
      have hr2 := hpo.2
      try simp only [beq_iff_eq] at hr2
      have hv : (viewOf (R.lt t a)).role = (R.lt t a).mem.data.val := rfl
      rw [hv] at hr2
      omega
  · rw [FS.count R t i hm hs3]
    exact hcnt
  · rw [e.1, hmove, hmv]
    rfl
  · rw [hdec]
    simp only [finish, FS.clamp_dport]
    have hp2 : (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg.dport = (FF.decOf R t i o).port := hport
    rw [hp2]
    have : (FF.decOf R t i o).port ≤ R.G.degree (R.pos t i) := hpb
    omega


end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
