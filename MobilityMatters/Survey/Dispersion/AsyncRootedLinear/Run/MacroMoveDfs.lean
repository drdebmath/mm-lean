module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStop
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsBack
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsFwd
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsVac

@[expose] public section

/-!
# Rule out a stop and validate a freshly recorded DFS move

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 4-6] (rule verification) | `macroMove_fresh_dfs` | PROVED (from subtasks #3679 `macroMove_dfs_noStop`, #3680 `macroMove_dfs_backPort`, #3681 `macroMove_dfs_fwdPort`, #3682 `macroMove_dfs_vacPort`, all done; standard axioms only) |
| (helper) a fresh stage-`DEC` mode-`0` record of a member is its stage-`RET` DFS decision at a full group | `md_member` | PROVED |
| (helper) a settled agent leaving role `1` vacates on the group's DFS decision | `md_settled` | PROVED |
| (helper) DFS decision kinds `1`/`2`/`3`/`6`; vacating only on kinds `2`/`3` | `md_dfs_kind`, `md_dfs_vac` | PROVED |

Proof: an agent that is a member in stage `DEC` (mode `0`) at `t + 1` but not at `t` was activated
at `t`; one step of `rootedRule` produces such a record only (a) for a member in stage `RET`, mode
`0`, whose `gsz` members are all in stage `RET`/`DEC` and whose head owner is at its node: it records
`decideDfs` (kind `1`, `2`, `3` or `6`); or (b) for a settled owner that vacates (`d.vac`, kinds `2`/`3`).
Neither moves, and `finish` keeps `dkind`, `dport` (cap `k + D + 8`). The global facts about the
decision at round `t` (no stop at an exhausted root; valid non-loop ports of kinds `2`/`3`; the
vacating owner's port) are the four subtasks.

Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Recording a scout entry with `setS` never changes the register's stage; it only rewrites the scout slot `i` with value `q`. Used by `md_walk_stage`. -/
theorem md_setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl

/-- A scout's activation leaves it in stage `OUT` or moves it to stage `RET`. -/
theorem md_walk_stage (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.stage = 3 ∨ (walk deg revN me os).reg.stage = me.r.stage := by
  unfold walk
  dsimp only
  repeat' split
  all_goals simp [push, md_setS_stage]

/-- The DFS decision has kind `1`, `2`, `3` or `6`. -/
theorem md_dfs_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

/-- An owner vacates only on a forward or a backtrack decision. -/
theorem md_dfs_vac (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).vac = true) :
    (decideDfs deg revN o ms G).kind = 2 ∨ (decideDfs deg revN o ms G).kind = 3 := by
  revert h
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

/-- Clamping a register at bound `B` caps its decision kind `dkind`, decision port `dport` and `mode` at `B`, that is, each becomes the minimum of its old value and `B`. Used in `macroMove_fresh_dfs` with `B = k + D + 8` to relate the stored register to the rule output. -/
theorem md_clamp (B : ℕ) (r : Reg) : (Reg.clamp B r).dkind = min r.dkind B ∧
    (Reg.clamp B r).dport = min r.dport B ∧ (Reg.clamp B r).mode = min r.mode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- The movement component of `rootedRule` is the encoded movement of the abstract `step` on the corresponding view and other-views, so the rule moves exactly when `step` does. Used in `macroMove_fresh_dfs` to show that a fresh DFS decision does not change the node. -/
theorem md_rule_move {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D)) :
    (rootedRule D deg rv own others).2 =
      toAct D (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).move := by
  unfold rootedRule; with_reducible rfl

/-- **A member's fresh decision**: an activation of a member not in stage `DEC` that ends in stage
`DEC` with mode `0` is the DFS decision of stage `RET` at a full group, without moving. -/
theorem md_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage ≠ 4) :
    (stepMember deg revN me os).reg.stage = 4 → (stepMember deg revN me os).reg.mode = 0 →
    (stepMember deg revN me os).move = none ∧ me.r.stage = 3 ∧ me.r.mode = 0 ∧
      ∃ o, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
        (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
        (stepMember deg revN me os).reg.dkind =
          (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind ∧
        (stepMember deg revN me os).reg.dport =
          (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).port := by
  unfold stepMember
  dsimp only
  by_cases h2 : me.r.stage = 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [h2]))]
    intro h
    rcases md_walk_stage deg revN me os with h' | h' <;> omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h2]))]
  by_cases hm : me.r.mode = 0
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm]))]
    repeat' split
    all_goals intro h1 h2
    all_goals simp_all [withDec]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hm]))]
  repeat' split
  all_goals intro h1 h2
  all_goals try (exfalso; simp_all [withDec]; done)
  all_goals exact ⟨rfl, ‹_›, hm, _, ‹List.find? _ (me :: os) = some _›,
    beq_iff_eq.mp ‹(_ == me.r.gsz) = true›, rfl, rfl⟩

/-- **A vacating owner**: an activation of a settled agent that leaves it in another role is the
vacating acknowledgement of a DFS decision, without moving. -/
theorem md_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role ≠ 1 →
    (stepSettled deg revN me os).move = none ∧
      ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
        ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
          (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
        me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
        (decideDfs deg revN me (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab))
          g0.r.gsz).vac = true ∧
        (stepSettled deg revN me os).reg.dkind = (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).kind ∧
        (stepSettled deg revN me os).reg.dport = (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).port := by
  unfold stepSettled
  dsimp only
  repeat' split
  all_goals intro h
  all_goals try (exfalso; simp_all; done)
  all_goals
    obtain ⟨⟨h1, h2⟩, h3⟩ := Bool.and_eq_true_iff.mp ‹_ = true› |>.imp_left Bool.and_eq_true_iff.mp
    exact ⟨rfl, _, ‹_›, beq_iff_eq.mp h1, by simpa using h2, beq_iff_eq.mp h3, ‹_›, rfl, rfl⟩

open Classical in
/-- **Fresh DFS decision is valid**: in a run with the rooted-dispersion invariants (basic register facts, group agreement, owner presence, and validity of all earlier stage-`4` decisions up to round `t`), a robot `i` that is a member in stage `4` with mode `0` at `t + 1` but was not in stage `4` as a member at `t` carries a decision whose kind is not `6` (no stop) and, for kinds `2`-`5`, whose port is a valid non-loop port at its node. The proof splits on whether `i` was a settled owner vacating (`md_settled`) or a member deciding in stage `RET` (`md_member`), neither of which moves, and closes each case with the subtasks `macroMove_dfs_noStop`, `macroMove_dfs_fwdPort`, `macroMove_dfs_backPort` and `macroMove_dfs_vacPort`. -/
theorem macroMove_fresh_dfs {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
    (i : Fin k) (hfresh : ¬ (IsMember R t i ∧ (decode (R.lt t i).reg).stage = 4))
    (hnew : IsMember R (t + 1) i) (hnewStage : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hmode : (decode (R.lt (t + 1) i).reg).mode = 0) :
    (decode (R.lt (t + 1) i).reg).dkind ≠ 6 ∧
    ((decode (R.lt (t + 1) i).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
      ∃ hp : (decode (R.lt (t + 1) i).reg).dport < D,
        (decode (R.lt (t + 1) i).reg).dport < R.G.degree (R.pos (t + 1) i) ∧
          R.G.nbr (R.pos (t + 1) i) ⟨(decode (R.lt (t + 1) i).reg).dport, hp⟩ ≠ R.pos (t + 1) i) := by
  by_cases hi : i ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t i hi
    unfold IsMember at hnew
    rw [hl] at hnew hnewStage
    exact absurd ⟨hnew, hnewStage⟩ hfresh
  obtain ⟨hkk, h1r, h3r⟩ := hbasic t ht i
  have hreg : (R.lt (t + 1) i).reg = encode (finish D
      (teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)))
      (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg) :=
    ((congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2).trans
      (sh_relabel_reg _ _)).trans (sh_rule_reg _ _ _)
  have hrole : (R.lt (t + 1) i).mem.data = roleFin (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).role :=
    by
      have hm : (R.lt (t + 1) i).mem = (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i))
          (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem :=
        (congrArg (fun m : AMem rootedDs D => m.mem) (R.hact t i hi).2).trans (sh_relabel_mem _ _)
      rw [hm]
      exact sh_rule_role _ _ _
  have hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).move) := by
    rw [(R.hact t i hi).1, md_rule_move]
  have hts : teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = k := by
    have : (viewOf (R.lt t i)).role ≠ 0 := by show (R.lt t i).mem.data.val ≠ 0; omega
    simp only [teamSize, this, beq_iff_eq, ite_false]
    exact hkk
  rw [hts] at hreg
  have hdec : decode (R.lt (t + 1) i).reg = finish D k (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg := by
    rw [hreg, decode_encode]
  generalize hout : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out at hdec hrole hpos
  have hfin := md_clamp (k + D + 8) { out.reg with kk := k }
  have hK : (decode (R.lt (t + 1) i).reg).dkind = min out.reg.dkind (k + D + 8) := by
    rw [hdec]; exact hfin.1
  have hP : (decode (R.lt (t + 1) i).reg).dport = min out.reg.dport (k + D + 8) := by
    rw [hdec]; exact hfin.2.1
  have hM : (decode (R.lt (t + 1) i).reg).mode = min out.reg.mode (k + D + 8) := by
    rw [hdec]; exact hfin.2.2
  have hS : (decode (R.lt (t + 1) i).reg).stage = min out.reg.stage (k + D + 8) := by
    rw [hdec]; exact sh_stage_clamp _ _
  have hst4 : out.reg.stage = 4 := by omega
  have hm0 : out.reg.mode = 0 := by omega
  have hro : out.role ≠ 1 := by
    have h := hnew
    unfold IsMember at h
    rw [hrole] at h
    unfold roleFin at h
    split_ifs at h with hlt
    · simp at h; omega
    · simp at h
  have close : ∀ kd pd : ℕ, out.move = none → out.reg.dkind = kd → out.reg.dport = pd → kd ≤ 6 →
      kd ≠ 6 → (kd ∈ ({2, 3, 4, 5} : Finset ℕ) → ∃ hp : pd < D,
        pd < R.G.degree (R.pos t i) ∧ R.G.nbr (R.pos t i) ⟨pd, hp⟩ ≠ R.pos t i) →
      (decode (R.lt (t + 1) i).reg).dkind ≠ 6 ∧
      ((decode (R.lt (t + 1) i).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt (t + 1) i).reg).dport < D,
          (decode (R.lt (t + 1) i).reg).dport < R.G.degree (R.pos (t + 1) i) ∧
            R.G.nbr (R.pos (t + 1) i) ⟨(decode (R.lt (t + 1) i).reg).dport, hp⟩ ≠
              R.pos (t + 1) i) := by
    intro kd pd hmv hk hp hk6 hne hport
    have e1 : (decode (R.lt (t + 1) i).reg).dkind = kd := by rw [hK, hk]; omega
    refine ⟨by rw [e1]; exact hne, fun hin => ?_⟩
    rw [e1] at hin
    obtain ⟨hpD, h1, h2⟩ := hport hin
    have e2 : (decode (R.lt (t + 1) i).reg).dport = pd := by rw [hP, hp]; omega
    have e3 : R.pos (t + 1) i = R.pos t i := by rw [hpos, hmv]; rfl
    rw [e2, e3]
    exact ⟨hpD, h1, h2⟩
  have hmem_role : (viewOf (R.lt t i)).role = (R.lt t i).mem.data.val := rfl
  rcases (show (R.lt t i).mem.data.val = 1 ∨
      ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) by omega) with hr | hr
  · -- a settled owner vacating on the group's decision
    have hs : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
        stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
      unfold step; rw [hmem_role, hr]; rfl
    rw [hs] at hout
    subst hout
    obtain ⟨hmv, g0, hg0, hdecs, htick, hg0st, hvac, hdk, hdp⟩ := md_settled _ _ _ _ hro
    have hport := macroMove_dfs_vacPort R hroot hinit hbasic hgroup howner ht hprior i hr g0 hg0
      hdecs htick hg0st hvac
    rcases md_dfs_vac _ _ _ _ _ hvac with hk | hk
    · exact close _ _ hmv hdk hdp (by omega) (by omega) (fun _ => hport)
    · exact close _ _ hmv hdk hdp (by omega) (by omega) (fun _ => hport)
  · -- a member deciding in stage RET
    have hs : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
        stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
      unfold step; rw [hmem_role]; rcases hr with hr | hr <;> rw [hr] <;> rfl
    rw [hs] at hout
    subst hout
    have hmem : IsMember R t i := hr
    have hst' : (viewOf (R.lt t i)).r.stage ≠ 4 := fun h => hfresh ⟨hmem, h⟩
    obtain ⟨hmv, hst3, hm0', o, ho, hcnt, hdk, hdp⟩ := md_member _ _ _ _ hst' hst4 hm0
    have hstop := macroMove_dfs_noStop R hroot hinit hbasic hgroup howner ht hprior i hmem hst3
      hm0' o ho hcnt
    rcases md_dfs_kind (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)
      (viewOf (R.lt t i)).r.gsz with hk | hk | hk | hk
    · exact close _ _ hmv hdk hdp (by omega) (by omega) (fun hin => by rw [hk] at hin; simp at hin)
    · exact close _ _ hmv hdk hdp (by omega) (by omega) (fun _ =>
        macroMove_dfs_fwdPort R hroot hinit hbasic hgroup howner ht hprior i hmem hst3 hm0' o ho
          hcnt hk)
    · exact close _ _ hmv hdk hdp (by omega) (by omega) (fun _ =>
        macroMove_dfs_backPort R hroot hinit hbasic hgroup howner ht hprior i hmem hst3 hm0' o ho
          hcnt hk)
    · exact absurd hk hstop

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
