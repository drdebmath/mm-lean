module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveRetLast
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveRetSib
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveRetPar
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveRetStop
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChildOrd
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceRemaining

@[expose] public section

/-!
# Rule out a stop and validate a freshly recorded Retrace move

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 4-6] (rule verification) | `macroMove_fresh_retrace` | PROVED (from #3685-#3687 `macroMove_ret_lastPort`, `macroMove_ret_sibPort`, `macroMove_ret_parPort`, and `RR.noStop` of Run/RetraceRemaining.lean in place of the #3688 stub `macroMove_ret_noStop`) |
| (helper) a fresh stage-`DEC` record with mode `≠ 0` of a member is its stage-`ARR` `decideRet` at a full group | `mr_member` | PROVED |
| (helper) a settled agent leaving role `1` records mode `0` | `mr_settled_mode` | PROVED |
| (helper) Alg. 6 `decideRet`: no stop and a port from the down/sibling/parent facts | `mr_ret` | PROVED |
| (helper) sibling chain from the child order (#3703): an owner with a smaller stamp is an earlier sibling | `mr_earlier` (now in Run/RetraceRemaining.lean) | PROVED |
| (helper) `RS.ChildChain` (Alg. 5 last/sib records) at a round from `TC.Cert` and `TC.ChildOrd` | `mr_childChain` | PROVED |
| (helper) `RS.ChildChain` on every round after the start phase (`TC.co_run`) | `mr_childChain_all` | PROVED |

The stop case (Lemma 8) is `RR.noStop` (Run/RetraceRemaining.lean): `RS.RetRem` on every round from
the first Retrace entry, from the DFS preorder (Run/DfsPreorder.lean), one root, the child order and
the Retrace position invariant; before the entry no Retrace-mode member reaches a full group.

Proof: an agent that is a member in stage `DEC` with mode `≠ 0` at `t + 1` but not a stage-`DEC`
member at `t` was activated at `t`. A settled agent leaves role `1` only by vacating on a DFS
decision, which records mode `0`. A member records such a decision only in stage `ARR` of a Retrace
step, when its `gsz` members are all in stage `ARR`/`DEC`: it records
`decideRet o ms mode carry gsz`, `o` the minimum-label settled agent at its node, and does not move;
`finish` keeps `dkind`, `dport` (cap `k + D + 8`). `decideRet` gives kind `4` through `want - 1`
(`want` = `o.last` in mode `1`, `carry` in mode `2`) or kind `5` through `o.pPort`, and stops only
if `want = 0` and `o.par = 0`. The global facts at round `t` (the last-child, sibling and parent
ports are valid and non-loop; Lemma 8: no non-empty group at an exhausted root) are the four
subtasks.

Model: fair SSYNC atomic LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem mr_walk_stage (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.stage = 3 ∨ (walk deg revN me os).reg.stage = me.r.stage := by
  have hs : ∀ (r : Reg) (i q : ℕ), (setS r i q).stage = r.stage := by
    intro r i q; unfold setS; split <;> rfl
  unfold walk
  dsimp only
  repeat' split
  all_goals simp [push, hs]

theorem mr_clamp (B : ℕ) (r : Reg) : (Reg.clamp B r).dkind = min r.dkind B ∧
    (Reg.clamp B r).dport = min r.dport B ∧ (Reg.clamp B r).mode = min r.mode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem mr_rule_move {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D)) :
    (rootedRule D deg rv own others).2 =
      toAct D (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).move := by
  unfold rootedRule; with_reducible rfl

/-- A settled agent leaving role `1` records mode `0` (it vacates on a DFS decision). -/
theorem mr_settled_mode (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role ≠ 1 → (stepSettled deg revN me os).reg.mode = 0 := by
  unfold stepSettled
  dsimp only
  repeat' split
  all_goals intro h
  all_goals simp_all [withDec]

/-- **A member's fresh Retrace decision**: an activation of a member not in stage `DEC` that ends
in stage `DEC` with mode `≠ 0` is the `decideRet` decision of stage `ARR` at a full group, without
moving. -/
theorem mr_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage ≠ 4) :
    (stepMember deg revN me os).reg.stage = 4 → (stepMember deg revN me os).reg.mode ≠ 0 →
    (stepMember deg revN me os).move = none ∧ me.r.stage = 0 ∧ me.r.mode ≠ 0 ∧
      ∃ o, ((me :: os).filter (fun v => v.role == 1)).find? (fun v => v.lab ==
          ((((me :: os).filter (fun v => v.role == 1)).map (·.lab)).foldl min
            ((((me :: os).filter (fun v => v.role == 1)).headD me).lab))) = some o ∧
        (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length =
          me.r.gsz ∧
        (stepMember deg revN me os).reg.dkind =
          (decideRet o ((me :: os).filter isMem) me.r.mode me.r.carry me.r.gsz).kind ∧
        (stepMember deg revN me os).reg.dport =
          (decideRet o ((me :: os).filter isMem) me.r.mode me.r.carry me.r.gsz).port := by
  unfold stepMember
  dsimp only
  by_cases h2 : me.r.stage = 2
  · rw [ite_eq_left (by simp [h2])]
    intro h
    rcases mr_walk_stage deg revN me os with h' | h' <;> omega
  rw [ite_eq_right (by simp [h2])]
  by_cases hm : me.r.mode = 0
  · rw [ite_eq_left (by simp [hm])]
    repeat' split
    all_goals intro h1 h2
    all_goals exfalso; simp_all [withDec]
  rw [ite_eq_right (by simp [hm])]
  repeat' split
  all_goals intro h1 h2
  all_goals try (exfalso; simp_all [withDec]; done)
  all_goals exact ⟨rfl, ‹_›, hm, _, ‹_›, beq_iff_eq.mp ‹_›, rfl, rfl⟩

/-- `decideRet` (Alg. 6) never stops and leaves through a port with property `P`, given the
down/sibling port, the parent port and a remaining move. -/
theorem mr_ret (o : View) (ms : List View) (mode carry G : ℕ) (P : ℕ → Prop)
    (hdown : 0 < (if mode == 1 then o.r.last else carry) →
      P ((if mode == 1 then o.r.last else carry) - 1))
    (hup : 0 < o.r.par → P o.r.pPort)
    (hrem : o.r.par ≠ 0 ∨ (if mode == 1 then o.r.last else carry) ≠ 0) :
    (decideRet o ms mode carry G).kind ≠ 6 ∧
      ((decideRet o ms mode carry G).kind = 4 ∨ (decideRet o ms mode carry G).kind = 5) ∧
      P (decideRet o ms mode carry G).port := by
  unfold decideRet
  dsimp only
  generalize (if mode == 1 then o.r.last else carry) = want at hdown hrem ⊢
  simp only [beq_iff_eq]
  split
  · rename_i hwant
    exact ⟨by change (4 : ℕ) ≠ 6; decide, Or.inl rfl, hdown hwant⟩
  · rename_i hwant
    split
    · rename_i hpar
      exact False.elim (hrem.elim (fun h => h hpar) (fun h => hwant (Nat.pos_of_ne_zero h)))
    · rename_i hpar
      exact ⟨by change (5 : ℕ) ≠ 6; decide, Or.inr rfl, hup (Nat.pos_of_ne_zero hpar)⟩

/-- **`RS.ChildChain` from the certificate and the child order** at one round: every tree child of
`a` is the child at the last-child port of `a` or an earlier sibling of it. -/
theorem mr_childChain {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) : RS.ChildChain R t := by
  intro c a hca
  unfold RS.ParOf at hca
  obtain ⟨hcown, hcpar⟩ := hca
  have ha : TC.Own R t a := TC.co_parOwn R h c a (TC.co_ownTree hcown) hcpar
  have hlast : 0 < (decode (R.lt t a).reg).last := by
    by_contra h0
    exact hco.2.1 a c ha (by omega) hcown hcpar
  obtain ⟨x, hx, hxpar, hxpat, hxmax⟩ := hco.2.2.1 a ha hlast
  refine ⟨x, hxpar, hxpat, ?_⟩
  exact mr_earlier R hco c hcown (disc x) x le_rfl hx (by omega) (by rw [hcpar, hxpar])
    (hxmax c hcown hcpar)

/-- **`RS.ChildChain` on every round** from the given end `t0` of the start phase (through
`TC.co_run`, the certificate and the child order along the run). -/
theorem mr_childChain_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → RS.ChildChain R t := by
  classical
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 :=
    ⟨t0, fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit1 : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have ht1 : Nat.find hex ≤ t0 := Nat.find_min' hex
    (fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega)
  generalize Nat.find hex = t1 at hpre hinit1 ht1
  intro t ht
  have hrun := TC.co_run R hroot hpre hinit1 (t - t1)
  rw [Nat.add_sub_cancel' (le_trans ht1 ht)] at hrun
  exact mr_childChain R hrun.1 hrun.2.1

open Classical in
theorem macroMove_fresh_retrace {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
    (hmode : (decode (R.lt (t + 1) i).reg).mode ≠ 0) :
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
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).role := by
    have hm : (R.lt (t + 1) i).mem = (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i))
        (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem :=
      (congrArg (fun m : AMem rootedDs D => m.mem) (R.hact t i hi).2).trans (sh_relabel_mem _ _)
    rw [hm]
    exact sh_rule_role _ _ _
  have hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D (step (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).move) := by
    rw [(R.hact t i hi).1, mr_rule_move]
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
  have hfin := mr_clamp (k + D + 8) { out.reg with kk := k }
  have hK : (decode (R.lt (t + 1) i).reg).dkind = min out.reg.dkind (k + D + 8) := by
    rw [hdec]; exact hfin.1
  have hP : (decode (R.lt (t + 1) i).reg).dport = min out.reg.dport (k + D + 8) := by
    rw [hdec]; exact hfin.2.1
  have hM : (decode (R.lt (t + 1) i).reg).mode = min out.reg.mode (k + D + 8) := by
    rw [hdec]; exact hfin.2.2
  have hS : (decode (R.lt (t + 1) i).reg).stage = min out.reg.stage (k + D + 8) := by
    rw [hdec]; exact sh_stage_clamp _ _
  have hst4 : out.reg.stage = 4 := by omega
  have hmn : out.reg.mode ≠ 0 := by omega
  have hro : out.role ≠ 1 := by
    have h := hnew
    unfold IsMember at h
    rw [hrole] at h
    unfold roleFin at h
    split_ifs at h with hlt
    · simp at h; omega
    · simp at h
  have hmem_role : (viewOf (R.lt t i)).role = (R.lt t i).mem.data.val := rfl
  rcases (show (R.lt t i).mem.data.val = 1 ∨
      ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) by omega) with hr | hr
  · -- a settled agent only leaves role `1` by vacating on a DFS decision: mode `0`
    have hs : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
        stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
      unfold step; rw [hmem_role, hr]; rfl
    rw [hs] at hout
    subst hout
    exact absurd (mr_settled_mode _ _ _ _ hro) hmn
  · -- a member deciding in stage ARR of a Retrace step
    have hs : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
        stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
      unfold step; rw [hmem_role]; rcases hr with hr | hr <;> rw [hr] <;> rfl
    rw [hs] at hout
    subst hout
    have hmem : IsMember R t i := hr
    have hst' : (viewOf (R.lt t i)).r.stage ≠ 4 := fun h => hfresh ⟨hmem, h⟩
    obtain ⟨hmv, hst0, hmd, o, ho, hcnt, hdk, hdp⟩ := mr_member _ _ _ _ hst' hst4 hmn
    have hret := mr_ret o ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
        isMem) (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz
        (fun p => ∃ hp : p < D, p < R.G.degree (R.pos t i) ∧
          R.G.nbr (R.pos t i) ⟨p, hp⟩ ≠ R.pos t i)
        (fun hw => by
          by_cases hm1 : (decode (R.lt t i).reg).mode = 1
          · simp only [hm1, beq_self_eq_true, ite_true] at hw ⊢
            exact macroMove_ret_lastPort R hroot hinit hbasic hgroup howner ht hprior i hmem hst0
              hmd o ho hcnt hm1 hw
          · have hb : ((decode (R.lt t i).reg).mode == 1) = false := by simpa using hm1
            simp only [hb] at hw ⊢
            exact macroMove_ret_sibPort R hroot hinit hbasic hgroup howner ht hprior i hmem hst0
              hmd o ho hcnt hm1 hw)
        (fun hp => macroMove_ret_parPort R hroot hinit hbasic hgroup howner ht hprior i hmem hst0
          hmd o ho hcnt hp)
        (by
          by_cases hw : (if (decode (R.lt t i).reg).mode == 1 then o.r.last
              else (decode (R.lt t i).reg).carry) = 0
          · have hoin := List.mem_of_find?_eq_some ho
            rw [List.mem_filter] at hoin
            exact Or.inl (RR.noStop R hroot hinit ht (mr_childChain_all R hroot hinit t ht) i hmem
              hst0 hmd o hoin.1 (by simpa using hoin.2) hcnt hw)
          · exact Or.inr hw)
    obtain ⟨hk6, hk45, hport⟩ := hret
    replace hdk : _ = (decideRet o ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
        isMem) (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz).kind := hdk
    replace hdp : _ = (decideRet o ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
        isMem) (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz).port := hdp
    have e1 : (decode (R.lt (t + 1) i).reg).dkind =
        (decideRet o ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
          isMem) (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
          (decode (R.lt t i).reg).gsz).kind := by
      rw [hK, hdk]; rcases hk45 with h | h <;> omega
    obtain ⟨hpD, hpd, hpn⟩ := hport
    have e2 : (decode (R.lt (t + 1) i).reg).dport =
        (decideRet o ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
          isMem) (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
          (decode (R.lt t i).reg).gsz).port := by
      rw [hP, hdp]; omega
    have e3 : R.pos (t + 1) i = R.pos t i := by rw [hpos, hmv]; rfl
    refine ⟨by rw [e1]; exact hk6, fun _ => ?_⟩
    rw [e2, e3]
    exact ⟨hpD, hpd, hpn⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
