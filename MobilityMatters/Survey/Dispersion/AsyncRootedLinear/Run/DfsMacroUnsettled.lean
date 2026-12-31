module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: DFS barriers, dfsBarrier_unsettled (hub task 3607 split)

At a *DFS barrier* (a barrier, `Run/Barrier.lean`, with a member in mode `0`; `DfsBarrier` of
`Run/DfsMacro.lean`, spelled out here so that this file does not import it) after the start
phase, an unsettled agent (role `2`) exists: the decision that settles the last unsettled agent sets `mode' := 1` (`decideDfs`), so every member of the next barrier is in Retrace mode.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2, 4, 5, Thm 2 p. 19, for `rootedRule` | `dfsBarrier_unsettled` | PROVED (via `TC.cert_init`/`TC.cert_succ` of `TraversalCertificate` and the round invariant `InvU`) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Certificate from any `InitState` -/

/-- Certificate from any `InitState`: the canonical proof, shared by `DSC.cert_of_init`. -/
theorem cert_of_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have hno0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hno0⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex hno0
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
  have hall : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit1⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit1 ht h⟩
  intro t ht
  exact hall t (le_trans hle ht)

/-! ## Small register & pure step helpers -/

private theorem roleFin_val {x : ℕ} (h : x < rootedDs) : (roleFin x).val = x := by
  simp [roleFin, h]

private theorem clamp_mode (B : ℕ) (r : Reg) : (Reg.clamp B r).mode = min r.mode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

private theorem clamp_dkind (B : ℕ) (r : Reg) : (Reg.clamp B r).dkind = min r.dkind B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

private theorem clamp_dmode (B : ℕ) (r : Reg) : (Reg.clamp B r).dmode = min r.dmode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

private theorem setS_mode (r : Reg) (i q : ℕ) : (setS r i q).mode = r.mode := by
  unfold setS; split <;> rfl

private theorem setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl

private theorem walk_mode (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.mode = me.r.mode := by
  unfold walk; dsimp only
  repeat' split
  all_goals simp [push, setS_mode]

private theorem walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk; dsimp only
  repeat' split
  all_goals rfl

private theorem walk_stage_ne_four (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage = 2) : (walk deg revN me os).reg.stage ≠ 4 := by
  unfold walk; dsimp only
  repeat' split
  all_goals simp [push, setS_stage, hs]

private theorem decideDfs_oreg_mode (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode := by
  unfold decideDfs; dsimp only
  split
  · split <;> rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

private theorem decideDfs_oreg_stage (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage := by
  unfold decideDfs; dsimp only
  split
  · split <;> rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

private theorem decideDfs_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  unfold decideDfs; dsimp only
  split
  · simp
  · split
    · split
      · split <;> simp
      · simp
    · simp

private theorem decideDfs_kind_two_mode (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 2 → (decideDfs deg revN o ms G).mode' = 0 →
    2 ≤ (ms.filter (fun m => m.role == 2)).length := by
  unfold decideDfs; dsimp only
  split
  · intro hk; simp at hk
  · split
    · split
      · split <;> (intro hk; simp at hk)
      · intro hk; simp at hk
    · intro _ hm
      dsimp only at hm
      split at hm
      · simp at hm
      · omega

private theorem decideRet_spec (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).kind = 6 ∨
      ((decideRet o ms mode carry G).mode' = 1 ∨ (decideRet o ms mode carry G).mode' = 2) := by
  unfold decideRet; dsimp only
  generalize (if (mode == 1) = true then o.r.last else carry) = want
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

private theorem stepSettled_vac (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role ≠ 1 →
    (stepSettled deg revN me os).reg.stage = 4 ∧
      (stepSettled deg revN me os).reg.mode = 0 ∧
      ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
        g0.r.stage = 4 ∧ me.r.tick ≠ g0.r.dtgt := by
  unfold stepSettled; dsimp only
  split
  · intro h; exact absurd rfl h
  · rename_i g0 hgrp
    split
    · rename_i hcond
      split
      · intro _
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        exact ⟨rfl, rfl, g0, hgrp, hcond.2, hcond.1.2⟩
      · intro h; exact absurd rfl h
    · intro h; exact absurd rfl h

private theorem stepMember_role_ne (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role ≠ me.role →
    me.r.stage = 4 ∧ stepMember deg revN me os = execute me ∧
      (me.r.mode = 0 →
        (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = none ∨
        ∃ o, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
          o.r.tick = me.r.dtgt) := by
  unfold stepMember; dsimp only
  split
  · intro h; rw [walk_role] at h; exact absurd rfl h
  · split
    · split
      · split
        · split <;> simp
        · simp
      · split
        · split <;> simp
        · simp
      · split
        · split <;> simp
        · simp
      · rename_i o hst hown
        split
        · simp
        · split
          · rename_i _ htick
            intro _; exact ⟨hst, rfl, fun _ => Or.inr ⟨o, hown, by simpa using htick⟩⟩
          · simp
      · rename_i hst hown
        intro _; exact ⟨hst, rfl, fun _ => Or.inl hown⟩
      · simp
    · rename_i hm0
      split
      · simp
      · split
        · split <;> simp
        · rename_i _ hst
          split
          · intro _; exact ⟨hst, rfl, fun hm => absurd (by simpa using hm) hm0⟩
          · simp
        · simp

private theorem stepMember_stage4_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage = 4) :
    stepMember deg revN me os = execute me ∨
      ((stepMember deg revN me os).reg.stage = 4 ∧ (stepMember deg revN me os).reg.mode = me.r.mode) := by
  unfold stepMember; dsimp only
  simp only [hs]
  split
  · simp at *
  · split
    · split
      · simp at *
      · simp at *
      · simp at *
      · split
        · right; exact ⟨(decideDfs_oreg_stage _ _ _ _ _).trans hs, decideDfs_oreg_mode _ _ _ _ _⟩
        · split
          · left; rfl
          · right; exact ⟨hs, rfl⟩
      · left; rfl
      · right; exact ⟨hs, rfl⟩
    · split
      · right; exact ⟨hs, rfl⟩
      · split
        · left; rfl
        · right; exact ⟨hs, rfl⟩

private theorem stepMember_non4_mode (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage ≠ 4) : (stepMember deg revN me os).reg.mode = me.r.mode := by
  unfold stepMember; dsimp only
  split
  · exact walk_mode _ _ _ _
  · split
    · split
      · split
        · split <;> rfl
        · rfl
      · split
        · split <;> simp [push, setS_mode]
        · rfl
      · split
        · split <;> simp [withDec]
        · rfl
      · rename_i o h _; exact absurd h hs
      · rename_i h _; exact absurd h hs
      · rfl
    · split
      · rfl
      · split
        · split <;> simp [withDec]
        · rename_i h; exact absurd h hs
        · rfl

private theorem stepMember_enter4_mode0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage ≠ 4) :
    (stepMember deg revN me os).reg.stage = 4 → (stepMember deg revN me os).reg.mode = 0 →
    me.r.stage = 3 ∧ me.r.mode = 0 ∧
      ∃ o, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
        (stepMember deg revN me os).reg.dkind =
          (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind ∧
        (stepMember deg revN me os).reg.dmode =
          (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).mode' := by
  intro hs' hm'
  have hm0 : me.r.mode = 0 := (stepMember_non4_mode deg revN me os hs).symm.trans hm'
  revert hs'
  unfold stepMember; dsimp only
  split
  · rename_i hs2
    intro hs'; exact absurd hs' (walk_stage_ne_four deg revN me os (by simpa using hs2))
  · simp only [hm0, beq_self_eq_true, ite_true]
    split
    · split
      · split <;> simp
      · intro hs'; exact absurd hs' hs
    · split
      · split <;> simp [push, setS_stage]
      · intro hs'; exact absurd hs' hs
    · rename_i o hst hown
      split
      · split
        · intro _; exact ⟨hst, trivial, o, hown, rfl, rfl⟩
        · intro _; exact ⟨hst, trivial, o, hown, rfl, rfl⟩
      · intro hs'; exact absurd hs' hs
    · rename_i o h _; exact absurd h hs
    · rename_i h _; exact absurd h hs
    · intro hs'; exact absurd hs' hs

private theorem stepMember_enter4_mode_ne0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage ≠ 4) :
    (stepMember deg revN me os).reg.stage = 4 → (stepMember deg revN me os).reg.mode ≠ 0 →
    (stepMember deg revN me os).reg.dkind = 6 ∨
      (stepMember deg revN me os).reg.dmode = 1 ∨ (stepMember deg revN me os).reg.dmode = 2 := by
  intro hs' hm'
  have hmne : me.r.mode ≠ 0 := by rw [← stepMember_non4_mode deg revN me os hs]; exact hm'
  have hmb : (me.r.mode == 0) = false := by simp [hmne]
  revert hs'
  unfold stepMember; dsimp only
  split
  · rename_i hs2
    intro hs'; exact absurd hs' (walk_stage_ne_four deg revN me os (by simpa using hs2))
  · simp only [hmb, Bool.false_eq_true, ite_false]
    split
    · intro hs'; exact absurd hs' hs
    · rename_i o _
      split
      · split
        · intro _
          exact decideRet_spec o ((me :: os).filter isMem) me.r.mode me.r.carry me.r.gsz
        · intro hs'; exact absurd hs' hs
      · rename_i h; exact absurd h hs
      · intro hs'; exact absurd hs' hs

private theorem stepMember_stage4_wait (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (o : View) (hst : me.r.stage = 4) (hm0 : me.r.mode = 0)
    (hfind : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o)
    (hlab : me.lab ≠ me.r.head) (htick : o.r.tick ≠ me.r.dtgt) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  unfold stepMember; dsimp only
  have hne_lab : (me.lab == me.r.head) = false := by simp [hlab]
  have hne_tick : (o.r.tick == me.r.dtgt) = false := by simp [htick]
  simp only [hst, hm0, hfind, hne_lab, hne_tick, beq_self_eq_true, ite_true,
    Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

private theorem decRec_get_dkind {r1 r2 : Reg} (h : decRec r1 = decRec r2) : r1.dkind = r2.dkind := by
  have := congrArg (fun l => l.getD 0 0) h; simpa [decRec] using this

private theorem decRec_get_dnew {r1 r2 : Reg} (h : decRec r1 = decRec r2) : r1.dnew = r2.dnew := by
  have := congrArg (fun l => l.getD 2 0) h; simpa [decRec] using this

private theorem decRec_get_dmode {r1 r2 : Reg} (h : decRec r1 = decRec r2) : r1.dmode = r2.dmode := by
  have := congrArg (fun l => l.getD 6 0) h; simpa [decRec] using this

private theorem act_reg {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : i ∈ R.act t) :
    decode (R.lt (t + 1) i).reg =
      finish D (teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)))
        (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg := by
  have h := congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2
  rw [h, sh_relabel_reg, sh_rule_reg, decode_encode]

private theorem act_role {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : i ∈ R.act t) :
    (R.lt (t + 1) i).mem.data =
      roleFin (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).role := by
  have h := congrArg (fun m : AMem rootedDs D => m.mem.data) (R.hact t i hi).2
  rw [h, sh_relabel_mem, sh_rule_role]

private theorem mem_os_exists {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) {v : View} (hv : v ∈ sh_osOf (coLights (R.pos t) (R.lt t) i)) :
    ∃ j : Fin k, j ≠ i ∧ R.pos t j = R.pos t i ∧ viewOf (R.lt t j) = v := by
  rw [mem_os] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  unfold coLights at hm
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hm
  have hj' := Finset.mem_filter.mp (Finset.mem_def.mpr hj)
  exact ⟨j, hj'.2.1, hj'.2.2, rfl⟩

private theorem viewOf_mem_os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {i j : Fin k} (hne : j ≠ i) (hpos : R.pos t j = R.pos t i) :
    viewOf (R.lt t j) ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) := by
  rw [mem_os]
  refine ⟨R.lt t j, ?_, rfl⟩
  unfold coLights
  exact Multiset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hpos⟩, rfl⟩

private theorem viewOf_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) : (viewOf (R.lt t i)).lab = R.lab i := by
  simp [viewOf, ARun.label_eq R t i]

/-! ## When an unsettled agent leaves role 2 -/

private theorem unsettled_leaves {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
    {u : Fin k} (hu : (R.lt t u).mem.data.val = 2)
    (hu' : (R.lt (t + 1) u).mem.data.val ≠ 2) :
    TC.DfsRec R t u ∧ (decode (R.lt t u).reg).dkind = 2 ∧
      R.lab u + 1 = (decode (R.lt t u).reg).dnew ∧ TC.Acked R t u := by
  have hact : u ∈ R.act t := by
    by_contra h
    exact hu' (by rw [(R.hidle t u h).2]; exact hu)
  have hrole' := congrArg Fin.val (act_role R hact)
  have hme_role : (viewOf (R.lt t u)).role = 2 := hu
  have hstep : step (R.G.degree (R.pos t u)) (sh_revOf (R.G.rev (R.pos t u))) (viewOf (R.lt t u))
      (sh_osOf (coLights (R.pos t) (R.lt t) u)) =
      stepMember (R.G.degree (R.pos t u)) (sh_revOf (R.G.rev (R.pos t u))) (viewOf (R.lt t u))
        (sh_osOf (coLights (R.pos t) (R.lt t) u)) := by
    simp [step, hme_role]
  rw [hstep] at hrole'
  have hsm_ne : (stepMember (R.G.degree (R.pos t u)) (sh_revOf (R.G.rev (R.pos t u)))
      (viewOf (R.lt t u)) (sh_osOf (coLights (R.pos t) (R.lt t) u))).role ≠ (viewOf (R.lt t u)).role := by
    intro h2
    rw [h2, hme_role, roleFin_val (by decide)] at hrole'
    exact hu' hrole'
  obtain ⟨hst, hexec_eq, hown_ack⟩ := stepMember_role_ne _ _ _ _ hsm_ne
  rw [hexec_eq] at hsm_ne
  have hdn : R.lab u + 1 = (decode (R.lt t u).reg).dnew := by
    unfold execute at hsm_ne; dsimp only at hsm_ne
    split_ifs at hsm_ne with h1 h6 hdn
    · exact absurd rfl hsm_ne
    · exact absurd rfl hsm_ne
    · simp only [beq_iff_eq, viewOf_lab] at hdn; exact hdn
    · exact absurd rfl hsm_ne
  have hmem_u : IsMember R t u := Or.inl hu
  have hk2 : (decode (R.lt t u).reg).dkind = 2 := by
    rcases hcert.basic.2.2.1 u hmem_u hst hdn.symm with h2 | h4 | h5
    · exact h2
    · have := hcert.basic.2.2.2 u hmem_u hst hdn.symm (Or.inl h4); omega
    · have := hcert.basic.2.2.2 u hmem_u hst hdn.symm (Or.inr h5); omega
  have hm0 : (decode (R.lt t u).reg).mode = 0 :=
    hcert.dsync.1 u hmem_u hst (Or.inr (Or.inl hk2))
  have hack : TC.Acked R t u := by
    intro a hap hal hor
    rcases hown_ack hm0 with hnone | ⟨o, hsome, htick⟩
    · have hmem_a : viewOf (R.lt t a) ∈ viewOf (R.lt t u) :: sh_osOf (coLights (R.pos t) (R.lt t) u) := by
        by_cases hau : a = u
        · subst hau; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (viewOf_mem_os R t hau hap)
      have hpred : ((viewOf (R.lt t a)).lab == (viewOf (R.lt t u)).r.head &&
          ((viewOf (R.lt t a)).role == 1 || isMem (viewOf (R.lt t a)))) = true := by
        rw [viewOf_lab, hal]
        rcases hor with h1a | h2a | h3a
        · simp [viewOf, h1a]
        · simp [isMem, viewOf, h2a]
        · simp [isMem, viewOf, h3a]
      exact absurd hpred (List.find?_eq_none.mp hnone _ hmem_a)
    · have ho_mem := List.mem_of_find?_eq_some hsome
      have ho_pred := List.find?_some hsome
      simp only [Bool.and_eq_true, beq_iff_eq] at ho_pred
      have hoa : o = viewOf (R.lt t a) := by
        rcases List.mem_cons.mp ho_mem with rfl | ho_os
        · have : u = a := R.hlab ((viewOf_lab R t u).symm.trans (ho_pred.1.trans hal.symm))
          subst this; rfl
        · obtain ⟨j, -, -, rfl⟩ := mem_os_exists R t u ho_os
          have : j = a := R.hlab ((viewOf_lab R t j).symm.trans (ho_pred.1.trans hal.symm))
          subst this; rfl
      have htick' : (viewOf (R.lt t a)).r.tick = (viewOf (R.lt t u)).r.dtgt := hoa ▸ htick
      exact htick'
  exact ⟨⟨hmem_u, hst, hm0, Or.inr (Or.inl hk2)⟩, hk2, hdn, hack⟩

private theorem unsettled_stays_of_ne_dnew {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
    {u j : Fin k} (hu : (R.lt t u).mem.data.val = 2)
    (hj : IsMember R t j) (hjs : (decode (R.lt t j).reg).stage = 4)
    (hne : R.lab u + 1 ≠ (decode (R.lt t j).reg).dnew) :
    (R.lt (t + 1) u).mem.data.val = 2 := by
  by_contra hu'
  obtain ⟨hrec, _, hdn, _⟩ := unsettled_leaves R hcert hu hu'
  have hagree := hcert.sync.1 u j hrec.1 hrec.2.1 hj hjs
  exact hne (hdn.trans (decRec_get_dnew hagree))

private theorem unsettled_stays_of_dkind_ne_two {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
    {u j : Fin k} (hu : (R.lt t u).mem.data.val = 2)
    (hj : IsMember R t j) (hjs : (decode (R.lt t j).reg).stage = 4)
    (hne : (decode (R.lt t j).reg).dkind ≠ 2) :
    (R.lt (t + 1) u).mem.data.val = 2 := by
  by_contra hu'
  obtain ⟨hrec, hk2, _, _⟩ := unsettled_leaves R hcert hu hu'
  have hagree := hcert.sync.1 u j hrec.1 hrec.2.1 hj hjs
  exact hne ((decRec_get_dkind hagree).symm.trans hk2)

private theorem unsettled_stays_of_stage_three {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
    {u i : Fin k} (hu : (R.lt t u).mem.data.val = 2)
    (hi : IsMember R t i) (his : (decode (R.lt t i).reg).stage = 3) :
    (R.lt (t + 1) u).mem.data.val = 2 := by
  by_contra hu'
  obtain ⟨hrec, _, _, hack⟩ := unsettled_leaves R hcert hu hu'
  have hs0 := (hcert.dsync.2 u hrec hack i hi (by omega)).1
  omega

/-! ## The round invariant -/

def InvU {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ((∃ i, IsMember R t i ∧ (decode (R.lt t i).reg).stage ≠ 4 ∧ (decode (R.lt t i).reg).mode = 0) →
    ∃ u, (R.lt t u).mem.data.val = 2) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6) ∧
    (((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 3) →
      ∃ u, (R.lt t u).mem.data.val = 2) ∧
    ((decode (R.lt t i).reg).dkind = 2 → (decode (R.lt t i).reg).dmode = 0 →
      ∃ u, (R.lt t u).mem.data.val = 2 ∧ R.lab u + 1 ≠ (decode (R.lt t i).reg).dnew)) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode ≠ 0 →
    (decode (R.lt t i).reg).dkind = 6 ∨ (decode (R.lt t i).reg).dmode ≠ 0)

private theorem invU_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0) : InvU R t0 := by
  have hst : ∀ i, (decode (R.lt t0 i).reg).stage = 0 := by
    intro i
    have h := congrArg (fun v : View => v.r.stage) (hinit.2 i)
    show (viewOf (R.lt t0 i)).r.stage = 0
    rw [h]; split_ifs <;> rfl
  refine ⟨?_, fun i _ hs => absurd (hst i) (by omega), fun i _ hs => absurd (hst i) (by omega)⟩
  rintro ⟨i, hi, -, -⟩
  refine ⟨i, ?_⟩
  have hr := congrArg View.role (hinit.2 i)
  have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
  rw [hv] at hr
  split_ifs at hr with h0
  · dsimp only at hr; rcases hi with h2 | h3 <;> omega
  · exact hr

/-! ## Step analysis helpers for `invU_succ` -/

private theorem mode_kept_of_stage_four_stay {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : IsMember R t i) (hs : (decode (R.lt t i).reg).stage = 4)
    (hi' : IsMember R (t + 1) i) (hs' : (decode (R.lt (t + 1) i).reg).stage = 4) :
    (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode := by
  by_cases hact : i ∈ R.act t
  · have hreg := act_reg R hact
    have hrole' := congrArg Fin.val (act_role R hact)
    have hts : teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
        (decode (R.lt t i).reg).kk := by
      have : (viewOf (R.lt t i)).role ≠ 0 := by
        show (R.lt t i).mem.data.val ≠ 0
        rcases hi with h | h <;> omega
      simp only [teamSize, beq_iff_eq, this, ite_false]; rfl
    rw [hts] at hreg
    have hm_le : (decode (R.lt t i).reg).mode ≤ (decode (R.lt t i).reg).kk + D + 8 :=
      sh_run_selfOk R t i _ (by simp [Reg.toList])
    have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
        stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
      rcases hi with h | h <;> simp [step, viewOf, h]
    rw [hstep] at hreg hrole'
    have hmode_eq : (stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg.mode =
        (decode (R.lt t i).reg).mode := by
      rcases stepMember_stage4_cases (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hs with hex | ⟨-, hm⟩
      · rw [hex] at hreg hrole' ⊢
        unfold execute at hreg hrole' ⊢
        dsimp only at hreg hrole' ⊢
        split_ifs at hreg hrole' ⊢
        · rw [hreg] at hs'; simp [finish, sh_stage_clamp] at hs'
        · rfl
        · dsimp only at hrole'; rw [roleFin_val (by decide)] at hrole'
          rcases hi' with h2 | h3 <;> omega
        · rw [hreg] at hs'; simp [finish, sh_stage_clamp, clearDec, clearScout] at hs'
      · exact hm
    rw [hreg]
    simp only [finish, clamp_mode]
    change min (stepMember _ _ _ _).reg.mode _ = _
    rw [hmode_eq]
    exact min_eq_left hm_le
  · rw [(R.hidle t i hact).2]

private theorem unsettled_stays_of_non_dec_mode0 {n D k : ℕ}
    (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
    (hinv : InvU R t) {i : Fin k}
    (hi : IsMember R t i) (hs : (decode (R.lt t i).reg).stage ≠ 4)
    (hm : (decode (R.lt t i).reg).mode = 0) :
    ∃ u, (R.lt (t + 1) u).mem.data.val = 2 := by
  obtain ⟨u, hu⟩ := hinv.1 ⟨i, hi, hs, hm⟩
  by_cases hu' : (R.lt (t + 1) u).mem.data.val = 2
  · exact ⟨u, hu'⟩
  · obtain ⟨hrec, hk2, -, hack⟩ := unsettled_leaves R hcert hu hu'
    have hdm : (decode (R.lt t u).reg).dmode = 0 := by
      have := (hcert.dsync.2 u hrec hack i hi hs).2.2.1
      omega
    obtain ⟨v, hv, hne⟩ := (hinv.2.1 u hrec.1 hrec.2.1 hrec.2.2.1).2.2 hk2 hdm
    exact ⟨v, unsettled_stays_of_ne_dnew R hcert hv hrec.1 hrec.2.1 hne⟩

private theorem two_unsettled_of_ms {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (i : Fin k)
    (h2 : 2 ≤ (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun m => m.role == 2)).length) :
    ∃ u₁ u₂ : Fin k, u₁ ≠ u₂ ∧ (R.lt t u₁).mem.data.val = 2 ∧ (R.lt t u₂).mem.data.val = 2 := by
  classical
  have hsub : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun m => m.role == 2)).length ≤
      (Finset.univ.filter (fun a : Fin k => (R.lt t a).mem.data.val = 2)).card := by
    have h1 : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
        (fun m => m.role == 2)) =
        ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
          (fun m => m.role == 2)) := by
      rw [List.filter_filter]
      congr 1; funext m
      by_cases hm : m.role = 2 <;> simp [isMem, hm]
    rw [h1, ← Multiset.coe_card, TC.coe_filter, ← Multiset.cons_coe, TC.osOf_coe]
    have hfilt : (viewOf (R.lt t i) ::ₘ (coLights (R.pos t) (R.lt t) i).map viewOf).filter
        (fun v : View => (v.role == 2) = true) =
        (Finset.univ.filter (fun a : Fin k => R.pos t a = R.pos t i ∧ (R.lt t a).mem.data.val = 2)).val.map
          (fun a => viewOf (R.lt t a)) := by
      have hnot : i ∉ Finset.univ.filter (fun a : Fin k => a ≠ i ∧ R.pos t a = R.pos t i ∧
          ((viewOf (R.lt t a)).role == 2) = true) := by simp
      by_cases hi2 : (R.lt t i).mem.data.val = 2
      · have hcond : ((viewOf (R.lt t i)).role == 2) = true := by simp [viewOf, hi2]
        rw [Multiset.filter_cons_of_pos (p := fun v : View => (v.role == 2) = true) _ hcond,
          TC.coLights_filter]
        have hS : Finset.univ.filter (fun a : Fin k => R.pos t a = R.pos t i ∧ (R.lt t a).mem.data.val = 2) =
            insert i (Finset.univ.filter (fun a : Fin k => a ≠ i ∧ R.pos t a = R.pos t i ∧
              ((viewOf (R.lt t a)).role == 2) = true)) := by
          ext a
          by_cases hai : a = i
          · subst hai; simp [hi2]
          · simp [hai, viewOf]
        rw [hS, Finset.insert_val_of_notMem hnot, Multiset.map_cons]
      · have hcond : ¬ ((viewOf (R.lt t i)).role == 2) = true := by simp [viewOf, hi2]
        rw [Multiset.filter_cons_of_neg (p := fun v : View => (v.role == 2) = true) _ hcond,
          TC.coLights_filter]
        have hS : Finset.univ.filter (fun a : Fin k => R.pos t a = R.pos t i ∧ (R.lt t a).mem.data.val = 2) =
            Finset.univ.filter (fun a : Fin k => a ≠ i ∧ R.pos t a = R.pos t i ∧
              ((viewOf (R.lt t a)).role == 2) = true) := by
          ext a
          by_cases hai : a = i
          · subst hai; simp [hi2]
          · simp [hai, viewOf]
        rw [hS]
    rw [hfilt, Multiset.card_map]
    exact Finset.card_le_card (Finset.subset_iff.mpr fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.2⟩)
  have hcard : 1 < (Finset.univ.filter (fun a : Fin k => (R.lt t a).mem.data.val = 2)).card := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨u₁, u₂, hne, (Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2⟩

/-! ## Inductive step of `InvU` -/

private theorem invU_succ_clause1 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
  {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
  (hinv : InvU R t) :
  (∃ i, IsMember R (t + 1) i ∧ (decode (R.lt (t + 1) i).reg).stage ≠ 4 ∧
    (decode (R.lt (t + 1) i).reg).mode = 0) →
  ∃ u, (R.lt (t + 1) u).mem.data.val = 2 := by
  rintro ⟨i, hi', hs', hm'⟩
  by_cases hact : i ∈ R.act t
  · have hrole0 : (R.lt t i).mem.data.val ≠ 0 := hcert.basic.2.1 i
    have hreg := act_reg R hact
    have hrole' := congrArg Fin.val (act_role R hact)
    by_cases h1 : (R.lt t i).mem.data.val = 1
    · have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by simp [step, viewOf, h1]
      rw [hstep] at hreg hrole'
      have hne1 : (stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role ≠ 1 := by
        intro h; rw [h, roleFin_val (by decide)] at hrole'; rcases hi' with h2 | h3 <;> omega
      obtain ⟨hst4, -, -⟩ := stepSettled_vac _ _ _ _ hne1
      rw [hreg] at hs'; simp only [finish, sh_stage_clamp, hst4] at hs'; omega
    · have hi : IsMember R t i := by
        have := (R.lt t i).mem.data.isLt
        unfold rootedDs at this
        unfold IsMember; omega
      have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
        rcases hi with h | h <;> simp [step, viewOf, h]
      rw [hstep] at hreg hrole'
      by_cases hs4 : (decode (R.lt t i).reg).stage = 4
      · rcases stepMember_stage4_cases (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
            (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hs4 with hex | ⟨hkeep, -⟩
        · rw [hex] at hreg hrole'
          unfold execute at hreg hrole'
          dsimp only at hreg hrole'
          split_ifs at hreg hrole' with hk1 hk6 hdn
          · simp only [beq_iff_eq] at hk1
            rw [hreg] at hm'
            simp only [finish, clamp_mode, clearScout] at hm'
            have hm0 : (decode (R.lt t i).reg).mode = 0 := by
              change min (decode (R.lt t i).reg).mode _ = 0 at hm'; omega
            have hk1' : (decode (R.lt t i).reg).dkind = 1 := hk1
            obtain ⟨u, hu⟩ := (hinv.2.1 i hi hs4 hm0).2.1 (Or.inl hk1')
            exact ⟨u, unsettled_stays_of_dkind_ne_two R hcert hu hi hs4 (by omega)⟩
          · rw [hreg] at hs'
            simp only [finish, sh_stage_clamp] at hs'
            change min (decode (R.lt t i).reg).stage _ ≠ 4 at hs'
            rw [hs4] at hs'; omega
          · dsimp only at hrole'; rw [roleFin_val (by decide)] at hrole'; rcases hi' with h2 | h3 <;> omega
          · simp only [beq_iff_eq] at hk1 hk6
            rw [hreg] at hm'
            simp only [finish, clamp_mode, clearDec, clearScout] at hm'
            have hdm0 : (decode (R.lt t i).reg).dmode = 0 := by
              change min (decode (R.lt t i).reg).dmode _ = 0 at hm'; omega
            have hm0 : (decode (R.lt t i).reg).mode = 0 := by
              by_contra hne
              rcases hinv.2.2 i hi hs4 hne with h | h
              · exact hk6 h
              · exact h hdm0
            obtain ⟨hdk, h13, h2d⟩ := hinv.2.1 i hi hs4 hm0
            rcases hdk with h | h | h | h
            · exact absurd h hk1
            · obtain ⟨u, hu, hne⟩ := h2d h hdm0
              exact ⟨u, unsettled_stays_of_ne_dnew R hcert hu hi hs4 hne⟩
            · obtain ⟨u, hu⟩ := h13 (Or.inr h)
              exact ⟨u, unsettled_stays_of_dkind_ne_two R hcert hu hi hs4 (by omega)⟩
            · exact absurd h hk6
        · rw [hreg] at hs'; simp only [finish, sh_stage_clamp] at hs'
          change min (stepMember _ _ _ _).reg.stage _ ≠ 4 at hs'
          rw [hkeep] at hs'; omega
      · have hmode_eq := stepMember_non4_mode (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
            (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hs4
        rw [hreg] at hm'
        simp only [finish, clamp_mode] at hm'
        change min (stepMember _ _ _ _).reg.mode _ = 0 at hm'
        rw [hmode_eq] at hm'
        have hm0 : (decode (R.lt t i).reg).mode = 0 := by
          change min (decode (R.lt t i).reg).mode _ = 0 at hm'; omega
        exact unsettled_stays_of_non_dec_mode0 R hcert hinv hi hs4 hm0
  · have hlt := (R.hidle t i hact).2
    unfold IsMember at hi'
    rw [hlt] at hi' hs' hm'
    exact unsettled_stays_of_non_dec_mode0 R hcert hinv hi' hs' hm'
private theorem invU_succ_clause2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
  (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
  {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
  {home' : Fin k → Fin n} {disc' : Fin k → ℕ} (hcert' : TC.Cert R (t + 1) home' disc')
  (hinv : InvU R t) :
  ∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 4 →
    (decode (R.lt (t + 1) i).reg).mode = 0 →
    ((decode (R.lt (t + 1) i).reg).dkind = 1 ∨ (decode (R.lt (t + 1) i).reg).dkind = 2 ∨
      (decode (R.lt (t + 1) i).reg).dkind = 3 ∨ (decode (R.lt (t + 1) i).reg).dkind = 6) ∧
    (((decode (R.lt (t + 1) i).reg).dkind = 1 ∨ (decode (R.lt (t + 1) i).reg).dkind = 3) →
      ∃ u, (R.lt (t + 1) u).mem.data.val = 2) ∧
    ((decode (R.lt (t + 1) i).reg).dkind = 2 → (decode (R.lt (t + 1) i).reg).dmode = 0 →
      ∃ u, (R.lt (t + 1) u).mem.data.val = 2 ∧ R.lab u + 1 ≠ (decode (R.lt (t + 1) i).reg).dnew) := by
  intro i hi' hs' hm'
  by_cases hstay : IsMember R t i ∧ (decode (R.lt t i).reg).stage = 4
  · have hrec := agree_persist R hroot t i hstay ⟨hi', hs'⟩
    have hmode := mode_kept_of_stage_four_stay R hstay.1 hstay.2 hi' hs'
    have hm0 : (decode (R.lt t i).reg).mode = 0 := hmode.symm.trans hm'
    have hdk := decRec_get_dkind hrec
    have hdn := decRec_get_dnew hrec
    have hdm := decRec_get_dmode hrec
    obtain ⟨h1, h2, h3⟩ := hinv.2.1 i hstay.1 hstay.2 hm0
    refine ⟨?_, ?_, ?_⟩
    · rw [hdk]; exact h1
    · intro h13
      rw [hdk] at h13
      obtain ⟨u, hu⟩ := h2 h13
      exact ⟨u, unsettled_stays_of_dkind_ne_two R hcert hu hstay.1 hstay.2 (by rcases h13 with h | h <;> omega)⟩
    · intro hk2 hdm0
      rw [hdk] at hk2; rw [hdm] at hdm0
      obtain ⟨u, hu, hne⟩ := h3 hk2 hdm0
      exact ⟨u, unsettled_stays_of_ne_dnew R hcert hu hstay.1 hstay.2 hne, by rw [hdn]; exact hne⟩
  · have hact : i ∈ R.act t := by
      by_contra h
      have hlt := (R.hidle t i h).2
      unfold IsMember at hi'
      rw [hlt] at hi' hs'
      exact hstay ⟨hi', hs'⟩
    have hrole0 : (R.lt t i).mem.data.val ≠ 0 := hcert.basic.2.1 i
    have hreg := act_reg R hact
    have hrole' := congrArg Fin.val (act_role R hact)
    by_cases h1 : (R.lt t i).mem.data.val = 1
    · -- Case 2c: settled owner vacating in stepSettled
      have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by simp [step, viewOf, h1]
      rw [hstep] at hrole'
      have hne1 : (stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role ≠ 1 := by
        intro h; rw [h, roleFin_val (by decide)] at hrole'; rcases hi' with h2 | h3 <;> omega
      obtain ⟨-, -, g0, hgrp, hg0_st4, hg0_tick⟩ := stepSettled_vac _ _ _ _ hne1
      have hg0_mem := List.mem_filter.mp (List.mem_of_mem_head? hgrp)
      obtain ⟨j, hji, hjpos, hjv⟩ := mem_os_exists R t i hg0_mem.1
      have hg0_p := hg0_mem.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hg0_p
      have hj_mem : IsMember R t j := (TC.isMem_viewOf _).mp (hjv.symm ▸ hg0_p.1.1)
      have hj_m0 : (decode (R.lt t j).reg).mode = 0 := by
        have := hg0_p.1.2; rw [← hjv] at this; exact this
      have hj_head : (decode (R.lt t j).reg).head = R.lab i := by
        have := hg0_p.2; rw [← hjv, viewOf_lab] at this; exact this
      have hj_st4 : (decode (R.lt t j).reg).stage = 4 := by
        rw [← hjv] at hg0_st4; exact hg0_st4
      have hj_tick : (decode (R.lt t i).reg).tick ≠ (decode (R.lt t j).reg).dtgt := by
        rw [← hjv] at hg0_tick; exact hg0_tick
      have hj_stay : IsMember R (t + 1) j ∧ (decode (R.lt (t + 1) j).reg).stage = 4 := by
        by_cases hjact : j ∈ R.act t
        · have hjreg := act_reg R hjact
          have hjrole' := congrArg Fin.val (act_role R hjact)
          have hjstep : step (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
              (sh_osOf (coLights (R.pos t) (R.lt t) j)) =
              stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
                (sh_osOf (coLights (R.pos t) (R.lt t) j)) := by
            rcases hj_mem with h | h <;> simp [step, viewOf, h]
          rw [hjstep] at hjreg hjrole'
          have hfind_j : ((viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).find?
              (fun v => v.lab == (viewOf (R.lt t j)).r.head && (v.role == 1 || isMem v))) =
              some (viewOf (R.lt t i)) := by
            have hmem_i : viewOf (R.lt t i) ∈ viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j) :=
              List.mem_cons_of_mem _ (viewOf_mem_os R t hji.symm hjpos.symm)
            have hpred_i : ((viewOf (R.lt t i)).lab == (viewOf (R.lt t j)).r.head &&
                ((viewOf (R.lt t i)).role == 1 || isMem (viewOf (R.lt t i)))) = true := by
              rw [viewOf_lab, ← hj_head]
              simp [viewOf, h1]
            cases hf : (viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).find?
                (fun v => v.lab == (viewOf (R.lt t j)).r.head && (v.role == 1 || isMem v)) with
            | none => exact absurd hpred_i (List.find?_eq_none.mp hf _ hmem_i)
            | some o =>
              have ho_m := List.mem_of_find?_eq_some hf
              have ho_p := List.find?_some hf
              simp only [Bool.and_eq_true, beq_iff_eq] at ho_p
              apply congrArg Option.some
              rcases List.mem_cons.mp ho_m with rfl | ho_os
              · have : j = i := R.hlab ((viewOf_lab R t j).symm.trans (ho_p.1.trans hj_head))
                exact absurd this hji
              · obtain ⟨a, -, -, rfl⟩ := mem_os_exists R t j ho_os
                have : a = i := R.hlab ((viewOf_lab R t a).symm.trans (ho_p.1.trans hj_head))
                subst this; rfl
          have hsm_wait : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
              (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) =
              ⟨(viewOf (R.lt t j)).role, (viewOf (R.lt t j)).r, none⟩ :=
            stepMember_stage4_wait _ _ _ _ _ hj_st4 hj_m0 hfind_j
              (by rw [viewOf_lab]; intro h; exact hji (R.hlab (h.trans hj_head))) hj_tick
          rw [hsm_wait] at hjreg hjrole'
          refine ⟨?_, ?_⟩
          · rcases hj_mem with h2 | h3
            · left; rw [hjrole']; show (roleFin (R.lt t j).mem.data.val).val = 2
              rw [h2, roleFin_val (by decide)]
            · right; rw [hjrole']; show (roleFin (R.lt t j).mem.data.val).val = 3
              rw [h3, roleFin_val (by decide)]
          · rw [hjreg]; simp only [finish, sh_stage_clamp]
            change min (decode (R.lt t j).reg).stage _ = 4
            rw [hj_st4]; omega
        · unfold IsMember; rw [(R.hidle t j hjact).2]; exact ⟨hj_mem, hj_st4⟩
      have hrec_ij : decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t j).reg) :=
        (hcert'.sync.1 i j hi' hs' hj_stay.1 hj_stay.2).trans
          (agree_persist R hroot t j ⟨hj_mem, hj_st4⟩ hj_stay)
      have hdk := decRec_get_dkind hrec_ij
      have hdn := decRec_get_dnew hrec_ij
      have hdm := decRec_get_dmode hrec_ij
      obtain ⟨h1j, h2j, h3j⟩ := hinv.2.1 j hj_mem hj_st4 hj_m0
      refine ⟨?_, ?_, ?_⟩
      · rw [hdk]; exact h1j
      · intro h13
        rw [hdk] at h13
        obtain ⟨u, hu⟩ := h2j h13
        exact ⟨u, unsettled_stays_of_dkind_ne_two R hcert hu hj_mem hj_st4 (by rcases h13 with h | h <;> omega)⟩
      · intro hk2 hdm0
        rw [hdk] at hk2; rw [hdm] at hdm0
        obtain ⟨u, hu, hne⟩ := h3j hk2 hdm0
        exact ⟨u, unsettled_stays_of_ne_dnew R hcert hu hj_mem hj_st4 hne, by rw [hdn]; exact hne⟩
    · -- Case 2b: member at t with stage != 4 entering stage 4 with mode 0
      have hi : IsMember R t i := by
        have := (R.lt t i).mem.data.isLt
        unfold rootedDs at this
        unfold IsMember; omega
      have hs4 : (decode (R.lt t i).reg).stage ≠ 4 := fun h => hstay ⟨hi, h⟩
      have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
        rcases hi with h | h <;> simp [step, viewOf, h]
      rw [hstep] at hreg
      set deg := R.G.degree (R.pos t i)
      set revN := sh_revOf (R.G.rev (R.pos t i))
      set me := viewOf (R.lt t i)
      set os := sh_osOf (coLights (R.pos t) (R.lt t) i)
      have hsm_st4 : (stepMember deg revN me os).reg.stage = 4 := by
        rw [hreg] at hs'; simp only [finish, sh_stage_clamp] at hs'
        change min (stepMember deg revN me os).reg.stage _ = 4 at hs'; omega
      have hsm_m0 : (stepMember deg revN me os).reg.mode = 0 := by
        rw [hreg] at hm'; simp only [finish, clamp_mode] at hm'
        change min (stepMember deg revN me os).reg.mode _ = 0 at hm'; omega
      obtain ⟨hst3', hm0', o, -, hdk_eq, hdm_eq⟩ :=
        stepMember_enter4_mode0 deg revN me os hs4 hsm_st4 hsm_m0
      set d := decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz
      have hdk_val : (decode (R.lt (t + 1) i).reg).dkind = d.kind := by
        rw [hreg]; simp only [finish, clamp_dkind]
        rw [hdk_eq]
        rcases decideDfs_kind deg revN o ((me :: os).filter isMem) me.r.gsz with h | h | h | h <;>
          (rw [h]; omega)
      have hdm_val : (decode (R.lt (t + 1) i).reg).dmode = 0 → d.mode' = 0 := by
        intro h
        rw [hreg] at h; simp only [finish, clamp_dmode] at h
        change min (stepMember deg revN me os).reg.dmode _ = 0 at h
        rw [hdm_eq] at h; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hdk_val]; exact decideDfs_kind _ _ _ _ _
      · intro _
        obtain ⟨u, hu⟩ := hinv.1 ⟨i, hi, hs4, hm0'⟩
        exact ⟨u, unsettled_stays_of_stage_three R hcert hu hi hst3'⟩
      · intro hk2 hdm0
        rw [hdk_val] at hk2
        have h2u := decideDfs_kind_two_mode deg revN o ((me :: os).filter isMem) me.r.gsz hk2 (hdm_val hdm0)
        obtain ⟨u₁, u₂, hne12, hu₁, hu₂⟩ := two_unsettled_of_ms R t i h2u
        have hlab_ne : R.lab u₁ ≠ R.lab u₂ := fun h => hne12 (R.hlab h)
        by_cases h1 : R.lab u₁ + 1 ≠ (decode (R.lt (t + 1) i).reg).dnew
        · exact ⟨u₁, unsettled_stays_of_stage_three R hcert hu₁ hi hst3', h1⟩
        · exact ⟨u₂, unsettled_stays_of_stage_three R hcert hu₂ hi hst3', by omega⟩
private theorem invU_succ_clause3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
  (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
  {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
  (hinv : InvU R t) :
  ∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 4 →
    (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
    (decode (R.lt (t + 1) i).reg).dkind = 6 ∨ (decode (R.lt (t + 1) i).reg).dmode ≠ 0 := by
  intro i hi' hs' hm'
  by_cases hstay : IsMember R t i ∧ (decode (R.lt t i).reg).stage = 4
  · have hrec := agree_persist R hroot t i hstay ⟨hi', hs'⟩
    have hmode := mode_kept_of_stage_four_stay R hstay.1 hstay.2 hi' hs'
    have hmne : (decode (R.lt t i).reg).mode ≠ 0 := by rw [← hmode]; exact hm'
    rw [decRec_get_dkind hrec, decRec_get_dmode hrec]
    exact hinv.2.2 i hstay.1 hstay.2 hmne
  · have hact : i ∈ R.act t := by
      by_contra h
      have hlt := (R.hidle t i h).2
      unfold IsMember at hi'
      rw [hlt] at hi' hs'
      exact hstay ⟨hi', hs'⟩
    have hrole0 : (R.lt t i).mem.data.val ≠ 0 := hcert.basic.2.1 i
    have hreg := act_reg R hact
    have hrole' := congrArg Fin.val (act_role R hact)
    by_cases h1 : (R.lt t i).mem.data.val = 1
    · have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by simp [step, viewOf, h1]
      rw [hstep] at hreg hrole'
      have hne1 : (stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role ≠ 1 := by
        intro h; rw [h, roleFin_val (by decide)] at hrole'; rcases hi' with h2 | h3 <;> omega
      obtain ⟨-, hm0, -⟩ := stepSettled_vac _ _ _ _ hne1
      rw [hreg] at hm'; simp only [finish, clamp_mode] at hm'
      change min (stepSettled _ _ _ _).reg.mode _ ≠ 0 at hm'
      rw [hm0] at hm'; omega
    · have hi : IsMember R t i := by
        have := (R.lt t i).mem.data.isLt
        unfold rootedDs at this
        unfold IsMember; omega
      have hs4 : (decode (R.lt t i).reg).stage ≠ 4 := fun h => hstay ⟨hi, h⟩
      have hstep : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i)) =
          stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i)) := by
        rcases hi with h | h <;> simp [step, viewOf, h]
      rw [hstep] at hreg
      set deg := R.G.degree (R.pos t i)
      set revN := sh_revOf (R.G.rev (R.pos t i))
      set me := viewOf (R.lt t i)
      set os := sh_osOf (coLights (R.pos t) (R.lt t) i)
      have hsm_st4 : (stepMember deg revN me os).reg.stage = 4 := by
        rw [hreg] at hs'; simp only [finish, sh_stage_clamp] at hs'
        change min (stepMember deg revN me os).reg.stage _ = 4 at hs'; omega
      have hsm_mne : (stepMember deg revN me os).reg.mode ≠ 0 := by
        intro h0; rw [hreg] at hm'; simp only [finish, clamp_mode] at hm'
        change min (stepMember deg revN me os).reg.mode _ ≠ 0 at hm'
        rw [h0] at hm'; omega
      have hspec := stepMember_enter4_mode_ne0 deg revN me os hs4 hsm_st4 hsm_mne
      rw [hreg]
      simp only [finish, clamp_dkind, clamp_dmode]
      change min (stepMember deg revN me os).reg.dkind _ = 6 ∨ min (stepMember deg revN me os).reg.dmode _ ≠ 0
      rcases hspec with h | h | h
      · left; rw [h]; omega
      · right; rw [h]; omega
      · right; rw [h]; omega

private theorem invU_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hcert : TC.Cert R t home disc)
    {home' : Fin k → Fin n} {disc' : Fin k → ℕ} (hcert' : TC.Cert R (t + 1) home' disc')
    (hinv : InvU R t) : InvU R (t + 1) :=
  ⟨invU_succ_clause1 R hcert hinv, invU_succ_clause2 R hroot hcert hcert' hinv,
    invU_succ_clause3 R hroot hcert hinv⟩

private theorem invU_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → InvU R t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact invU_init R hinit
  | succ s hs ih =>
    obtain ⟨home, disc, hcert⟩ := cert_of_init R hroot hinit s hs
    obtain ⟨home', disc', hcert'⟩ := cert_of_init R hroot hinit (s + 1) (Nat.le_succ_of_le hs)
    exact invU_succ R hroot hcert hcert' ih

/-- At a DFS barrier after the start phase: an unsettled agent (role `2`) exists: the decision that settles the last unsettled agent sets `mode' := 1` (`decideDfs`), so every member of the next barrier is in Retrace mode. -/
theorem dfsBarrier_unsettled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → Barrier R t → (∃ i, IsMember R t i ∧ (decode (R.lt t i).reg).mode = 0) →
      ∃ i, (R.lt t i).mem.data.val = 2 := by
  intro t ht hb ⟨i, hi, hm⟩
  have hs : (decode (R.lt t i).reg).stage = 0 := (hb.2 i i hi hi).2
  exact (invU_all R hroot hinit t ht).1 ⟨i, hi, by omega, hm⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
