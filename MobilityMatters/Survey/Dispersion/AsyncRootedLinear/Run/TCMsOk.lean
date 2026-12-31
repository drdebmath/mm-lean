module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs

@[expose] public section

/-!
# Runs of `rootedRule`: the members are order-free when all scouts are back (hub task 3722 split)

Projection of the traversal certificate for #3696 (`returned_decide_roles`): when every member is in
stage `RET` (`3`), the members a member `w` reads satisfy `TC.MsOk` (distinct labels, unique helper
anchors, distinct jobs in range of the owner's probe order), so `TC.decideDfs_perm` / `TC.ack_agree`
apply.  Labels: `R.hlab`, `ARun.label_eq`; anchors: `AnchorsOk` + `HomesOk` (two helpers with one
record have one home: `rev_spec`), jobs: `JobsOk` with `home o = pos w` (`OwnMode` I6a, stage `3`)
and the common mode/head (`GroupOk`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5, for `rootedRule`: members order-free at a returned round | `TC.cert_msOk` | PROVED (under TC.Cert and the stated returned-round hypotheses) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Order-free members**: under the certificate, when every member is in stage `3`, the members
`w` reads satisfy `TC.MsOk` for the owner `o` of its head. -/
theorem TC.cert_msOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w o : Fin k)
    (hw : IsMember R t w) (hall : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 3)
    (hmode : (decode (R.lt t w).reg).mode = 0) (hlo : R.lab o = (decode (R.lt t w).reg).head) :
    TC.MsOk (R.G.degree (R.pos t w)) (sh_revOf (R.G.rev (R.pos t w))) (viewOf (R.lt t o))
      ((viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem) := by
  classical
  have member (v : View)
      (hv : v ∈ (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter isMem) :
      ∃ i, IsMember R t i ∧ v = viewOf (R.lt t i) := by
    obtain ⟨hv,hm⟩ := List.mem_filter.mp hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨w,hw,rfl⟩
    have hco : v ∈ (coLights (R.pos t) (R.lt t) w).map viewOf := by
      rw [← TC.osOf_coe]; exact hv
    obtain ⟨m,hmem,rfl⟩ := Multiset.mem_map.mp hco
    unfold coLights at hmem
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hmem
    exact ⟨i,(TC.isMem_viewOf _).mp hm,rfl⟩
  have back (v : Fin n) (q : ℕ) (hq : q < R.G.degree v) :
      TC.mvP R.G (TC.mvP R.G v q) (sh_revOf (R.G.rev v) q) = v := by
    have hd := lt_of_lt_of_le hq (R.G.degree_le v)
    let p : Fin D := ⟨q,hd⟩
    simp only [TC.mvP,toAct,sh_revOf,dite_eq_left hd,stepTo]
    rw [dite_eq_left (R.G.rev v p).isLt]
    exact R.G.rev_spec v p hq
  have anchor (i : Fin k) (hi : (R.lt t i).mem.data.val = 3)
      (hf : 2 ≤ (decode (R.lt t i).reg).fLab) :
      ∃ a, R.lab a + 2 = (decode (R.lt t i).reg).fLab ∧
        TC.mvP R.G (home a) (decode (R.lt t i).reg).aPort = home i := by
    obtain ⟨hq,hr,a,_,hl,ha⟩ := (h.anchors i (Or.inr hi)).1 hf
    exact ⟨a,hl,by rw [ha,hr]; exact back _ _ hq⟩
  obtain ⟨o',ho',_,hh⟩ := h.mode.1 w hw hmode
  have owner : o' = o := R.hlab (ho'.trans hlo.symm)
  rw [owner] at hh
  have homeEq : home o = R.pos t w := by simpa [TC.baseOf,hall w hw] using hh
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb hl
    obtain ⟨i,_,rfl⟩ := member a ha
    obtain ⟨j,_,rfl⟩ := member b hb
    simp only [viewOf,ARun.label_eq,Option.getD_some] at hl
    rw [R.hlab hl]
  · intro a ha b hb ra rb hf he hp
    obtain ⟨i,_,rfl⟩ := member a ha
    obtain ⟨j,_,rfl⟩ := member b hb
    obtain ⟨x,hx,hxi⟩ := anchor i ra hf
    obtain ⟨y,hy,hyj⟩ := anchor j rb (he ▸ hf)
    change (decode (R.lt t i).reg).fLab = (decode (R.lt t j).reg).fLab at he
    change (decode (R.lt t i).reg).aPort = (decode (R.lt t j).reg).aPort at hp
    obtain rfl : x = y := R.hlab (by omega)
    rw [hp] at hxi
    rw [h.homes.1 i j (Or.inr (Or.inl ra)) (Or.inr (Or.inl rb)) (hxi.symm.trans hyj)]
  · intro a ha b hb hj he
    obtain ⟨i,hi,rfl⟩ := member a ha
    obtain ⟨j,hj',rfl⟩ := member b hb
    rw [h.jobs.1 i j hi hj' hj he]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := member a ha
    by_cases hj : 0 < (decode (R.lt t i).reg).job
    · obtain ⟨_,hm,hh',_⟩ := h.group.1 w i hw hi (by rw [hall w hw]; decide) (by rw [hall i hi]; decide)
      have bound := h.jobs.2 i o hi (hm.symm.trans hmode) (Or.inr (Or.inr (hall i hi))) hj
        (hlo.trans (hh' hmode))
      rw [homeEq] at bound
      exact bound
    · exact le_trans (Nat.le_of_not_gt hj) (Nat.zero_le _)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
