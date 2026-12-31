module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRecM2
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, `OwnMode` I10 after one round (hub task 3844 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: targets of recorded DFS moves (kinds 2/3) at round `t + 1`.  Piece of `TC.mode_rec_succ`
(`Run/TCModeRec.lean`), from the 28-field certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnMode` I10 hold at round `t + 1` | `TC.mode_rec_i10` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| (helpers) kinds `2`/`3` of `decideDfs` (`TC.i10_k2`, `TC.i10_k3`, `TC.i10_newOwner`), steps (`TC.i10_s4`, `TC.i10_set`, `TC.i10_s3`), the decision agreement of two members (`TC.I10G`, `TC.i10_msOk`, `TC.i10_agree`), the three cases (`TC.i10_keep`, `TC.i10_fresh`, `TC.i10_vac`) | `TC.i10_*` | PROVED |

Proof.  A member `i` holding a DFS-mode record of kind `2`/`3` at `t + 1` either (K) kept its
record (idle, a kept light, the self-acknowledgement of a helper owner; `agree_persist`), or (F)
decided it in this round from stage `3` (`TC.rm_cls3`), or (V) is a settled owner that vacates
(`stepSettled`).  (K): I10 at `t` gives `a`; a tree agent `a` keeps its next home
(`TC.tree_keep`); an unsettled stage-`3` designee `a` that acts decides the same record, since the
owner has not acknowledged (`DecSyncOk` S4), so the record of `i` is the owner's `decideDfs` on the
members at the node (`RecOk` M2) and every member reads the same members (`TC.i10_agree`:
`TC.decideDfs_perm` with `TC.MsOk`); so it stays in stage `3` or becomes a designated forward
member with the same port.  (F): kind `3` targets the parent's home through `pPort` (`OwnTree` I3);
kind `2` names the minimum label of the unsettled members at the node, which exist (`UnsOk` U1; all
members are at the node, `TC.rm_g1P23`, `TC.rm_allDec`/`TC.rm_pos_home`), so the designee is `i`,
or a stage-`4` member already designated by the same record (`RecOk` M2, `DecCountOk`/`GrpNode`
for the group size), or a stage-`3` member as in (K).  (V): the vacating owner's record is its
group's record (`TC.ack_agree`, as in `TC.ta_ackS`), every member is at the node in `DEC`, and I10
at `t` of a group member applies.

Imports: `TraversalCertificateDefs`, `TCTreeStep`, `TCRecM2`, `TCTreeAck` (lemma files of the
certificate, no row proof file).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Kinds `2` and `3` of a DFS decision -/

/-- A kind-`3` decision leaves through the owner's parent port towards its parent. -/
theorem TC.i10_k3 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 3) :
    0 < o.r.par ∧ (decideDfs deg revN o ms G).port = o.r.pPort ∧
      (decideDfs deg revN o ms G).head' = o.r.par - 1 := by
  revert hk
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    first | (intro hk; dsimp only at hk; omega) | (intro _; exact ⟨of_decide_eq_true ‹_›, rfl, rfl⟩)

/-- A kind-`2` decision designates the minimum unsettled label as the new head. -/
theorem TC.i10_k2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) :
    (decideDfs deg revN o ms G).new = (decideDfs deg revN o ms G).head' + 1 ∧
    (decideDfs deg revN o ms G).head' =
      ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab := by
  revert hk
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    first | (intro hk; dsimp only at hk; omega) | (intro _; exact ⟨rfl, rfl⟩)

/-- With an unsettled member, the minimum unsettled label is the label of one. -/
theorem TC.i10_newOwner (ms : List View) (hu : ∃ u ∈ ms, u.role = 2) :
    ∃ v ∈ ms, v.role = 2 ∧ v.lab =
      ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab := by
  obtain ⟨u, hu, hu2⟩ := hu
  have hL : u ∈ ms.filter (fun m : View => m.role == 2) :=
    List.mem_filter.mpr ⟨hu, by simp [hu2]⟩
  rcases TC.foldl_min_mem ((ms.filter (fun m : View => m.role == 2)).map (·.lab))
      ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab with he | he
  · rw [he]
    cases hc : ms.filter (fun m : View => m.role == 2) with
    | nil => rw [hc] at hL; simp at hL
    | cons x xs =>
      have hx : x ∈ ms.filter (fun m : View => m.role == 2) := by rw [hc]; simp
      rw [List.mem_filter] at hx
      exact ⟨x, hx.1, by simpa using hx.2, rfl⟩
  · obtain ⟨v, hv, hvl⟩ := List.mem_map.mp he
    rw [List.mem_filter] at hv
    exact ⟨v, hv.1, by simpa using hv.2, hvl⟩

/-! ## Steps -/

theorem TC.i10_exec (me : View) (h4 : (execute me).reg.stage = 4) (h1 : (execute me).role ≠ 1) :
    (execute me).move = none := by
  revert h4 h1
  unfold execute
  dsimp only
  split_ifs <;> simp [clearScout, clearDec]

/-- A member in stage `DEC` in DFS mode that stays a member in stage `DEC` does not move. -/
theorem TC.i10_s4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h4 : me.r.stage = 4)
    (hm : me.r.mode = 0) (h4' : (stepMember deg revN me os).reg.stage = 4)
    (h1 : (stepMember deg revN me os).role ≠ 1) : (stepMember deg revN me os).move = none := by
  revert h4' h1
  simp only [stepMember, h4, hm, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]
  split
  all_goals (try split_ifs)
  all_goals first
    | (exfalso; omega)
    | (intros; rfl)
    | exact TC.i10_exec _

/-- A settled agent that becomes a helper vacates: it acknowledges its group (all `G` members in
`DEC`), does not move, and records the owner's decision on its group. -/
theorem TC.i10_set (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : (stepSettled deg revN me os).role ≠ 1) :
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
      me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧ (stepSettled deg revN me os).move = none ∧
      decRec (stepSettled deg revN me os).reg = TC.dpj (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz) := by
  revert h1
  unfold stepSettled
  simp only []
  split
  · intro h; exact absurd rfl h
  · rename_i g0 hg
    split_ifs with hc hv
    · intro _
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, rfl⟩
    · intro h; exact absurd rfl h
    · intro h; exact absurd rfl h

/-! ## The decision agreement of two members -/

/-- The group facts at an open DFS-mode decision: every member is at node `x` in stage `3`/`4`, in
DFS mode with head `H`; the owner `o` (label `H`, at `x`, settled or a helper) has acknowledged no
member. -/
structure TC.I10G {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n)
    (H : ℕ) (o : Fin k) : Prop where
  g1 : ∀ j, IsMember R t j → R.pos t j = x ∧
    ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4) ∧
    (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = H
  g2 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 →
    (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt
  lo : R.lab o = H
  po : R.pos t o = x
  ro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3

theorem TC.i10_home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.I10G R t x H o) : home o = x := by
  obtain ⟨-, hpo⟩ := TC.rm_pos_home R h o H F.lo F.ro (fun j hj => (F.g1 j hj).2)
  exact hpo.symm.trans F.po

/-- **The members `i` reads are order-free** under the group facts (as `TC.rm_msOk`). -/
theorem TC.i10_msOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.I10G R t x H o) (i : Fin k) (hhome : home o = R.pos t i) :
    TC.MsOk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t o))
      (TC.msAt R t i) := by
  have hro' : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases F.ro with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  refine ⟨?_, TC.rm_anch R h i, ?_, ?_⟩
  · intro a ha b hb hl
    obtain ⟨y, _, _, rfl⟩ := TC.rm_member_at R t i a ha
    obtain ⟨z, _, _, rfl⟩ := TC.rm_member_at R t i b hb
    rw [TC.rm_lab, TC.rm_lab] at hl
    rw [R.hlab hl]
  · intro a ha b hb hj' he
    obtain ⟨y, hy, _, rfl⟩ := TC.rm_member_at R t i a ha
    obtain ⟨z, hz, _, rfl⟩ := TC.rm_member_at R t i b hb
    rw [h.jobs.1 y z hy hz hj' he]
  · intro a ha
    obtain ⟨y, hy, -, rfl⟩ := TC.rm_member_at R t i a ha
    obtain ⟨hpy, hsy, hmy, hhy⟩ := F.g1 y hy
    show (decode (R.lt t y).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (decode (R.lt t o).reg)).length
    rw [← hhome]
    rcases hsy with h3 | h4
    · by_cases hj : 0 < (decode (R.lt t y).reg).job
      · exact h.jobs.2 y o hy hmy (Or.inr (Or.inr h3)) hj (F.lo.trans hhy.symm)
      · omega
    · have hnA : ¬ TC.Acked R t y := fun hA =>
        F.g2 y hy h4 (hA o (F.po.trans hpy.symm) (F.lo.trans hhy.symm) hro')
      obtain ⟨jx1, jx2⟩ := h.jobx y o hy hmy (Or.inr (Or.inr (Or.inr ⟨h4, hnA⟩)))
        (F.lo.trans hhy.symm)
      by_cases hlt : (decode (R.lt t o).reg).ptr +
          (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab y)).card <
          (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
            (decode (R.lt t o).reg)).length
      · have := jx1 hlt; omega
      · have := jx2 (Nat.le_of_not_lt hlt); omega

/-- **Two members compute the same decision** under the group facts. -/
theorem TC.i10_agree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.I10G R t x H o) (w1 w2 : Fin k) (hw1 : IsMember R t w1)
    (hw2 : IsMember R t w2) (G : ℕ) :
    decideDfs (R.G.degree x) (sh_revOf (R.G.rev x)) (viewOf (R.lt t o)) (TC.msAt R t w1) G =
      decideDfs (R.G.degree x) (sh_revOf (R.G.rev x)) (viewOf (R.lt t o)) (TC.msAt R t w2) G := by
  have hx1 := (F.g1 w1 hw1).1
  have hp1 := TC.ta_perm_all R t w1 hw1 (fun j hj => (F.g1 j hj).1.trans hx1.symm)
  have hp2 := TC.ta_perm_all R t w2 hw2 (fun j hj => (F.g1 j hj).1.trans (F.g1 w2 hw2).1.symm)
  have hok := TC.i10_msOk R h F w1 ((TC.i10_home R h F).trans hx1.symm)
  rw [hx1] at hok
  exact TC.decideDfs_perm _ _ _ G (hp1.trans hp2.symm) hok

/-! ## A designated next home and an unsettled designee -/

theorem TC.i10_nh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t' : ℕ)
    (home : Fin k → Fin n) (c : Fin k) (hD : TC.DesigF R t' c) :
    TC.nextHome R t' home c = TC.mvP R.G (R.pos t' c) (decode (R.lt t' c).reg).dport := by
  have h1 : (R.lt t' c).mem.data.val ≠ 1 := by rcases hD.1 with e | e <;> omega
  have hP : TC.Pending R t' c := ⟨hD.1, hD.2.1, hD.2.2.2, Or.inl hD.2.2.1⟩
  unfold TC.nextHome
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true hP)]

/-- **An unsettled stage-`3` designee for one round**: it keeps its light, or it decides the
record that designates it and becomes a designated forward member. -/
theorem TC.i10_s3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a o : Fin k)
    (ha2 : (R.lt t a).mem.data.val = 2) (h3 : (decode (R.lt t a).reg).stage = 3)
    (hm : (decode (R.lt t a).reg).mode = 0) (hpo : R.pos t o = R.pos t a)
    (hlo : R.lab o = (decode (R.lt t a).reg).head)
    (hro : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o)
    (hk : (decideDfs (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o))
      (TC.msAt R t a) (decode (R.lt t a).reg).gsz).kind = 2)
    (hn : (decideDfs (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o))
      (TC.msAt R t a) (decode (R.lt t a).reg).gsz).new = R.lab a + 1) :
    ((R.lt (t + 1) a).mem.data.val = 2 ∧ (decode (R.lt (t + 1) a).reg).stage = 3 ∧
      (decode (R.lt (t + 1) a).reg).mode = 0 ∧ R.pos (t + 1) a = R.pos t a) ∨
    (TC.DesigF R (t + 1) a ∧ R.pos (t + 1) a = R.pos t a ∧
      (decode (R.lt (t + 1) a).reg).dport = min (decideDfs (R.G.degree (R.pos t a))
        (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o)) (TC.msAt R t a)
        (decode (R.lt t a).reg).gsz).port (k + D + 8)) := by
  obtain ⟨oa, hci, hreg, hrole, hpos⟩ := TC.rm_act R h.basic a
  have hbd := TC.rm_bd R h.basic a
  rcases hci with rfl | rfl
  · left
    dsimp only at hreg hrole hpos
    rw [TC.tk_fin_self (h.basic.1 a) hbd] at hreg
    exact ⟨hrole.trans ha2, by rw [hreg]; exact h3, by rw [hreg]; exact hm, by rw [hpos]; rfl⟩
  · have hma : (viewOf (R.lt t a)).role = 2 ∨ (viewOf (R.lt t a)).role = 3 := Or.inl ha2
    rw [TC.rm_step_mem (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t a))
      (sh_osOf (coLights (R.pos t) (R.lt t) a)) hma] at hreg hrole hpos
    have hf := TC.rm_find_owner R t a o (decode (R.lt t a).reg).head hpo hro hlo
    rcases TC.rm_cls3 (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t a))
        (sh_osOf (coLights (R.pos t) (R.lt t) a)) h3 hm _ hf with he | ⟨-, hnd, -⟩ |
        ⟨-, -, -, hro', hmv, hD⟩
    · left
      rw [he] at hreg hrole hpos
      dsimp only at hreg hrole hpos
      rw [show (viewOf (R.lt t a)).r = decode (R.lt t a).reg from rfl,
        TC.tk_fin_self (h.basic.1 a) hbd] at hreg
      exact ⟨hrole.trans ha2, by rw [hreg]; exact h3, by rw [hreg]; exact hm, by rw [hpos]; rfl⟩
    · exact absurd ⟨hk, by rw [TC.rm_lab]; exact hn.symm⟩ hnd
    · right
      obtain ⟨d1, d2, d3, d4, -⟩ := hD
      obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, e_dport⟩ := TC.tk_fin hreg
      have hlk := R.hlabk a
      have e2 : (decode (R.lt (t + 1) a).reg).dkind = min (decideDfs (R.G.degree (R.pos t a))
          (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o)) (TC.msAt R t a)
          (decode (R.lt t a).reg).gsz).kind (k + D + 8) := by
        rw [e_dkind, d2]; try rfl
      have e3 : (decode (R.lt (t + 1) a).reg).dnew = min (decideDfs (R.G.degree (R.pos t a))
          (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o)) (TC.msAt R t a)
          (decode (R.lt t a).reg).gsz).new (k + D + 8) := by
        rw [e_dnew, d4]; try rfl
      refine ⟨⟨Or.inl (hrole.trans (hro'.trans ha2)), ?_, ?_, ?_⟩, by rw [hpos, hmv]; rfl, ?_⟩
      · rw [e_stage, d1]; omega
      · rw [e2, hk]; omega
      · rw [e3, hn]; omega
      · rw [e_dport, d3]; try rfl

/-! ## The three cases -/

/-- **(K) A kept record.** -/
theorem TC.i10_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hmi : IsMember R t i) (h4 : (decode (R.lt t i).reg).stage = 4)
    (hm0 : (decode (R.lt t i).reg).mode = 0) (hp : R.pos (t + 1) i = R.pos t i)
    (hm1 : IsMember R (t + 1) i) (hs1 : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hk1 : (decode (R.lt (t + 1) i).reg).dkind = 2 ∨ (decode (R.lt (t + 1) i).reg).dkind = 3) :
    ∃ a, R.lab a = (decode (R.lt (t + 1) i).reg).dhead ∧
      ((decode (R.lt (t + 1) i).reg).dkind = 2 → (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1) ∧
      ((TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
          TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport) ∨
        ((decode (R.lt (t + 1) i).reg).dkind = 2 ∧ (R.lt (t + 1) a).mem.data.val = 2 ∧
          (decode (R.lt (t + 1) a).reg).stage = 3 ∧ (decode (R.lt (t + 1) a).reg).mode = 0 ∧
          R.pos (t + 1) a = R.pos (t + 1) i)) := by
  have hag := agree_persist R hroot t i ⟨hmi, h4⟩ ⟨hm1, hs1⟩
  simp only [decRec, List.cons.injEq] at hag
  obtain ⟨a1, a2, a3, -, -, a6, -⟩ := hag
  have hk : (decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3 := by
    rw [← a1]; exact hk1
  obtain ⟨a, hla, hdn, hor⟩ := h.mode.2.2.1 i hmi hm0 h4 hk
  rcases hor with ⟨hta, hha⟩ | ⟨hk2, ha2, ha3, ham, hpa⟩
  · obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hta
    exact ⟨a, by rw [a6]; exact hla, fun hk' => by rw [a3]; exact hdn (by rw [← a1]; exact hk'),
      Or.inl ⟨k1, by rw [k7, hha, hp, a2]⟩⟩
  · have hmA : IsMember R t a := Or.inl ha2
    have hnA : ¬ TC.Acked R t i := TC.rm_notAcked R h a i hmA ha3 hmi h4 hm0
    obtain ⟨o, hpo, hlo, hro, htk⟩ : ∃ o, R.pos t o = R.pos t i ∧
        R.lab o = (decode (R.lt t i).reg).head ∧
        ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) ∧
        (decode (R.lt t o).reg).tick ≠ (decode (R.lt t i).reg).dtgt := by
      simp only [TC.Acked, not_forall, exists_prop] at hnA
      exact hnA
    have hro13 := h.mode.2.1 i hmi hm0 (by omega) o hlo
    have hg := TC.rm_g1P1 R h i o hmi h4 hm0 hlo htk
    obtain ⟨hpj, -⟩ := TC.rm_pos_home R h o _ hlo hro13 hg
    have F : TC.I10G R t (R.pos t i) (decode (R.lt t i).reg).head o :=
      ⟨fun j hj => ⟨(hpj j hj).trans (hpj i hmi).symm, hg j hj⟩,
        fun j hj hj4 => by rw [TC.rm_agree_dtgt _ _ (h.sync.1 j i hj hj4 hmi h4)]; exact htk,
        hlo, hpo, hro13⟩
    have hG : (decode (R.lt t a).reg).gsz = (decode (R.lt t i).reg).gsz := by
      rcases h.group.2.2.1 i a hmi hmA h4 (by omega) (by omega) with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · omega
    have hrec := h.recd.2 i o hmi h4 hm0 hpo hlo hro htk
    have hdr := congrArg decRec hrec
    rw [TC.rm_decRec_withDec] at hdr
    have hagr := TC.i10_agree R h F a i hmA hmi (decode (R.lt t i).reg).gsz
    simp only [decRec, TC.dpj, List.cons.injEq] at hdr
    obtain ⟨r1, r2, r3, -⟩ := hdr
    have hpa' : R.pos t a = R.pos t i := hpa
    have hpb : (decode (R.lt t i).reg).dport ≤ k + D + 8 :=
      TC.rm_bd R h.basic i _ (sh_decRec_sub _ _ (by simp [decRec]))
    rcases TC.i10_s3 R h a o ha2 ha3 ham (hpo.trans hpa'.symm) (hlo.trans (hg a hmA).2.2.symm) hro
        (by rw [hpa', hG, hagr, ← r1]; exact hk2) (by rw [hpa', hG, hagr, ← r3]; exact hdn hk2) with
        ⟨q2, q3, q0, pp⟩ | ⟨hDF, pp, hdp⟩
    · exact ⟨a, by rw [a6]; exact hla, fun _ => by rw [a3]; exact hdn hk2,
        Or.inr ⟨by rw [a1]; exact hk2, q2, q3, q0, by rw [pp, hp]; exact hpa'⟩⟩
    · refine ⟨a, by rw [a6]; exact hla, fun _ => by rw [a3]; exact hdn hk2,
        Or.inl ⟨Or.inr (Or.inr hDF), ?_⟩⟩
      rw [TC.i10_nh R (t + 1) home a hDF, pp, hdp, hpa', hG, hagr, ← r2, min_eq_left hpb, hp, a2]

open Classical in
/-- **(F) A record decided in this round from stage `3`.** -/
theorem TC.i10_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hmi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage = 3)
    (hm0 : (decode (R.lt t i).reg).mode = 0) (hlo : R.lab o = (decode (R.lt t i).reg).head)
    (hpo : R.pos t o = R.pos t i) (hto : TC.TreeAg R t o)
    (hc : ((TC.msAt R t i).filter (fun v => [3, 4].contains v.r.stage)).length =
      (decode (R.lt t i).reg).gsz)
    (out : Out) (hreg : decode (R.lt (t + 1) i).reg = finish D k out.reg)
    (hpos : R.pos (t + 1) i = R.pos t i)
    (hD : TC.DecOf out.reg (decode (R.lt t i).reg) (decideDfs (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t o)) (TC.msAt R t i)
      (decode (R.lt t i).reg).gsz))
    (hm1 : IsMember R (t + 1) i) (hs1 : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hk1 : (decode (R.lt (t + 1) i).reg).dkind = 2 ∨ (decode (R.lt (t + 1) i).reg).dkind = 3) :
    ∃ a, R.lab a = (decode (R.lt (t + 1) i).reg).dhead ∧
      ((decode (R.lt (t + 1) i).reg).dkind = 2 → (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1) ∧
      ((TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
          TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport) ∨
        ((decode (R.lt (t + 1) i).reg).dkind = 2 ∧ (R.lt (t + 1) a).mem.data.val = 2 ∧
          (decode (R.lt (t + 1) a).reg).stage = 3 ∧ (decode (R.lt (t + 1) a).reg).mode = 0 ∧
          R.pos (t + 1) a = R.pos (t + 1) i)) := by
  have hro13 := h.mode.2.1 i hmi hm0 (by omega) o hlo
  have hroM : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases hro13 with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  obtain ⟨hMH, hor⟩ := TC.rm_g1P23 R h i hmi h3 hm0
  have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4) := by
    rcases hor with hA | hC
    · obtain ⟨hpj, -⟩ := TC.rm_pos_home R h o _ hlo hro13 (fun j hj => ⟨hA j hj, hMH j hj⟩)
      exact fun j hj => ⟨(hpj j hj).trans (hpj i hmi).symm, hA j hj⟩
    · exact TC.rm_allDec R t i (Or.inl h3) hmi (hc.trans hC.symm)
  have hg2 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 →
      (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt := by
    intro j hj hj4 he
    apply TC.rm_notAcked R h i j hmi h3 hj hj4 (hMH j hj).1
    intro o2 _ hlo2 _
    have : o2 = o := R.hlab (hlo2.trans ((hMH j hj).2.trans hlo.symm))
    rw [this]; exact he
  have F : TC.I10G R t (R.pos t i) (decode (R.lt t i).reg).head o :=
    ⟨fun j hj => ⟨(hall j hj).1, (hall j hj).2, (hMH j hj).1, (hMH j hj).2⟩, hg2, hlo, hpo,
      hro13⟩
  have hhome : home o = R.pos t i := TC.i10_home R h F
  have hk3f := fun hk => TC.i10_k3 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz hk
  have hk2f := fun hk => TC.i10_k2 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz hk
  simp only [TC.rm_viewr] at hk3f
  generalize hX : decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz = X at hD hk3f hk2f
  obtain ⟨d1, d2, d3, d4, -, -, d7, -⟩ := hD
  have hfd := TC.rm_fin_dec D k out.reg
  rw [← hreg] at hfd
  simp only [decRec, List.map_cons, List.map_nil, List.cons.injEq] at hfd
  obtain ⟨e1, e2, e3, -, -, e6, -⟩ := hfd
  rw [d2] at e1
  rw [d3] at e2
  rw [d4] at e3
  rw [d7] at e6
  have hK : X.kind = 2 ∨ X.kind = 3 := by rw [e1] at hk1; omega
  rcases hK with hK | hK
  · -- kind `2`: the designee is the minimum unsettled label at the node
    obtain ⟨j0, hj0⟩ := h.uns.1 i hmi hm0 (by omega)
    have hj0M : IsMember R t j0 := Or.inl hj0
    have hu : ∃ u ∈ TC.msAt R t i, u.role = 2 :=
      ⟨viewOf (R.lt t j0), List.mem_filter.mpr ⟨TC.rm_mem_view R t i j0 (hall j0 hj0M).1,
        (TC.isMem_viewOf _).mpr hj0M⟩, hj0⟩
    obtain ⟨v, hv, hv2, hvl⟩ := TC.i10_newOwner _ hu
    obtain ⟨hnew, hhd⟩ := hk2f hK
    obtain ⟨a, haM, hpa, rfl⟩ := TC.rm_member_at R t i v hv
    rw [TC.rm_lab] at hvl
    have hlk := R.hlabk a
    have ehd : (decode (R.lt (t + 1) i).reg).dhead = R.lab a := by
      rw [e6, hhd, ← hvl]; omega
    have ednew : (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 := by
      rw [e3, hnew, hhd, ← hvl]; omega
    have edk : (decode (R.lt (t + 1) i).reg).dkind = 2 := by rw [e1, hK]; omega
    have ha2 : (R.lt t a).mem.data.val = 2 := hv2
    have hXn : X.new = R.lab a + 1 := by rw [hnew, hhd, ← hvl]
    by_cases hai : a = i
    · have hDF : TC.DesigF R (t + 1) i := ⟨hm1, hs1, edk, by rw [ednew, hai]⟩
      exact ⟨i, by rw [ehd, hai], fun _ => by rw [ednew, hai],
        Or.inl ⟨Or.inr (Or.inr hDF), TC.i10_nh R (t + 1) home i hDF⟩⟩
    · have hpa' : R.pos t a = R.pos t i := hpa
      have hma : (decode (R.lt t a).reg).mode = 0 := (hMH a haM).1
      have hloa : R.lab o = (decode (R.lt t a).reg).head := hlo.trans (hMH a haM).2.symm
      have hagr := TC.i10_agree R h F a i haM hmi (decode (R.lt t i).reg).gsz
      rw [hX] at hagr
      rcases (hall a haM).2 with h3a | h4a
      · -- an unsettled member in stage `3`
        have hG : (decode (R.lt t a).reg).gsz = (decode (R.lt t i).reg).gsz :=
          ((h.group.1 i a hmi haM (by omega) (by omega)).1).symm
        have hXa : decideDfs (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
            (viewOf (R.lt t o)) (TC.msAt R t a) (decode (R.lt t a).reg).gsz = X := by
          rw [hpa', hG]; exact hagr
        rcases TC.i10_s3 R h a o ha2 h3a hma (hpo.trans hpa'.symm) hloa hroM
            (by rw [hXa]; exact hK) (by rw [hXa]; exact hXn) with
            ⟨r2, s3, m0, pp⟩ | ⟨hDF, pp, hdp⟩
        · exact ⟨a, ehd.symm, fun _ => ednew, Or.inr ⟨edk, r2, s3, m0, by rw [pp, hpos]; exact hpa'⟩⟩
        · refine ⟨a, ehd.symm, fun _ => ednew, Or.inl ⟨Or.inr (Or.inr hDF), ?_⟩⟩
          rw [TC.i10_nh R (t + 1) home a hDF, pp, hdp, hXa, e2, hpos, hpa']
      · -- a member in stage `DEC`, already designated by the same record
        have htka := hg2 a haM h4a
        have hnAa : ¬ TC.Acked R t a :=
          TC.ta_notAcked R t a o (hpo.trans hpa'.symm) hloa hroM htka
        have hcardA : (Finset.univ.filter (fun j => IsMember R t j)).card =
            (decode (R.lt t a).reg).gsz := by
          rcases (h.deck a haM h4a).1 hma with hk | hk | hk | hk
          · exact (h.count a ⟨haM, h4a, hma, Or.inl hk⟩).2 hnAa
          · exact (h.count a ⟨haM, h4a, hma, Or.inr (Or.inl hk)⟩).2 hnAa
          · exact (h.count a ⟨haM, h4a, hma, Or.inr (Or.inr hk)⟩).2 hnAa
          · exact h.grp.2 a haM h4a hma hk hnAa
        have hcardI : (Finset.univ.filter (fun j => IsMember R t j)).card =
            (decode (R.lt t i).reg).gsz := by
          rw [← hc, TC.rm_count R t i (Or.inl h3) hmi]
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro j _
          exact ⟨fun hj => ⟨(hall j hj).1, hj, (hall j hj).2⟩, fun hj => hj.2.1⟩
        have hG : (decode (R.lt t a).reg).gsz = (decode (R.lt t i).reg).gsz :=
          hcardA.symm.trans hcardI
        have hrec := h.recd.2 a o haM h4a hma (hpo.trans hpa'.symm) hloa hroM htka
        have hdr := congrArg decRec hrec
        rw [TC.rm_decRec_withDec, hpa', hG, hagr] at hdr
        simp only [decRec, TC.dpj, List.cons.injEq] at hdr
        obtain ⟨r1, r2, r3, -⟩ := hdr
        have hDa : TC.DesigF R t a := ⟨haM, h4a, by rw [r1]; exact hK, by rw [r3]; exact hXn⟩
        have hPa : TC.Pending R t a := ⟨haM, h4a, hDa.2.2.2, Or.inl hDa.2.2.1⟩
        have hha := h.tree.2.1 a hPa
        obtain ⟨k1, -, -, -, -, -, k7, -⟩ :=
          TC.tree_keep R hroot hinit ht h a (Or.inr (Or.inr hDa))
        have hpb : (decode (R.lt t a).reg).dport ≤ k + D + 8 :=
          TC.rm_bd R h.basic a _ (sh_decRec_sub _ _ (by simp [decRec]))
        rw [r2] at hpb
        refine ⟨a, ehd.symm, fun _ => ednew, Or.inl ⟨k1, ?_⟩⟩
        rw [k7, hha, hpos, hpa', e2, r2, min_eq_left hpb]
  · -- kind `3`: back to the parent through `pPort`
    obtain ⟨hpar, hport, hhead⟩ := hk3f hK
    obtain ⟨a, hla, hra, -, hha⟩ := h.tree.2.2.1 o hto hpar
    have hta : TC.TreeAg R t a := by
      rcases hra with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hta
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bpar, bpp, -⟩ :=
      TC.rm_le _ _ (TC.rm_bd R h.basic o)
    refine ⟨a, ?_, fun h2 => ?_, Or.inl ⟨k1, ?_⟩⟩
    · rw [e6, hhead]; omega
    · rw [e1, hK] at h2; omega
    · rw [k7, hha, hhome, hpos, e2, hport, min_eq_left bpp]

open Classical in
/-- **(V) A settled owner that vacates** records its group's decision. -/
theorem TC.i10_vac {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hr1 : (R.lt t c).mem.data.val = 1)
    (hreg : decode (R.lt (t + 1) c).reg = finish D k (stepSettled (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (sh_osOf (coLights (R.pos t) (R.lt t) c))).reg)
    (hpos : R.pos (t + 1) c = stepTo R.G (R.pos t c) (toAct D (stepSettled (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (sh_osOf (coLights (R.pos t) (R.lt t) c))).move))
    (hne1 : (stepSettled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))).role ≠ 1)
    (hk1 : (decode (R.lt (t + 1) c).reg).dkind = 2 ∨ (decode (R.lt (t + 1) c).reg).dkind = 3) :
    ∃ a, R.lab a = (decode (R.lt (t + 1) c).reg).dhead ∧
      ((decode (R.lt (t + 1) c).reg).dkind = 2 → (decode (R.lt (t + 1) c).reg).dnew = R.lab a + 1) ∧
      ((TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
          TC.mvP R.G (R.pos (t + 1) c) (decode (R.lt (t + 1) c).reg).dport) ∨
        ((decode (R.lt (t + 1) c).reg).dkind = 2 ∧ (R.lt (t + 1) a).mem.data.val = 2 ∧
          (decode (R.lt (t + 1) a).reg).stage = 3 ∧ (decode (R.lt (t + 1) a).reg).mode = 0 ∧
          R.pos (t + 1) a = R.pos (t + 1) c)) := by
  obtain ⟨g0, hg0, hdecs, htick, hg0st, hmv, hdr⟩ := TC.i10_set _ _ _ _ hne1
  have hp : R.pos (t + 1) c = R.pos t c := by rw [hpos, hmv]; rfl
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hposg, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := TC.rm_lab R t c
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g :=
    TC.ta_notAcked R t g c hposg.symm hghead.symm (Or.inl hr1) htk
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hposg.symm hghead.symm (Or.inl hr1) htk
  rw [hposg] at hrec
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
  -- the members: all at the node, in `DEC`, in DFS mode with head `lab c` (as `TC.ta_ackS`)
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
    exact TC.rm_agree_dtgt _ _ (h.sync.1 a g ha hsa hgM hgs4)
  have hnack : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      R.pos t a = R.pos t c → (decode (R.lt t a).reg).head = R.lab c → ¬ TC.Acked R t a := by
    intro a ha hsa hpa hha hA
    exact htk ((hA c hpa.symm hha.symm (Or.inl hr1)).trans (hdt a ha hsa))
  have hgrp : ∀ a, R.pos t a = R.pos t g → ((R.lt t a).mem.data.val = 2 ∨
      (R.lt t a).mem.data.val = 3) →
      (decode (R.lt t a).reg).mode = 0 ∧ (decode (R.lt t a).reg).head = R.lab c :=
    fun a _ ha => ⟨(hall a ha).2.1, (hall a ha).2.2.1⟩
  have member (v : View)
      (hv : v ∈ (viewOf (R.lt t g) :: sh_osOf (coLights (R.pos t) (R.lt t) g)).filter isMem) :
      ∃ a, IsMember R t a ∧ v = viewOf (R.lt t a) := by
    obtain ⟨a, ha, -, rfl⟩ := TC.ta_member_at R t g v hv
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
      exact TC.ta_anch R h g a ha b hb ra rb hf he hp'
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
  have hagree := TC.ack_agree R t g c hposg.symm hgM hr1 hgrp (R.G.degree (R.pos t c))
    (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t g).reg).gsz hok
  have hXF : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
        (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
        (decode (R.lt t g).reg).gsz = X :=
    hagree.trans hX
  have hdr' := hdr.trans (congrArg TC.dpj hXF)
  have hdg : decRec (decode (R.lt t g).reg) = TC.dpj X := by
    have := congrArg decRec hrec
    rwa [TC.rm_decRec_withDec] at this
  have hfd := TC.rm_fin_dec D k (stepSettled (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (sh_osOf (coLights (R.pos t) (R.lt t) c))).reg
  rw [← hreg, hdr', ← hdg,
    TC.rm_map_min _ _ (fun x hx => TC.rm_bd R h.basic g x (sh_decRec_sub _ x hx))] at hfd
  simp only [decRec, List.cons.injEq] at hfd
  obtain ⟨f1, f2, f3, -, -, f6, -⟩ := hfd
  have hkg : (decode (R.lt t g).reg).dkind = 2 ∨ (decode (R.lt t g).reg).dkind = 3 := by
    rw [← f1]; exact hk1
  obtain ⟨a, hla, hdn, hor⟩ := h.mode.2.2.1 g hgM hgm0 hgs4 hkg
  rcases hor with ⟨hta, hha⟩ | ⟨-, ha2, ha3, -, -⟩
  · obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hta
    exact ⟨a, by rw [f6]; exact hla, fun hk' => by rw [f3]; exact hdn (by rw [← f1]; exact hk'),
      Or.inl ⟨k1, by rw [k7, hha, hp, hposg, f2]⟩⟩
  · exact absurd (hall a (Or.inl ha2)).2.2.2 (by omega)

/-- **`OwnMode` I10 after one round**: targets of recorded DFS moves (kinds 2/3) at round `t + 1`. -/
theorem TC.mode_rec_i10 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)  :
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode = 0 →
      (decode (R.lt (t + 1) i).reg).stage = 4 →
      ((decode (R.lt (t + 1) i).reg).dkind = 2 ∨ (decode (R.lt (t + 1) i).reg).dkind = 3) → ∃ a,
        R.lab a = (decode (R.lt (t + 1) i).reg).dhead ∧
        ((decode (R.lt (t + 1) i).reg).dkind = 2 → (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1) ∧
        ((TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
            TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport) ∨
          ((decode (R.lt (t + 1) i).reg).dkind = 2 ∧ (R.lt (t + 1) a).mem.data.val = 2 ∧
            (decode (R.lt (t + 1) a).reg).stage = 3 ∧ (decode (R.lt (t + 1) a).reg).mode = 0 ∧
            R.pos (t + 1) a = R.pos (t + 1) i))) := by
  intro i hm1 hmo1 hs1 hk1
  obtain ⟨oi, hci, hreg, hrole, hpos⟩ := TC.rm_act R h.basic i
  obtain ⟨fs, fm, -⟩ := TC.rm_fin D k oi.reg
  have hs4o : oi.reg.stage = 4 := by have := hs1; rw [hreg, fs] at this; omega
  have hm0o : oi.reg.mode = 0 := by have := hmo1; rw [hreg, fm] at this; omega
  have hro1 : oi.role ≠ 1 := by rw [← hrole]; rcases hm1 with e | e <;> omega
  rcases hci with rfl | hst
  · dsimp only at hs4o hm0o hrole hpos
    exact TC.i10_keep R hroot hinit ht h i (by unfold IsMember; rw [← hrole]; exact hm1) hs4o hm0o
      (by rw [hpos]; rfl) hm1 hs1 hk1
  · have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    have h0 := h.basic.2.1 i
    by_cases hr1 : (R.lt t i).mem.data.val = 1
    · rw [TC.rm_step_set (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hr1] at hst
      subst hst
      exact TC.i10_vac R hroot hinit ht h i hr1 hreg hpos hro1 hk1
    · have hmi : IsMember R t i := by unfold IsMember; omega
      rw [TC.rm_step_mem (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hmi] at hst
      rw [hst] at hs4o hm0o hro1 hreg hpos
      obtain ⟨hS, hM⟩ := TC.rm_from4 _ _ _ _ hs4o hm0o hro1
      rcases hS with h3 | h4
      · obtain ⟨o, hlo, hto, -⟩ := h.mode.1 i hmi hM
        cases hf : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).find?
            (fun v => v.lab == (viewOf (R.lt t i)).r.head && (v.role == 1 || isMem v)) with
        | none =>
          exfalso
          have he := TC.rm_cls3n (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
            (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) h3 hM hf
          rw [he] at hs4o
          have h3' : (viewOf (R.lt t i)).r.stage = 3 := h3
          dsimp only at hs4o
          omega
        | some v =>
          obtain ⟨rfl, hpo⟩ := TC.rm_find_some R t i o _ hlo v hf
          rcases TC.rm_cls3 _ _ _ _ h3 hM _ hf with he | ⟨hc, -, he⟩ | ⟨hc, -, -, -, hmv, hD⟩
          · rw [he] at hs4o
            have h3' : (viewOf (R.lt t i)).r.stage = 3 := h3
            dsimp only at hs4o
            omega
          · rw [he] at hreg hpos
            exact TC.i10_fresh R hroot hinit ht h i o hmi h3 hM hlo hpo hto hc _ hreg
              (by rw [hpos]; rfl) (TC.rm_withDec_decOf _ _) hm1 hs1 hk1
          · exact TC.i10_fresh R hroot hinit ht h i o hmi h3 hM hlo hpo hto hc _ hreg
              (by rw [hpos, hmv]; rfl) hD hm1 hs1 hk1
      · have hmv := TC.i10_s4 _ _ _ _ h4 hM hs4o hro1
        exact TC.i10_keep R hroot hinit ht h i hmi h4 hM (by rw [hpos, hmv]; rfl) hm1 hs1 hk1

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
