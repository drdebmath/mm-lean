module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCMsOk
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRecM2
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCGrpSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the acknowledgement after one round, `OwnTree` I4 and `RecOk` M2 (hub task 3739 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: helpers of `TC.tree_succ` (I4, the last
child of an owner) and `TC.rec_succ` (M2, the record of a member before the acknowledgement)
(`Run/TCTreeSucc.lean`).  `TC.tree_last` takes as premise the facts of `TC.tree_keep`
(`Run/TCTreeStep.lean`): a tree agent at `t` is one at `t + 1` with its `par` and `pAt`; the caller
discharges it.  Restubbed after the third extension ruling of 14 Dec 19:44: `h.grp : TC.GrpNode R t`
(every member at the node of an unacknowledged DFS-mode record, kinds `1`/`2`/`3`/`6`, is in DFS
mode with the same head; the kind-`6` member count) supplies the premise of `TC.ack_agree` excluded
by the #3842 fragment.  `TC.rec_m2` and `TC.grp_succ` are the split pieces #3845 (`Run/TCRecM2.lean`)
and #3846 (`Run/TCGrpSucc.lean`) as `TC.rec_m2_core` and `TC.grp_succ_core`; the stubs here apply them.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnTree` I4 holds at round `t + 1` | `TC.tree_last` | PROVED (from `TC.Cert` at round `t` and the `TC.tree_keep` facts) |
| the same: `RecOk` M2 holds at round `t + 1` | `TC.rec_m2` | PROVED (via `TC.rec_m2_core`, `Run/TCRecM2.lean`, #3845) |
| the same: `TC.GrpNode` holds at round `t + 1` | `TC.grp_succ` | PROVED (via `TC.grp_succ_core`, `Run/TCGrpSucc.lean`, #3846) |

Proof of `TC.tree_last`.  An owner's `last` changes only by its own acknowledgement of a kind-`2`
record (`TC.ta_oreg_last`) or by a self-acknowledging helper owner (`TC.ta_ackH`).  For a settled
owner (`TC.ta_ackS`): M2 of the head `g` of the group and `TC.ta_kinds` give the decision; the
members at the node are all in `DEC` (`TC.DecCountOk` for kinds `1`-`3`, `TC.GrpNode` for kind `6`),
so `TC.MsOk` holds and `TC.ack_agree` identifies the owner's decision with the designee's record,
which joins the tree with `par = lab o + 1` and `pAt + 1 = last`.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## The `last` field over one step -/

set_option maxHeartbeats 1000000 in
/-- `decideDfs` keeps the owner's `last`, except a kind-`2` decision, which writes `port + 1`. -/
theorem TC.ta_oreg_last (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.last = o.r.last ∨
      ((decideDfs deg revN o ms G).kind = 2 ∧
        (decideDfs deg revN o ms G).oreg.last = (decideDfs deg revN o ms G).port + 1) := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    first | (left; rfl) | (right; exact ⟨rfl, rfl⟩)

theorem TC.ta_setS_last (r : Reg) (i q : ℕ) : (setS r i q).last = r.last := by
  unfold setS; split <;> rfl

theorem TC.ta_walk_last (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.last = me.r.last := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, TC.ta_setS_last]

theorem TC.ta_exec_last (me : View) : (execute me).reg.last = me.r.last := by
  unfold execute
  simp only []
  split_ifs <;> rfl

/-- The shape of one settled step for `last`: an acknowledgement of a kind-`2` decision of the
group at the node. -/
def TC.AckS (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
    ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
      (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
    me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
    (decideDfs deg revN me (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab))
      g0.r.gsz).kind = 2 ∧
    out.reg.last = (decideDfs deg revN me
      (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).port + 1

theorem TC.ta_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).reg.last = me.r.last ∨
      TC.AckS deg revN me os (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · rcases TC.ta_oreg_last deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz
        with h | ⟨hk, hl⟩
      · left; exact h
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, hk, hl⟩
    · rcases TC.ta_oreg_last deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz
        with h | ⟨hk, hl⟩
      · left; exact h
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, hk, hl⟩
    · left; rfl

/-- The shape of one member step for `last`: kept, reset to `0` (forward designation), or the
self-acknowledgement of a helper owner. -/
theorem TC.ta_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).reg.last = me.r.last ∨
      (stepMember deg revN me os).reg.last = 0 ∨
      (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧ me.role = 3 ∧
        (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
        me.r.tick ≠ me.r.dtgt ∧
        (stepMember deg revN me os).reg =
          (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inl (TC.ta_walk_last deg revN me os)
  by_cases h0 : me.r.mode = 0
  · simp only [stepMember, h2, h0, beq_self_eq_true, ite_true, beq_iff_eq, ite_false]
    split
    all_goals (try split_ifs)
    all_goals first
      | exact Or.inl rfl
      | exact Or.inl (TC.ta_exec_last _)
      | exact Or.inr (Or.inl rfl)
      | (left; simp [push, TC.ta_setS_last]; done)
      | (right; right
         simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at *
         obtain ⟨⟨⟨hl1, hl2⟩, hl3⟩, hl4⟩ := ‹_ ∧ _›
         exact ⟨by assumption, by simp, hl1, hl2, hl3, hl4, by first | rfl | trivial⟩)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl rfl
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl rfl
        | exact Or.inl (TC.ta_exec_last _)

/-! ## The members at a node -/

/-- The views at the node of `i` that pass `q`, as the agents at that node passing `q`
(`TC.rm_local_coe`). -/
theorem TC.ta_local_coe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (q : View → Bool) (hq : q (viewOf (R.lt t i)) = true) :
    ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter q : List View)) :
      Multiset View) =
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ q (viewOf (R.lt t j)) = true)).val.map
        (fun j => viewOf (R.lt t j)) :=
  TC.rm_local_coe R t i q hq

theorem TC.ta_filt4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) :
    (TC.msAt R t w).filter (fun v => [4].contains v.r.stage) =
      (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter
        (fun v => isMem v && [4].contains v.r.stage) := by
  simp only [TC.msAt, List.filter_filter, Bool.and_comm]

open Classical in
/-- If the members in stage `DEC` at the node of `w` are as many as all members, every member is
at that node in stage `DEC`. -/
theorem TC.ta_allDec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (G : ℕ) (hw : IsMember R t w) (hw4 : (decode (R.lt t w).reg).stage = 4)
    (hcard : (Finset.univ.filter (fun j => IsMember R t j)).card = G)
    (hlen : ((TC.msAt R t w).filter (fun v => [4].contains v.r.stage)).length = G) :
    ∀ j, IsMember R t j → R.pos t j = R.pos t w ∧ (decode (R.lt t j).reg).stage = 4 := by
  have hq : (fun v : View => isMem v && [4].contains v.r.stage) (viewOf (R.lt t w)) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨(TC.isMem_viewOf _).mpr hw, by simp [viewOf, hw4]⟩
  have hc := congrArg Multiset.card
    (TC.ta_local_coe R t w (fun v : View => isMem v && [4].contains v.r.stage) hq)
  rw [Multiset.coe_card, ← TC.ta_filt4, hlen, Multiset.card_map, Finset.card_val] at hc
  have hsub : Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧
      (isMem (viewOf (R.lt t j)) && [4].contains (viewOf (R.lt t j)).r.stage) = true) ⊆
      Finset.univ.filter (fun j => IsMember R t j) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
    exact (TC.isMem_viewOf _).mp ha.2.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, ← hc])
  intro j hj
  have hjS : j ∈ Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧
      (isMem (viewOf (R.lt t j)) && [4].contains (viewOf (R.lt t j)).r.stage) = true) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hjS
  exact ⟨hjS.1, by simpa [viewOf] using hjS.2.2⟩

/-- A member view that `w` reads belongs to a member at the node of `w` (`TC.rm_member_at`). -/
theorem TC.ta_member_at {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (v : View) (hv : v ∈ TC.msAt R t w) :
    ∃ j, IsMember R t j ∧ R.pos t j = R.pos t w ∧ v = viewOf (R.lt t j) :=
  TC.rm_member_at R t w v hv

open Classical in
/-- With every member at the node of `w`, the members `w` reads are all members, up to order. -/
theorem TC.ta_perm_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hw : IsMember R t w) (hall : ∀ j, IsMember R t j → R.pos t j = R.pos t w) :
    (TC.msAt R t w).Perm (TC.allMs R t) := by
  have hS : Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧ isMem (viewOf (R.lt t j)) = true) =
      Finset.univ.filter (fun j => IsMember R t j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact (TC.isMem_viewOf _).mp h
    · intro h; exact ⟨hall j h, (TC.isMem_viewOf _).mpr h⟩
  apply Multiset.coe_eq_coe.mp
  unfold TC.msAt
  rw [TC.ta_local_coe R t w isMem ((TC.isMem_viewOf _).mpr hw), hS]
  unfold TC.allMs
  rw [← Multiset.map_coe, Finset.coe_toList]

/-- Helper anchors among the members `w` reads are unique (`AnchorsOk`, `HomesOk`; proved as
`TC.rm_anch`). -/
theorem TC.ta_anch {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k) :
    ∀ u ∈ TC.msAt R t w, ∀ v ∈ TC.msAt R t w,
      u.role = 3 → v.role = 3 → 2 ≤ u.r.fLab → u.r.fLab = v.r.fLab → u.r.aPort = v.r.aPort →
      u = v :=
  TC.rm_anch R h w

/-- A kind-`2` decision leaves by the probe port of an unresolved job (as `fwdPort_dfsForward`). -/
theorem TC.ta_fwd {deg G : ℕ} {revN : ℕ → ℕ} {o : View} {ms : List View} {d : Dec}
    (hd : decideDfs deg revN o ms G = d) (hk : d.kind = 2) :
    ∃ m ∈ ms, 0 < m.r.job ∧ resolve ms m = none ∧
      d.port = (probeOrder deg revN o.r).getD (m.r.job - 1) 0 := by
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d
    simp at hk
  · split at hd
    · split at hd
      · split at hd <;> subst d <;> simp at hk
      · subst d
        simp at hk
    · rename_i i0 rest hunv
      subst d
      have hm : rest.foldl min i0 ∈ i0 :: rest := by
        rcases TC.foldl_min_mem rest i0 with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      rw [← hunv] at hm
      obtain ⟨⟨j, target⟩, ht, hji⟩ := List.mem_map.mp hm
      obtain ⟨ht, htNone⟩ := List.mem_filter.mp ht
      obtain ⟨m, hms, heq⟩ := List.mem_filterMap.mp ht
      split at heq
      · rename_i hjob
        cases heq
        refine ⟨m, hms, hjob, Option.isNone_iff_eq_none.mp htNone, ?_⟩
        simp only at hji
        rw [← hji]
      · contradiction

/-- An owner whose tick differs from the record's target has not acknowledged it. -/
theorem TC.ta_notAcked {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i o : Fin k) (hpos : R.pos t o = R.pos t i) (hlab : R.lab o = (decode (R.lt t i).reg).head)
    (ho : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o)
    (htk : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t i).reg).dtgt) : ¬ TC.Acked R t i :=
  fun hA => htk (hA o hpos hlab ho)

/-! ## The acknowledgement cases of `TC.tree_last` -/

/-- The kinds of a DFS decision: `1`, `2`, `3` or the stop `6`. -/
theorem TC.ta_kinds (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

set_option maxHeartbeats 1000000 in
open Classical in
/-- A settled owner acknowledges a kind-`2` decision of its group: the designee is a tree agent at
`t + 1` below it at the decided port. -/
theorem TC.ta_ackS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hkeep : ∀ c, TC.TreeAg R t c → TC.TreeAg R (t + 1) c ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt)
    (c : Fin k) (hr1 : (R.lt t c).mem.data.val = 1) (out : Out)
    (hA : TC.AckS (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (sh_osOf (coLights (R.pos t) (R.lt t) c)) out) :
    ∃ c', TC.TreeAg R (t + 1) c' ∧ (decode (R.lt (t + 1) c').reg).par = R.lab c + 1 ∧
      (decode (R.lt (t + 1) c').reg).pAt + 1 = min out.reg.last (k + D + 8) := by
  obtain ⟨g0, hg0, hdecs, htick, hg0st, hk2F, hlastF⟩ := hA
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hpos, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs hk2F hlastF
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g :=
    TC.ta_notAcked R t g c hpos.symm hghead.symm (Or.inl hr1) htk
  -- (M2): the record of `g` is the decision `c` recomputes from the members `g` reads
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hpos.symm hghead.symm (Or.inl hr1) htk
  rw [hpos] at hrec
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  have hnew := TC.ds_decideDfs_new (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk hnew
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
  have hp : (decode (R.lt t g).reg).dport = X.port := congrArg Reg.dport hrec
  have hn : (decode (R.lt t g).reg).dnew = X.new := congrArg Reg.dnew hrec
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
  have hagree := TC.ack_agree R t g c hpos.symm hgM hr1 hgrp (R.G.degree (R.pos t c))
    (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t g).reg).gsz hok
  have hXF : X = decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
        (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
        (decode (R.lt t g).reg).gsz :=
    hX.symm.trans hagree.symm
  have hk2X : X.kind = 2 := by rw [hXF]; exact hk2F
  have hlastX : out.reg.last = X.port + 1 := by rw [hXF]; exact hlastF
  have hk2' : (decode (R.lt t g).reg).dkind = 2 := hk.trans hk2X
  have hfwd := TC.ta_fwd hX hk2X
  have hperm := TC.ta_perm_all R t g hgM (fun j hj => (hall j hj).1.trans hpos.symm)
  obtain ⟨y, hy, hy'⟩ := hnew hk2X
  rcases hy' with hy0 | ⟨v, hv, -, hvl⟩
  · -- no unsettled member: the target is the root's home, which is visited
    exfalso
    obtain ⟨a, -, hdn, hor⟩ := h.mode.2.2.1 g hgM hgm0 hgs4 (Or.inl hk2')
    have hla : R.lab a = 0 := by
      have := hdn hk2'
      rw [hn, hy, hy0] at this
      omega
    obtain ⟨hr1a, -⟩ := h.root a hla
    have hhome : home a = TC.mvP R.G (R.pos t c) (decode (R.lt t g).reg).dport := by
      rcases hor with ⟨-, hh⟩ | ⟨-, h2a, -⟩
      · rw [hh, hpos]
      · omega
    have hvis := h.homes.2.1 a (Or.inl hr1a)
    obtain ⟨m, hm, hjob, hres, hport⟩ := hfwd
    obtain ⟨jm, hjmM, -, rfl⟩ := TC.ta_member_at R t g m hm
    obtain ⟨hjmpos, hjmm0, hjmhead, hjms4⟩ := hall jm hjmM
    have hnAm : ¬ TC.Acked R t jm := hnack jm hjmM hjms4 hjmpos hjmhead
    have hpr := (h.probe jm c hjmM hjmm0 (Or.inr ⟨hjms4, hnAm⟩) hjob hjmhead.symm).1
    have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
      rw [← TC.resolve_perm hperm (TC.ta_anch R h g)]
      exact hres
    have hnv := hpr hres'
    rw [← homei] at hnv
    have e1 : (decode (R.lt t g).reg).dport = (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).getD
          ((decode (R.lt t jm).reg).job - 1) 0 := by
      rw [hp, hport]
      try rfl
    exact hnv (by rw [← e1, ← hhome]; exact hvis)
  · -- the designee `j`
    obtain ⟨j, hjm, -, rfl⟩ := TC.ta_member_at R t g v hv
    have hjs4 := (hall j hjm).2.2.2
    have hag := h.sync.1 g j hgM hgs4 hjm hjs4
    simp only [decRec, List.cons.injEq] at hag
    obtain ⟨a1, a2, a3, -⟩ := hag
    have hlj : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
    have hjD : TC.DesigF R t j := ⟨hjm, hjs4, by rw [← a1]; exact hk2',
      by rw [← a3, hn, hy, ← hvl, hlj]⟩
    obtain ⟨m1, m2, -, -⟩ := h.recd.1 j hjD
    have hhead : (decode (R.lt t j).reg).head = R.lab c := (hall j hjm).2.2.1
    obtain ⟨k1, k2, k3⟩ := hkeep j (Or.inr (Or.inr hjD))
    obtain ⟨hq, -⟩ := h.port j c (Or.inr (Or.inr hjD)) (by rw [m1]; omega)
      (by rw [m1, hhead])
    have hpD : X.port < D := by rw [← hp, a2, ← m2]; exact hq
    refine ⟨j, k1, by rw [k2, m1, hhead], ?_⟩
    rw [k3, m2, ← a2, hp, hlastX]
    exact (min_eq_left (by omega)).symm

/-- A helper owner acknowledges its own kind-`2` decision. -/
theorem TC.ta_ackH {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hkeep : ∀ c, TC.TreeAg R t c → TC.TreeAg R (t + 1) c ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt)
    (c : Fin k) (h3 : (R.lt t c).mem.data.val = 3) (out : Out)
    (hs4 : (decode (R.lt t c).reg).stage = 4) (hm0 : (decode (R.lt t c).reg).mode = 0)
    (hlh : R.lab c = (decode (R.lt t c).reg).head)
    (hlen : ((TC.msAt R t c).filter (fun v => [4].contains v.r.stage)).length =
      (decode (R.lt t c).reg).gsz)
    (htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t c).reg).dtgt)
    (hreg : out.reg = (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).oreg)
    (hl : 0 < min out.reg.last (k + D + 8)) :
    ∃ c', TC.TreeAg R (t + 1) c' ∧ (decode (R.lt (t + 1) c').reg).par = R.lab c + 1 ∧
      (decode (R.lt (t + 1) c').reg).pAt + 1 = min out.reg.last (k + D + 8) := by
  obtain ⟨hkk, -, -, -⟩ := h.basic
  have hmem : IsMember R t c := Or.inr h3
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  rcases TC.ta_oreg_last (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz with hk | ⟨hk2, hlp⟩
  · have hlast' : min out.reg.last (k + D + 8) = (decode (R.lt t c).reg).last := by
      rw [hreg, hk]; exact min_eq_left (hsc (decode (R.lt t c).reg).last (by simp [Reg.toList]))
    rw [hlast'] at hl ⊢
    obtain ⟨c', hc', hp, hpa⟩ := h.tree.2.2.2.1 c (Or.inr h3) hl
    obtain ⟨k1, k2, k3⟩ := hkeep c' hc'
    exact ⟨c', k1, k2.trans hp, by rw [k3]; exact hpa⟩
  have hM2 := h.recd.2 c c hmem hs4 hm0 rfl hlh (Or.inr hmem) htk
  have hnew := TC.ds_decideDfs_new (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz hk2
  have hfwd := TC.ta_fwd rfl hk2
  generalize hdd : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz = d
    at hreg hlp hk2 hM2 hnew hfwd
  have ek := congrArg Reg.dkind hM2
  have ep := congrArg Reg.dport hM2
  have en := congrArg Reg.dnew hM2
  simp only [withDec] at ek ep en
  have hk2' : (decode (R.lt t c).reg).dkind = 2 := ek.trans hk2
  have hDfs : TC.DfsRec R t c := ⟨hmem, hs4, hm0, Or.inr (Or.inl hk2')⟩
  have hnA : ¬ TC.Acked R t c := TC.ta_notAcked R t c c rfl hlh (Or.inr hmem) htk
  have hcard := (h.count c hDfs).2 hnA
  have hall := TC.ta_allDec R t c _ hmem hs4 hcard hlen
  obtain ⟨y, hy, hy'⟩ := hnew
  rcases hy' with hy0 | ⟨v, hv, hv2, hvl⟩
  · -- no unsettled member: the target is the root's home, which is visited
    exfalso
    obtain ⟨a, -, hdn, hor⟩ := h.mode.2.2.1 c hmem hm0 hs4 (Or.inl hk2')
    have hla : R.lab a = 0 := by
      have := hdn hk2'
      rw [en, hy, hy0] at this
      omega
    obtain ⟨hr1a, -⟩ := h.root a hla
    have hhome : home a = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport := by
      rcases hor with ⟨-, hh⟩ | ⟨-, h2a, -⟩
      · exact hh
      · omega
    have hvis := h.homes.2.1 a (Or.inl hr1a)
    obtain ⟨m, hm, hjob, hres, hport⟩ := hfwd
    obtain ⟨jm, hjmM, hjmpos, rfl⟩ := TC.ta_member_at R t c m hm
    have hjms4 := (hall jm hjmM).2
    obtain ⟨gm, gh⟩ := h.grp.1 c jm hmem hs4 hm0 (Or.inr (Or.inl hk2')) hnA hjmM hjmpos
    have hag := h.sync.1 c jm (Or.inr h3) hs4 hjmM hjms4
    simp only [decRec, List.cons.injEq] at hag
    have hnAm : ¬ TC.Acked R t jm := TC.ta_notAcked R t jm c hjmpos.symm (by rw [gh, ← hlh])
      (Or.inr hmem) (by rw [← hag.2.2.2.1]; exact htk)
    have hpr := (h.probe jm c hjmM gm (Or.inr ⟨hjms4, hnAm⟩) hjob (by rw [gh, ← hlh])).1
    have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
      rw [← TC.resolve_perm (TC.ta_perm_all R t c hmem (fun j hj => (hall j hj).1))
        (TC.ta_anch R h c)]
      exact hres
    have hnv := hpr hres'
    obtain ⟨o', ho', -, hh⟩ := h.mode.1 c hmem hm0
    have hoc : o' = c := R.hlab (ho'.trans hlh.symm)
    rw [hoc] at hh
    have homeC : home c = R.pos t c := by simpa [TC.baseOf, hs4] using hh
    rw [homeC] at hnv
    have e1 : (decode (R.lt t c).reg).dport = (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).getD
          ((decode (R.lt t jm).reg).job - 1) 0 := by
      rw [ep, hport]
      try rfl
    exact hnv (by rw [← e1, ← hhome]; exact hvis)
  · -- the designee `j`
    obtain ⟨j, hjm, hjpos, rfl⟩ := TC.ta_member_at R t c v hv
    have hj2 : (R.lt t j).mem.data.val = 2 := hv2
    have hjs4 := (hall j hjm).2
    have hag := h.sync.1 c j (Or.inr h3) hs4 hjm hjs4
    simp only [decRec, List.cons.injEq] at hag
    obtain ⟨a1, a2, a3, -⟩ := hag
    have hlj : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
    have hjD : TC.DesigF R t j := ⟨hjm, hjs4, by rw [← a1]; exact hk2',
      by rw [← a3, en, hy, ← hvl, hlj]⟩
    obtain ⟨m1, m2, -, -⟩ := h.recd.1 j hjD
    have hhead : (decode (R.lt t j).reg).head = (decode (R.lt t c).reg).head :=
      (h.group.2.1 j c hjm hmem hjs4 hs4).2.2.1
    obtain ⟨k1, k2, k3⟩ := hkeep j (Or.inr (Or.inr hjD))
    obtain ⟨hq, -⟩ := h.port j c (Or.inr (Or.inr hjD)) (by rw [m1]; omega)
      (by rw [m1, hhead, ← hlh])
    have hpD : d.port < D := by rw [← ep, a2, ← m2]; exact hq
    refine ⟨j, k1, by rw [k2, m1, hhead, ← hlh], ?_⟩
    rw [k3, m2, ← a2, ep, hreg, hlp]
    exact (min_eq_left (by omega)).symm

set_option maxHeartbeats 1000000 in
/-- The proof of `TC.tree_last`. -/
theorem TC.ta_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hkeep : ∀ c, TC.TreeAg R t c → TC.TreeAg R (t + 1) c ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt) (c : Fin k)
    (h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3)
    (hl : 0 < (decode (R.lt (t + 1) c).reg).last) : ∃ c', TC.TreeAg R (t + 1) c' ∧
        (decode (R.lt (t + 1) c').reg).par = R.lab c + 1 ∧
        (decode (R.lt (t + 1) c').reg).pAt + 1 = (decode (R.lt (t + 1) c).reg).last := by
  obtain ⟨hkk, hne, hb3, hb4⟩ := h.basic
  have hI4 := h.tree.2.2.2.1
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  have hlastmin : min (decode (R.lt t c).reg).last (k + D + 8) = (decode (R.lt t c).reg).last :=
    min_eq_left (hsc _ (by simp [Reg.toList]))
  have hold : ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
      (decode (R.lt (t + 1) c).reg).last = (decode (R.lt t c).reg).last → ∃ c',
        TC.TreeAg R (t + 1) c' ∧ (decode (R.lt (t + 1) c').reg).par = R.lab c + 1 ∧
        (decode (R.lt (t + 1) c').reg).pAt + 1 = (decode (R.lt (t + 1) c).reg).last := by
    intro h13t heq
    rw [heq] at hl ⊢
    obtain ⟨c', hc', hp, hpa⟩ := hI4 c h13t hl
    obtain ⟨k1, k2, k3⟩ := hkeep c' hc'
    exact ⟨c', k1, k2.trans hp, by rw [k3]; exact hpa⟩
  by_cases ha : c ∈ R.act t
  swap
  · obtain ⟨-, hlt⟩ := R.hidle t c ha
    exact hold (by rw [← hlt]; exact h13) (by rw [hlt])
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨-, -, -, -, e_last, -⟩ := TC.tk_fin hdec
  have eV : viewOf (R.lt t c) = ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩ := by
    simp [viewOf, ARun.label_eq R t c]
  have hkeepL : out.reg.last = (decode (R.lt t c).reg).last →
      (decode (R.lt (t + 1) c).reg).last = (decode (R.lt t c).reg).last := fun he => by
    rw [e_last, he, hlastmin]
  by_cases hr1 : (R.lt t c).mem.data.val = 1
  · have hstep : stepSettled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 1 from hr1]
    have hS := TC.ta_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hS
    rcases hS with he | hA
    · exact hold (Or.inl hr1) (hkeepL (by rw [he, eV]))
    · rw [e_last]
      exact TC.ta_ackS R h hkeep c hr1 out hA
  have hm : (R.lt t c).mem.data.val = 2 ∨ (R.lt t c).mem.data.val = 3 := by
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    omega
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]
    rcases hm with h2 | h3
    · simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t c)).role = 3 from h3]
  rcases hm with h2 | h3
  · -- an unsettled agent becomes an owner only by settling as the forward designee
    exfalso
    have hM := TC.tk_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep, eV] at hM
    unfold TC.TsM at hM
    dsimp only at hM
    have hr' : (R.lt (t + 1) c).mem.data.val = out.role := hrol
    have hbad : out.role = 2 → False := fun e => by
      rw [← hr'] at e
      rcases h13 with h | h <;> rw [h] at e <;> simp at e
    rcases hM with ⟨hro, -⟩ | hk | ⟨hk, hs4, hdn⟩ | ⟨-, hro, -⟩ | ⟨-, hro, -⟩ | ⟨-, -, hro, -⟩ |
      ⟨hro3, -⟩
    · exact hbad (hro.trans h2)
    · exact hbad (by rw [hk]; exact h2)
    · rw [hk] at e_last
      have hmem : IsMember R t c := Or.inl h2
      have hk2 : (decode (R.lt t c).reg).dkind = 2 := by
        rcases hb3 c hmem hs4 hdn with hk | hk | hk
        · exact hk
        all_goals (have := hb4 c hmem hs4 hdn (by omega); omega)
      have hD : TC.DesigF R t c := ⟨hmem, hs4, hk2, hdn⟩
      have hl0 := (h.recd.1 c hD).2.2.2
      rw [e_last] at hl
      simp [homeOnly, clearDec, clearScout, hl0] at hl
    · exact hbad (hro.trans h2)
    · exact hbad (hro.trans h2)
    · exact hbad (hro.trans h2)
    · have e3 : (R.lt t c).mem.data.val = 3 := hro3
      rw [h2] at e3; exact absurd e3 (by decide)
  · have hM := TC.ta_member (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hM
    rcases hM with he | h0 | ⟨hs4, hm0, hlh, -, hlen, htk, hreg⟩
    · exact hold (Or.inr h3) (hkeepL (by rw [he, eV]))
    · rw [e_last, h0] at hl; simp at hl
    · rw [eV] at hlh
      dsimp only at hlh
      rw [e_last]
      exact TC.ta_ackH R h hkeep c h3 out hs4 hm0 hlh hlen htk hreg (by rw [e_last] at hl; exact hl)

/-- **I4 after one round**: an owner at `t + 1` with a last child record has that child among the
tree agents at `t + 1` (premise `hkeep`: the facts of `TC.tree_keep`). -/
theorem TC.tree_last {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hkeep : ∀ c, TC.TreeAg R t c → TC.TreeAg R (t + 1) c ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt) :
    ∀ c, ((R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3) →
      0 < (decode (R.lt (t + 1) c).reg).last → ∃ c', TC.TreeAg R (t + 1) c' ∧
        (decode (R.lt (t + 1) c').reg).par = R.lab c + 1 ∧
        (decode (R.lt (t + 1) c').reg).pAt + 1 = (decode (R.lt (t + 1) c).reg).last := by
  have _ := hroot; have _ := hinit; have _ := ht
  intro c h13 hl
  exact TC.ta_core R h hkeep c h13 hl

/-- **M2 after one round**: before the acknowledgement, the record of a member in stage `DEC` is the
decision the owner of its head computes from the members at its node. -/
theorem TC.rec_m2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ i o, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 4 →
      (decode (R.lt (t + 1) i).reg).mode = 0 → R.pos (t + 1) o = R.pos (t + 1) i →
      R.lab o = (decode (R.lt (t + 1) i).reg).head →
      ((R.lt (t + 1) o).mem.data.val = 1 ∨ IsMember R (t + 1) o) →
      (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) i).reg).dtgt →
      decode (R.lt (t + 1) i).reg = withDec (decode (R.lt (t + 1) i).reg)
        (decideDfs (R.G.degree (R.pos (t + 1) i)) (sh_revOf (R.G.rev (R.pos (t + 1) i)))
          (viewOf (R.lt (t + 1) o)) (TC.msAt R (t + 1) i) (decode (R.lt (t + 1) i).reg).gsz) :=
  TC.rec_m2_core R hroot hinit ht h

/-- **The group at an open DFS-mode decision after one round** (clause 18, ruling 14 Dec 19:44):
`TC.GrpNode` holds at round `t + 1`.  A new unacknowledged record is decided by a stage-`3` member
when all `gsz` members at the node are in stages `3`/`4` (`TC.GroupOk`, `TC.DecCountOk`), or by a
vacating owner from its `grp`; kind `6` is checked separately (it never executes). -/
theorem TC.grp_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.GrpNode R (t + 1) :=
  TC.grp_succ_core R hroot hinit ht h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
