module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopClosedInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck

@[expose] public section

/-!
# Runs of `rootedRule`: DFS barriers, dfsBarrier_ptr_le (hub task 3607 split)

At a *DFS barrier* (a barrier, `Run/Barrier.lean`, with a member in mode `0`; `DfsBarrier` of
`Run/DfsMacro.lean`, spelled out here so that this file does not import it) after the start
phase, every pointer is at most `k + 1`: the entries of `probeOrder` before an owner's `ptr` lead to distinct (`PortGraph.nbr_inj`) visited nodes, and there are at most `k` homes.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2, 4, 5, Thm 2 p. 19, for `rootedRule` | `dfsBarrier_ptr_le` | PROVED here (uses `CL.inv_all` (#3752), `TC.cert_succ` (#3722) and `macroInv_run` (#3456), all sorry-free at the 21 Dec build) |
| (helper) one step on `ptr`: kept, reset to `0`, or an owner's acknowledgement of `decideDfs` | `DP.walk_ptr`, `DP.exec_ptr`, `DP.settled_ptr`, `DP.member_ptr`, `DP.dd_ptr` | PROVED |
| (helper) distinct probe-order entries lead to distinct nodes (`PortGraph.nbr_inj`) | `DP.tgt_ne` | PROVED |
| (helper) an owner with `ptr ≤ len` has `ptr ≤ k` (closed-DFS invariant `CL.Inv`, homes of `TC.Cert`) | `DP.ptr_le_k` | PROVED |
| (helper) an acknowledgement keeps `ptr ≤ k + 1`; the output of a travelling owner's acknowledgement | `DP.ack_le`, `DP.travel_ack`, `DP.oreg_head`, `DP.oreg_mode` | PROVED |
| (helper) `ptr ≤ k + 1` on every round after the start phase | `DP.ptr_run` | PROVED |

Proof.  `ptr` is written only by the start phase (`0`), a designated forward member (`0`) and an
owner acknowledging `decideDfs` (`DP.dd_ptr`): `ptr := 1` (loop found), `ptr := ptr + G < len`
(batch) or `ptr := job` of a member whose probe was unresolved (forward); by `TC.JobsExact` that job
is at most the length of the owner's probe order.  In the last two cases, at the next round
(`CL.inv_all`) every probe-order entry of the owner below `ptr` leads to a visited node or to the
home of a designated forward member; these are homes of distinct tree agents (`TC.HomesOk`), and
distinct entries lead to distinct nodes (`PortGraph.nbr_inj`), so `ptr ≤ k` (`DP.ptr_le_k`).  So
`ptr ≤ k + 1` holds on every round after the start phase (`DP.ptr_run`), in particular at a DFS
barrier.  The hypotheses of `CL.inv_all` come from `macroInv_run`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## One step on the pointer -/

theorem DP.fin_ptr {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.ptr = min r.ptr (k + D + 8) ∧ r'.loop0 = min r.loop0 (k + D + 8) ∧
      r'.mode = min r.mode (k + D + 8) := by
  subst h
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem DP.setS_ptr (r : Reg) (i q : ℕ) : (setS r i q).ptr = r.ptr := by
  unfold setS; split <;> rfl

theorem DP.walk_ptr (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.ptr = me.r.ptr := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, DP.setS_ptr]

theorem DP.exec_ptr (me : View) : (execute me).reg.ptr = me.r.ptr := by
  unfold execute
  simp only []
  split_ifs <;> rfl

theorem DP.order_congr (deg : ℕ) (revN : ℕ → ℕ) {r s : Reg} (h1 : r.loop0 = s.loop0)
    (h2 : r.par = s.par) (h3 : r.pPort = s.pPort) :
    probeOrder deg revN r = probeOrder deg revN s := by
  unfold probeOrder
  rw [h1, h2, h3]

set_option maxHeartbeats 1000000 in
/-- The pointer an owner writes by `decideDfs`: kept, `1` (loop found), a batch below the length of
the probe order, or the job of a member (forward); in the last two cases the fields read by
`probeOrder` are kept. -/
theorem DP.dd_ptr (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.ptr = o.r.ptr ∨ (decideDfs deg revN o ms G).oreg.ptr = 1 ∨
      ((decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 ∧
        (decideDfs deg revN o ms G).oreg.par = o.r.par ∧
        (decideDfs deg revN o ms G).oreg.pPort = o.r.pPort ∧
        ((decideDfs deg revN o ms G).oreg.ptr < (probeOrder deg revN o.r).length ∨
          ∃ m ∈ ms, 0 < m.r.job ∧ (decideDfs deg revN o ms G).oreg.ptr = m.r.job)) := by
  generalize hd : decideDfs deg revN o ms G = d
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d
    right; left
    split <;> rfl
  · split at hd
    · split at hd
      · split at hd <;> subst d <;> left <;> rfl
      · rename_i hlen
        subst d
        right; right
        exact ⟨rfl, rfl, rfl, Or.inl (by show o.r.ptr + G < (probeOrder deg revN o.r).length; omega)⟩
    · rename_i i0 rest hunv
      subst d
      right; right
      refine ⟨rfl, rfl, rfl, Or.inr ?_⟩
      have hm : rest.foldl min i0 ∈ i0 :: rest := by
        rcases TC.foldl_min_mem rest i0 with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      rw [← hunv] at hm
      obtain ⟨⟨j, target⟩, ht, hji⟩ := List.mem_map.mp hm
      obtain ⟨ht, -⟩ := List.mem_filter.mp ht
      obtain ⟨m, hms, heq⟩ := List.mem_filterMap.mp ht
      split at heq
      · rename_i hjob
        cases heq
        refine ⟨m, hms, hjob, ?_⟩
        simp only at hji
        show rest.foldl min i0 + 1 = m.r.job
        omega
      · contradiction

/-- The output of an owner's acknowledgement: no move, the owner fields of the decision, and the
owner stays settled or becomes a helper in stage `DEC`, DFS mode, with its own label as head. -/
def DP.AckOut (me : View) (d : Dec) (out : Out) : Prop :=
  out.move = none ∧ out.reg.ptr = d.oreg.ptr ∧ out.reg.loop0 = d.oreg.loop0 ∧
    out.reg.par = d.oreg.par ∧ out.reg.pPort = d.oreg.pPort ∧
    (out.role = 1 ∨ (out.role = 3 ∧ out.reg.stage = 4 ∧ out.reg.mode = 0 ∧ out.reg.head = me.lab))

theorem DP.settled_ptr (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).reg.ptr = me.r.ptr ∨
      ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
        ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
          (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
        me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
        DP.AckOut me (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz)
          (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · left; rfl

theorem DP.member_ptr (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).reg.ptr = me.r.ptr ∨ (stepMember deg revN me os).reg.ptr = 0 ∨
      (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧ me.role = 3 ∧
        (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
        me.r.tick ≠ me.r.dtgt ∧
        stepMember deg revN me os =
          ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inl (DP.walk_ptr deg revN me os)
  by_cases h0 : me.r.mode = 0
  · simp only [stepMember, h2, h0, beq_self_eq_true, ite_true, beq_iff_eq, ite_false]
    split
    all_goals (try split_ifs)
    all_goals first
      | exact Or.inl rfl
      | exact Or.inl (DP.exec_ptr _)
      | exact Or.inr (Or.inl rfl)
      | (left; simp [push, DP.setS_ptr]; done)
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
        | exact Or.inl (DP.exec_ptr _)

theorem DP.oreg_head (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.head = o.r.head := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DP.oreg_mode (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DP.travel_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (ms : List View) (G : ℕ)
    (hr3 : me.role = 3) (hs4 : me.r.stage = 4) (hm0 : me.r.mode = 0) (hlh : me.lab = me.r.head) :
    DP.AckOut me (decideDfs deg revN me ms G) ⟨me.role, (decideDfs deg revN me ms G).oreg, none⟩ := by
  have h1 := TC.bs_decideDfs_oreg_stage deg revN me ms G
  have h2 := DP.oreg_mode deg revN me ms G
  have h3 := DP.oreg_head deg revN me ms G
  generalize decideDfs deg revN me ms G = d at h1 h2 h3 ⊢
  exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hr3, h1.trans hs4, h2.trans hm0, h3.trans hlh.symm⟩⟩

theorem DP.step_eq1 {deg : ℕ} {revN : ℕ → ℕ} {me : View} {os : List View} (h : me.role = 1) :
    step deg revN me os = stepSettled deg revN me os := by
  unfold step; rw [h]; rfl

theorem DP.step_eq23 {deg : ℕ} {revN : ℕ → ℕ} {me : View} {os : List View}
    (h : me.role = 2 ∨ me.role = 3) : step deg revN me os = stepMember deg revN me os := by
  unfold step; rcases h with h | h <;> rw [h] <;> rfl

/-! ## Counting the probed entries -/

theorem DP.mem_order_lt {deg : ℕ} {revN : ℕ → ℕ} {r : Reg} {p : ℕ}
    (h : p ∈ probeOrder deg revN r) : p < deg := by
  unfold probeOrder at h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

/-- Distinct entries of the probe order lead to distinct nodes (`PortGraph.nbr_inj`). -/
theorem DP.tgt_ne {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (x : Fin n) (r : Reg) {a b : ℕ}
    (ha : a < (probeOrder (G.degree x) (sh_revOf (G.rev x)) r).length)
    (hb : b < (probeOrder (G.degree x) (sh_revOf (G.rev x)) r).length) (hab : a ≠ b) :
    CL.tgt G x r a ≠ CL.tgt G x r b := by
  have hnd := TC.probeOrder_nodup (G.degree x) (sh_revOf (G.rev x)) r
  have hmem : ∀ c, c < (probeOrder (G.degree x) (sh_revOf (G.rev x)) r).length →
      (probeOrder (G.degree x) (sh_revOf (G.rev x)) r).getD c 0 ∈
        probeOrder (G.degree x) (sh_revOf (G.rev x)) r := by
    intro c hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    exact List.getElem_mem hc
  have key : ∀ q (hq : q < G.degree x),
      TC.mvP G x q = G.nbr x ⟨q, lt_of_lt_of_le hq (G.degree_le x)⟩ := by
    intro q hq
    have hd : q < D := lt_of_lt_of_le hq (G.degree_le x)
    simp only [TC.mvP, toAct, dite_eq_left hd, stepTo]
  have hpa := DP.mem_order_lt (hmem a ha)
  have hpb := DP.mem_order_lt (hmem b hb)
  have hne : (probeOrder (G.degree x) (sh_revOf (G.rev x)) r).getD a 0 ≠
      (probeOrder (G.degree x) (sh_revOf (G.rev x)) r).getD b 0 :=
    fun h => hab (TC.getD_inj hnd ha hb h)
  unfold CL.tgt
  rw [key _ hpa, key _ hpb]
  exact G.nbr_inj x _ _ hpa hpb (fun h => hne (congrArg Fin.val h))

/-- An owner whose pointer is within its probe order has `ptr ≤ k`: the entries below `ptr` lead
to the homes of distinct tree agents. -/
theorem DP.ptr_le_k {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc)
    (hi : CL.Inv R t home) (c : Fin k)
    (h13 : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3)
    (hle : (decode (R.lt t c).reg).ptr ≤ (probeOrder (R.G.degree (home c))
      (sh_revOf (R.G.rev (home c))) (decode (R.lt t c).reg)).length) :
    (decode (R.lt t c).reg).ptr ≤ k := by
  have hag : ∀ idx : Fin (decode (R.lt t c).reg).ptr, ∃ a, TC.TreeAg R t a ∧
      home a = CL.tgt R.G (home c) (decode (R.lt t c).reg) idx.val := by
    intro idx
    rcases hi.ptr c h13 idx.val idx.isLt (lt_of_lt_of_le idx.isLt hle) with hv | ⟨⟨d, hd, hh⟩, -⟩
    · obtain ⟨a, ha, hh⟩ := hc.homes.2.2.1 _ hv
      exact ⟨a, ha.elim Or.inl (fun h => Or.inr (Or.inl h)), hh⟩
    · exact ⟨d, Or.inr (Or.inr hd), hh⟩
  choose f hf using hag
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
    apply DP.tgt_ne R.G (home c) (decode (R.lt t c).reg) (lt_of_lt_of_le x.isLt hle)
      (lt_of_lt_of_le y.isLt hle) hv
    rw [← (hf x).2, ← (hf y).2, hxy]
  simpa using Fintype.card_le_of_injective f hinj

/-- An owner's acknowledgement keeps `ptr ≤ k + 1`, given that the jobs of the members it reads
are within its probe order. -/
theorem DP.ack_le {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    (hCL : ∃ home disc, TC.Cert R (u + 1) home disc ∧ CL.Inv R (u + 1) home)
    (c : Fin k) (hkk : (decode (R.lt u c).reg).kk = k)
    (out : Out) (hreg : decode (R.lt (u + 1) c).reg = finish D k out.reg)
    (hrole : (R.lt (u + 1) c).mem.data.val = out.role)
    (hpos : R.pos (u + 1) c = stepTo R.G (R.pos u c) (toAct D out.move))
    (ms : List View) (G : ℕ)
    (hA : DP.AckOut (viewOf (R.lt u c)) (decideDfs (R.G.degree (R.pos u c))
      (sh_revOf (R.G.rev (R.pos u c))) (viewOf (R.lt u c)) ms G) out)
    (hjob : ∀ m ∈ ms, 0 < m.r.job → m.r.job ≤ (probeOrder (R.G.degree (R.pos u c))
      (sh_revOf (R.G.rev (R.pos u c))) (decode (R.lt u c).reg)).length)
    (hih : (decode (R.lt u c).reg).ptr ≤ k + 1) :
    (decode (R.lt (u + 1) c).reg).ptr ≤ k + 1 := by
  obtain ⟨hmv, hp, hl0, hpar, hpp, hro⟩ := hA
  have hsc : ∀ x ∈ (decode (R.lt u c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R u c
    rw [hkk] at this
    exact this
  have hvr : (viewOf (R.lt u c)).r = decode (R.lt u c).reg := rfl
  obtain ⟨fp, fl, fm⟩ := DP.fin_ptr hreg
  have hpt : (decode (R.lt (u + 1) c).reg).ptr ≤ out.reg.ptr := by
    rw [fp]; exact min_le_left _ _
  rcases DP.dd_ptr (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
      (viewOf (R.lt u c)) ms G with e | e | ⟨el, epar, epp, hcase⟩
  · rw [hvr] at e
    have := hp.trans e
    omega
  · have := hp.trans e
    omega
  · rw [hvr] at el epar epp hcase
    have hlen : out.reg.ptr ≤ (probeOrder (R.G.degree (R.pos u c))
        (sh_revOf (R.G.rev (R.pos u c))) (decode (R.lt u c).reg)).length := by
      rw [hp]
      rcases hcase with h | ⟨m, hm, hj, he⟩
      · exact le_of_lt h
      · rw [he]; exact hjob m hm hj
    obtain ⟨home, disc, hc, hi⟩ := hCL
    have hpos' : R.pos (u + 1) c = R.pos u c := by rw [hpos, hmv]; rfl
    obtain ⟨tpar, -, tpp, -, -, thead, tst, -, -, -⟩ := TC.tk_fin hreg
    have e1 : (decode (R.lt (u + 1) c).reg).loop0 = (decode (R.lt u c).reg).loop0 := by
      rw [fl, hl0, el]
      exact min_eq_left (hsc _ (by simp [Reg.toList]))
    have e2 : (decode (R.lt (u + 1) c).reg).par = (decode (R.lt u c).reg).par := by
      rw [tpar, hpar, epar]
      exact min_eq_left (hsc _ (by simp [Reg.toList]))
    have e3 : (decode (R.lt (u + 1) c).reg).pPort = (decode (R.lt u c).reg).pPort := by
      rw [tpp, hpp, epp]
      exact min_eq_left (hsc _ (by simp [Reg.toList]))
    have hlab : (viewOf (R.lt u c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R u c]
    have hhome : home c = R.pos u c := by
      rcases hro with h1 | ⟨h3, hs4, hm0, hhd⟩
      · rw [← hpos']
        exact (hc.tree.1 c (by rw [hrole, h1])).symm
      · have hmem : IsMember R (u + 1) c := Or.inr (by rw [hrole, h3])
        have hm' : (decode (R.lt (u + 1) c).reg).mode = 0 := by rw [fm, hm0]; simp
        obtain ⟨o, hlo, -, hho⟩ := hc.mode.1 c hmem hm'
        have hhead : (decode (R.lt (u + 1) c).reg).head = R.lab c := by
          rw [thead, hhd, hlab]
          have := R.hlabk c
          omega
        have hoc : o = c := R.hlab (hlo.trans hhead)
        rw [hoc] at hho
        have hst : (decode (R.lt (u + 1) c).reg).stage = 4 := by
          rw [tst, hs4]
          omega
        rw [hho, ← hpos']
        unfold TC.baseOf
        rw [ite_eq_right (by omega)]
    have hord : probeOrder (R.G.degree (home c)) (sh_revOf (R.G.rev (home c)))
        (decode (R.lt (u + 1) c).reg) = probeOrder (R.G.degree (R.pos u c))
          (sh_revOf (R.G.rev (R.pos u c))) (decode (R.lt u c).reg) := by
      rw [hhome]
      exact DP.order_congr _ _ e1 e2 e3
    have h13 : (R.lt (u + 1) c).mem.data.val = 1 ∨ (R.lt (u + 1) c).mem.data.val = 3 := by
      rcases hro with h | h
      · left; rw [hrole, h]
      · right; rw [hrole, h.1]
    have := DP.ptr_le_k R hc hi c h13 (by rw [hord]; omega)
    omega

/-! ## The run -/

/-- **`ptr ≤ k + 1` on every round** after the start phase. -/
theorem DP.ptr_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ u, t0 ≤ u → ∀ c, (decode (R.lt u c).reg).ptr ≤ k + 1 := by
  classical
  have hmac := macroInv_run R hroot hinit
  have hbasic := basic_run R hinit
  have hCL : ∀ u, t0 ≤ u → ∃ home disc, TC.Cert R u home disc ∧ CL.Inv R u home :=
    fun u hu => CL.inv_all R hroot hinit hbasic (fun v hv => (hmac v hv).2.2.1)
      (fun v hv => ⟨(hmac v hv).2.2.2.1, (hmac v hv).2.2.2.2.1⟩) hu
      (fun s h1 _ j hj h4 => ⟨(hmac s h1).2.2.2.2.2.1 j hj h4, (hmac s h1).2.2.2.2.2.2 j hj h4⟩)
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro c
    have e : (decode (R.lt t0 c).reg).ptr = (viewOf (R.lt t0 c)).r.ptr := rfl
    rw [e, hinit.2 c]
    split_ifs <;> simp
  | succ u hu ih =>
    intro c
    by_cases ha : c ∈ R.act u
    swap
    · rw [(R.hidle u c ha).2]; exact ih c
    obtain ⟨hkk, h1, h3⟩ := hbasic u hu c
    obtain ⟨out, hout, hreg, hrole, hpos⟩ := TC.tk_bridge R u c ha hkk (by omega)
    obtain ⟨home, disc, hc, -⟩ := hCL u hu
    have hCL1 := hCL (u + 1) (by omega)
    obtain ⟨fp, -, -⟩ := DP.fin_ptr hreg
    have hpt : (decode (R.lt (u + 1) c).reg).ptr ≤ out.reg.ptr := by
      rw [fp]; exact min_le_left _ _
    have hih := ih c
    have hrv : (viewOf (R.lt u c)).role = (R.lt u c).mem.data.val := rfl
    have hvr : (viewOf (R.lt u c)).r = decode (R.lt u c).reg := rfl
    have hlab : (viewOf (R.lt u c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R u c]
    by_cases hr1 : (R.lt u c).mem.data.val = 1
    · rw [DP.step_eq1 (by rw [hrv, hr1])] at hout
      rcases DP.settled_ptr (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
          (viewOf (R.lt u c)) (sh_osOf (coLights (R.pos u) (R.lt u) c)) with
        hp | ⟨g0, hg0, hdecs, htick, hg0st, hA⟩
      · rw [hout, hvr] at hp
        omega
      · rw [hout] at hA
        refine DP.ack_le R hCL1 c hkk out hreg hrole hpos _ _ hA ?_ hih
        intro m hm hj
        have hg0mem := List.mem_of_mem_head? hg0
        rw [List.mem_filter] at hg0mem
        obtain ⟨g, -, hgpos, rfl⟩ := TC.tk_os_mem R u c g0 hg0mem.1
        have hq := hg0mem.2
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        have hvg : (viewOf (R.lt u g)).r = decode (R.lt u g).reg := rfl
        rw [hvg] at hdecs
        have hgM : IsMember R u g := (TC.isMem_viewOf _).mp hq.1.1
        have hgs4 : (decode (R.lt u g).reg).stage = 4 := hg0st
        have hgm0 : (decode (R.lt u g).reg).mode = 0 := hq.1.2
        have hghead : (decode (R.lt u g).reg).head = R.lab c := by rw [← hlab, ← hq.2]; rfl
        have htk : (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt := htick
        have hnackg : ¬ TC.Acked R u g :=
          TC.ta_notAcked R u g c hgpos.symm hghead.symm (Or.inl hr1) htk
        have hcount : (Finset.univ.filter (fun j => IsMember R u j)).card =
            (decode (R.lt u g).reg).gsz := by
          rcases (hc.deck g hgM hgs4).1 hgm0 with k1 | k1 | k1 | k1
          · exact (hc.count g ⟨hgM, hgs4, hgm0, Or.inl k1⟩).2 hnackg
          · exact (hc.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inl k1)⟩).2 hnackg
          · exact (hc.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inr k1)⟩).2 hnackg
          · exact hc.grp.2 g hgM hgs4 hgm0 k1 hnackg
        have hS : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos u a = R.pos u c ∧
            ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt u c)).lab &&
              v.r.stage == 4) (viewOf (R.lt u a))) = true)).card = (decode (R.lt u g).reg).gsz := by
          rw [← hdecs, List.filter_filter, os_filter_length, TC.coLights_filter, Multiset.card_map,
            Finset.card_val]
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro a _
          simp only [Bool.and_eq_true]
          exact and_congr_right fun _ => and_congr_right fun _ => and_comm
        have hsub : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos u a = R.pos u c ∧
            ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt u c)).lab &&
              v.r.stage == 4) (viewOf (R.lt u a))) = true)) ⊆
            Finset.univ.filter (fun a => IsMember R u a) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
          exact (TC.isMem_viewOf _).mp ha.2.2.1.1.1
        have hfeq := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcount])
        obtain ⟨a, -, hapos, rfl⟩ := TC.tk_os_mem R u c m (List.mem_filter.mp hm).1
        have hma := (List.mem_filter.mp hm).2
        simp only [Bool.and_eq_true, beq_iff_eq] at hma
        have haM : IsMember R u a := (TC.isMem_viewOf _).mp hma.1.1
        have ham0 : (decode (R.lt u a).reg).mode = 0 := hma.1.2
        have hahead : (decode (R.lt u a).reg).head = R.lab c := by rw [← hlab, ← hma.2]; rfl
        have has4 : (decode (R.lt u a).reg).stage = 4 := by
          have hmA : a ∈ Finset.univ.filter (fun a => IsMember R u a) := by simpa using haM
          rw [← hfeq] at hmA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            beq_iff_eq] at hmA
          exact hmA.2.2.2
        have hdt : (decode (R.lt u a).reg).dtgt = (decode (R.lt u g).reg).dtgt := by
          have he := congrArg (fun l => l.getD 3 0) (hc.sync.1 a g haM has4 hgM hgs4)
          simp only [decRec] at he
          simpa using he
        have hnack : ¬ TC.Acked R u a := fun hA' =>
          htk ((hA' c hapos.symm hahead.symm (Or.inl hr1)).trans hdt)
        have hhome : R.pos u c = home c := hc.tree.1 c hr1
        obtain ⟨hx1, hx2⟩ :=
          hc.jobx a c haM ham0 (Or.inr (Or.inr (Or.inr ⟨has4, hnack⟩))) hahead.symm
        rw [← hhome] at hx1 hx2
        have hj' : 0 < (decode (R.lt u a).reg).job := hj
        show (decode (R.lt u a).reg).job ≤ _
        by_cases hlt : (decode (R.lt u c).reg).ptr +
            (Finset.univ.filter (fun j => IsMember R u j ∧ R.lab j < R.lab a)).card <
            (probeOrder (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
              (decode (R.lt u c).reg)).length
        · have := hx1 hlt
          omega
        · have := hx2 (by omega)
          omega
    · have hr23 : (R.lt u c).mem.data.val = 2 ∨ (R.lt u c).mem.data.val = 3 := by omega
      rw [DP.step_eq23 (by rw [hrv]; exact hr23)] at hout
      rcases DP.member_ptr (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
          (viewOf (R.lt u c)) (sh_osOf (coLights (R.pos u) (R.lt u) c)) with
        hp | hp | ⟨hs4, hm0, hlh, hr3, hlen, htk, heq⟩
      · rw [hout, hvr] at hp
        omega
      · rw [hout] at hp
        omega
      · rw [hout] at heq
        subst heq
        have hA := DP.travel_ack (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
          (viewOf (R.lt u c))
          ((viewOf (R.lt u c) :: sh_osOf (coLights (R.pos u) (R.lt u) c)).filter isMem)
          (viewOf (R.lt u c)).r.gsz hr3 hs4 hm0 hlh
        refine DP.ack_le R hCL1 c hkk _ hreg hrole hpos _ _ hA ?_ hih
        intro m hm hj
        have hmem : IsMember R u c := hr23
        have hs4' : (decode (R.lt u c).reg).stage = 4 := hs4
        have hm0' : (decode (R.lt u c).reg).mode = 0 := hm0
        have hlh' : R.lab c = (decode (R.lt u c).reg).head := by rw [← hlab]; exact hlh
        have htk' : (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt := htk
        have hnackc : ¬ TC.Acked R u c := TC.ta_notAcked R u c c rfl hlh' (Or.inr hmem) htk'
        have hcount : (Finset.univ.filter (fun j => IsMember R u j)).card =
            (decode (R.lt u c).reg).gsz := by
          rcases (hc.deck c hmem hs4').1 hm0' with k1 | k1 | k1 | k1
          · exact (hc.count c ⟨hmem, hs4', hm0', Or.inl k1⟩).2 hnackc
          · exact (hc.count c ⟨hmem, hs4', hm0', Or.inr (Or.inl k1)⟩).2 hnackc
          · exact (hc.count c ⟨hmem, hs4', hm0', Or.inr (Or.inr k1)⟩).2 hnackc
          · exact hc.grp.2 c hmem hs4' hm0' k1 hnackc
        have hall := TC.ta_allDec R u c _ hmem hs4' hcount hlen
        obtain ⟨a, haM, hapos, rfl⟩ := TC.ta_member_at R u c m hm
        obtain ⟨-, has4⟩ := hall a haM
        have hgo := hc.group.2.1 a c haM hmem has4 hs4'
        have ham0 : (decode (R.lt u a).reg).mode = 0 := hgo.2.1.trans hm0'
        have hahead : (decode (R.lt u a).reg).head = R.lab c := hgo.2.2.1.trans hlh'.symm
        have hdt : (decode (R.lt u a).reg).dtgt = (decode (R.lt u c).reg).dtgt := by
          have he := congrArg (fun l => l.getD 3 0) (hc.sync.1 a c haM has4 hmem hs4')
          simp only [decRec] at he
          simpa using he
        have hnack : ¬ TC.Acked R u a := fun hA' =>
          htk' ((hA' c hapos.symm hahead.symm (Or.inr hmem)).trans hdt)
        obtain ⟨o, hlo, -, hho⟩ := hc.mode.1 c hmem hm0'
        have hoc : o = c := R.hlab (hlo.trans hlh'.symm)
        rw [hoc] at hho
        have hhome : home c = R.pos u c := by
          rw [hho]
          unfold TC.baseOf
          rw [ite_eq_right (by omega)]
        obtain ⟨hx1, hx2⟩ :=
          hc.jobx a c haM ham0 (Or.inr (Or.inr (Or.inr ⟨has4, hnack⟩))) hahead.symm
        rw [hhome] at hx1 hx2
        have hj' : 0 < (decode (R.lt u a).reg).job := hj
        show (decode (R.lt u a).reg).job ≤ _
        by_cases hlt : (decode (R.lt u c).reg).ptr +
            (Finset.univ.filter (fun j => IsMember R u j ∧ R.lab j < R.lab a)).card <
            (probeOrder (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
              (decode (R.lt u c).reg)).length
        · have := hx1 hlt
          omega
        · have := hx2 (by omega)
          omega

/-- At a DFS barrier after the start phase: every pointer is at most `k + 1`: the entries of `probeOrder` before an owner's `ptr` lead to distinct (`PortGraph.nbr_inj`) visited nodes, and there are at most `k` homes. -/
theorem dfsBarrier_ptr_le {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → Barrier R t → (∃ i, IsMember R t i ∧ (decode (R.lt t i).reg).mode = 0) →
      ∀ i, (decode (R.lt t i).reg).ptr ≤ k + 1 := by
  intro t ht _ _ i
  exact DP.ptr_run R hroot hinit t ht i

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
