module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCDiscSucc

@[expose] public section

/-!
# Runs of `rootedRule`: tree agents after one round (hub task 3739 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: helpers of `TC.tree_succ`, `TC.port_succ`
and `TC.rec_succ` (`Run/TCTreeSucc.lean`).  From the certificate `TC.Cert` at round `t`, a tree
agent stays a tree agent at `t + 1` with its parent records and its home (`TC.tree_keep`), and an
agent that joins the tree at `t + 1` is a member designated forward in stage `RET`, with the records
written from the owner of its head (`TC.tree_fresh`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: a tree agent keeps its records for one round | `TC.tree_keep` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| the same: a fresh tree agent is a forward designee with the owner's records | `TC.tree_fresh` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| (helpers) the shapes of one step of a member (`TC.TsM`) and of a settled agent (`TC.TsS`), the run bridge and the clamp | `TC.tk_stepMember`, `TC.tk_settled`, `TC.tk_bridge`, `TC.tk_fin`, `TC.tk_nh`, ... | PROVED |

Proof.  One step of a member is one of seven shapes (`TC.tk_stepMember`): no record in stage `DEC`
with the home fields `par/pAt/pPort/sib` kept, the light kept, a designated member settling by
`execute`, a retrace record (`decideRet`), a DFS record that does not designate the agent, the
forward designation (Rule, stage `RET`: `par := o.lab + 1`, `pAt := p`, `pPort := revN p`,
`sib := o.r.last`, `last := 0`, no move, `p` a port of the node or `0`), or the self-acknowledgement
of a helper owner.  A settled agent keeps its home fields and does not move; when it vacates, its
record is never pending (the designated label is another agent's, or `0`, and the agent of label `0`
has `par = 0` by `TC.RootOk`, so it does not vacate).  A helper is never designated forward for the
same reason.  The home of a newly pending retrace member is the target: for kind `4` by `OwnTree` I3
of the member (its parent is the settled owner at the node), for kind `5` by I3 of that owner (its
parent is the member).  A designated forward member that acknowledges itself would be its own parent
(`RecOk` M1 and `DiscOk`), so a designated forward member that still is one kept its light and node.
A fresh tree agent is the forward designee; the owner of its head is given by `OwnMode` I6a/I6b, and
the node has a port since `k ≥ 2` (`TC.RootOk`), `k ≤ n` and the graph is connected.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## One step -/

/-- The parent records of a register. -/
def TC.HF (r r0 : Reg) : Prop :=
  r.par = r0.par ∧ r.pAt = r0.pAt ∧ r.pPort = r0.pPort ∧ r.sib = r0.sib

theorem TC.tk_setS_pAt (r : Reg) (i q : ℕ) : (setS r i q).pAt = r.pAt := by
  unfold setS; split <;> rfl

theorem TC.tk_setS_pPort (r : Reg) (i q : ℕ) : (setS r i q).pPort = r.pPort := by
  unfold setS; split <;> rfl

theorem TC.tk_setS_sib (r : Reg) (i q : ℕ) : (setS r i q).sib = r.sib := by
  unfold setS; split <;> rfl

theorem TC.tk_oreg_pAt (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.pAt = o.r.pAt := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.tk_oreg_pPort (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.pPort = o.r.pPort := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.tk_oreg_sib (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.sib = o.r.sib := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.tk_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    TC.HF (decideDfs deg revN o ms G).oreg o.r :=
  ⟨TC.ds_decideDfs_oreg_par deg revN o ms G, TC.tk_oreg_pAt deg revN o ms G,
    TC.tk_oreg_pPort deg revN o ms G, TC.tk_oreg_sib deg revN o ms G⟩

theorem TC.tk_walk_f (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    (walk deg revN me os).reg.par = me.r.par ∧ (walk deg revN me os).reg.pAt = me.r.pAt ∧
    (walk deg revN me os).reg.pPort = me.r.pPort ∧ (walk deg revN me os).reg.sib = me.r.sib ∧
    (walk deg revN me os).reg.stage ≠ 4 := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst]
  all_goals (split <;> simp [hst])

/-- A port of the probe order is a port of the node, or the default `0`. -/
theorem TC.tk_getD (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (i : ℕ) :
    (probeOrder deg revN r).getD i 0 < deg ∨ (probeOrder deg revN r).getD i 0 = 0 := by
  rcases lt_or_ge i (probeOrder deg revN r).length with hi | hi
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hm : (probeOrder deg revN r)[i] ∈ probeOrder deg revN r := List.getElem_mem hi
    generalize (probeOrder deg revN r)[i] = p at hm ⊢
    simp only [probeOrder, List.mem_filter] at hm
    have h2 := hm.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

set_option maxHeartbeats 1000000 in
theorem TC.tk_port (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 2 →
      (decideDfs deg revN o ms G).port < deg ∨ (decideDfs deg revN o ms G).port = 0 := by
  intro hk
  obtain ⟨i, hi⟩ : ∃ i, (decideDfs deg revN o ms G).port = (probeOrder deg revN o.r).getD i 0 := by
    revert hk
    unfold decideDfs
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;>
      first | (intro hk; simp at hk; done) | (intro _; exact ⟨_, rfl⟩)
  rw [hi]
  exact TC.tk_getD _ _ _ _

theorem TC.tk_homeOnly (r : Reg) : TC.HF (homeOnly r) r := ⟨rfl, rfl, rfl, rfl⟩

theorem TC.tk_find (q : View → Bool) (l : List View) (x : ℕ)
    (h : (Option.map (fun v : View => v.lab + 1) ((l.filter (fun h => h.role == 3)).find? q)).getD 0 =
      x + 1) : ∃ v ∈ l, v.role = 3 ∧ v.lab = x ∧ q v = true := by
  generalize hf : List.find? q (l.filter (fun h => h.role == 3)) = f at h
  rcases f with _ | v
  · simp at h
  · have hm := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    rw [List.mem_filter, beq_iff_eq] at hm
    simp only [Option.map_some, Option.getD_some, Nat.add_right_cancel_iff] at h
    exact ⟨v, hm.1, hm.2, h, hq⟩

/-- The designee of a retrace record: a helper whose parent is the owner (kind `4`, through the
recorded port) or the parent of the owner (kind `5`, through the owner's parent port). -/
theorem TC.tk_ret (o : View) (ms : List View) (mode carry G x : ℕ)
    (h : (decideRet o ms mode carry G).new = x + 1) :
    ∃ v ∈ ms, v.role = 3 ∧ v.lab = x ∧
      ((v.r.par = o.lab + 1 ∧ v.r.pAt = (decideRet o ms mode carry G).port) ∨
        (v.lab + 1 = o.r.par ∧ (decideRet o ms mode carry G).port = o.r.pPort)) := by
  unfold decideRet at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  all_goals first
    | (obtain ⟨v, hv, h3, hl, hq⟩ := TC.tk_find _ _ _ h
       refine ⟨v, hv, h3, hl, ?_⟩
       simp only [Bool.and_eq_true, beq_iff_eq] at hq
       first
         | exact Or.inl hq
         | exact Or.inr ⟨hq, rfl⟩
         | (left; simpa using hq)
         | (right; simpa using hq))
    | (simp at h)

/-- **The shapes of one step of a member.** -/
def TC.TsM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  (out.role = me.role ∧ out.reg.stage ≠ 4 ∧ TC.HF out.reg me.r ∧
      (me.r.stage ≠ 4 ∨ me.r.dkind = 1 ∨ me.r.dnew ≠ me.lab + 1)) ∨
  out = ⟨me.role, me.r, none⟩ ∨
  (out = ⟨1, homeOnly me.r, some me.r.dport⟩ ∧ me.r.stage = 4 ∧ me.r.dnew = me.lab + 1) ∨
  (me.r.stage = 0 ∧ out.role = me.role ∧ out.move = none ∧ out.reg.stage = 4 ∧ TC.HF out.reg me.r ∧
      out.reg.dkind ≠ 2 ∧
      (out.reg.dnew = me.lab + 1 → ∃ o ∈ me :: os, o.role = 1 ∧ ∃ v ∈ (me :: os).filter isMem,
        v.role = 3 ∧ v.lab = me.lab ∧ ((v.r.par = o.lab + 1 ∧ v.r.pAt = out.reg.dport) ∨
          (v.lab + 1 = o.r.par ∧ out.reg.dport = o.r.pPort)))) ∨
  (me.r.stage = 3 ∧ out.role = me.role ∧ out.move = none ∧ out.reg.stage = 4 ∧ TC.HF out.reg me.r ∧
      ¬ (out.reg.dkind = 2 ∧ out.reg.dnew = me.lab + 1) ∧ (out.reg.dkind = 2 ∨ out.reg.dnew = 0)) ∨
  (me.r.stage = 3 ∧ me.r.mode = 0 ∧ out.role = me.role ∧ out.move = none ∧ out.reg.stage = 4 ∧
      out.reg.dkind = 2 ∧ out.reg.dnew = me.lab + 1 ∧ (out.reg.dport < deg ∨ out.reg.dport = 0) ∧
      out.reg.pAt = out.reg.dport ∧ out.reg.pPort = revN out.reg.dport ∧ out.reg.last = 0 ∧
      out.reg.head = me.r.head ∧
      (me.lab = 0 ∨ ∃ v ∈ (me :: os).filter isMem, v.role = 2 ∧ v.lab = me.lab) ∧
      ∃ o ∈ me :: os, o.lab = me.r.head ∧ out.reg.par = o.lab + 1 ∧ out.reg.sib = o.r.last) ∨
  (me.role = 3 ∧ me.lab = me.r.head ∧ me.r.stage = 4 ∧ out.role = me.role ∧ out.move = none ∧
      out.reg.stage = 4 ∧ TC.HF out.reg me.r ∧ out.reg.dkind = me.r.dkind ∧
      out.reg.dnew = me.r.dnew ∧ out.reg.dport = me.r.dport)

theorem TC.tk_a (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out)
    (hro : out.role = me.role) (hs : out.reg.stage ≠ 4) (hf : TC.HF out.reg me.r)
    (hc : me.r.stage ≠ 4 ∨ me.r.dkind = 1 ∨ me.r.dnew ≠ me.lab + 1) :
    TC.TsM deg revN me os out := by
  unfold TC.TsM
  exact Or.inl ⟨hro, hs, hf, hc⟩

theorem TC.tk_keep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.TsM deg revN me os ⟨me.role, me.r, none⟩ := by
  unfold TC.TsM
  exact Or.inr (Or.inl rfl)

theorem TC.tk_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    TC.TsM deg revN me os (walk deg revN me os) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := TC.tk_walk_f deg revN me os hst
  exact TC.tk_a _ _ _ _ _ (TC.bs_walk_role _ _ _ _) f5 ⟨f1, f2, f3, f4⟩ (Or.inl (by omega))

theorem TC.tk_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4) :
    TC.TsM deg revN me os (execute me) := by
  unfold TC.TsM
  unfold execute
  simp only []
  split_ifs with h1 h6 hd
  · exact Or.inl ⟨rfl, by simp, ⟨rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl (by simpa using h1))⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hs, by simp only [beq_iff_eq] at hd; omega⟩))
  · exact Or.inl ⟨rfl, by simp [clearDec, clearScout], ⟨rfl, rfl, rfl, rfl⟩,
      Or.inr (Or.inr (by simp only [beq_iff_eq] at hd; omega))⟩

theorem TC.tk_retc (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (q : View → Bool) (mode carry G : ℕ) (hs : me.r.stage = 0)
    (hf : List.find? q (List.filter (fun v => v.role == 1) (me :: os)) = some o) :
    TC.TsM deg revN me os
      ⟨me.role, withDec me.r (decideRet o ((me :: os).filter isMem) mode carry G), none⟩ := by
  have hmem := List.mem_of_find?_eq_some hf
  rw [List.mem_filter, beq_iff_eq] at hmem
  unfold TC.TsM
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
    TC.ds_decideRet_kind _ _ _ _ _, fun hn => ?_⟩)))
  obtain ⟨v, hv, h3, hl, hpp⟩ := TC.tk_ret o _ mode carry G me.lab hn
  exact ⟨o, hmem.1, hmem.2, v, hv, h3, hl, hpp⟩

theorem TC.tk_dec_nd (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (ms : List View) (G : ℕ) (hs : me.r.stage = 3)
    (hc : ¬ ((decideDfs deg revN o ms G).kind == 2 &&
      me.lab + 1 == (decideDfs deg revN o ms G).new) = true) :
    TC.TsM deg revN me os ⟨me.role, withDec me.r (decideDfs deg revN o ms G), none⟩ := by
  unfold TC.TsM
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_,
    TC.bs_decideDfs_new _ _ _ _ _⟩))))
  rintro ⟨hk, hn⟩
  apply hc
  change (decideDfs deg revN o ms G).kind = 2 at hk
  change (decideDfs deg revN o ms G).new = me.lab + 1 at hn
  simp [hk, hn]

theorem TC.tk_fwd (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (b : View → Bool) (d : Dec) (r' : Reg) (hs : me.r.stage = 3) (hmode : (me.r.mode == 0) = true)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && b v) = some o)
    (hc : (d.kind == 2 && me.lab + 1 == d.new) = true)
    (hd : d.kind = 2 → ∃ y, d.new = y + 1 ∧
      (y = 0 ∨ ∃ v ∈ (me :: os).filter isMem, v.role = 2 ∧ v.lab = y))
    (hp : d.kind = 2 → d.port < deg ∨ d.port = 0)
    (hr : r'.stage = 4 ∧ r'.dkind = d.kind ∧ r'.dnew = d.new ∧ r'.dport = d.port ∧
      r'.par = o.lab + 1 ∧ r'.pAt = d.port ∧ r'.pPort = revN d.port ∧ r'.sib = o.r.last ∧
      r'.last = 0 ∧ r'.head = me.r.head) :
    TC.TsM deg revN me os ⟨me.role, r', none⟩ := by
  have ho : o.lab = me.r.head := by
    have := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have homem : o ∈ me :: os := List.mem_of_find?_eq_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨y, hy, hy'⟩ := hd hc.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  have hdp : r'.dport < deg ∨ r'.dport = 0 := by
    have := hp hc.1
    rw [← h4] at this
    exact this
  have hnew : me.lab = 0 ∨ ∃ v ∈ (me :: os).filter isMem, v.role = 2 ∧ v.lab = me.lab := by
    have hly : me.lab = y := by omega
    rcases hy' with h0 | ⟨v, hv, hv2, hvl⟩
    · exact Or.inl (hly.trans h0)
    · exact Or.inr ⟨v, hv, hv2, hvl.trans hly.symm⟩
  unfold TC.TsM
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, by simpa using hmode, rfl, rfl, h1,
    h2.trans hc.1, h3.trans hc.2.symm, hdp, h6.trans h4.symm, h7.trans (congrArg revN h4.symm), h9,
    h10, hnew, o, homem, ho, h5, h8⟩)))))

theorem TC.tk_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (ms : List View) (G : ℕ)
    (b1 b2 : Bool) (hs : me.r.stage = 4)
    (h : (me.lab == me.r.head && me.role == 3 && b1 && b2) = true) :
    TC.TsM deg revN me os ⟨me.role, (decideDfs deg revN me ms G).oreg, none⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hd := sh_decRec_oreg deg revN me ms G
  simp only [decRec, List.cons.injEq] at hd
  have hst := TC.bs_decideDfs_oreg_stage deg revN me ms G
  unfold TC.TsM
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1.2, h.1.1.1, hs, rfl, rfl,
    hst.trans hs, TC.tk_oreg deg revN me ms G, hd.1, hd.2.2.1, hd.2.1⟩)))))

/-- Every step of a member has one of the shapes `TC.TsM`. -/
theorem TC.tk_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.TsM deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact TC.tk_walk deg revN me os h2
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact TC.tk_keep _ _ _ _
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | exact TC.tk_keep _ _ _ _
        | exact TC.tk_exec _ _ _ _ hS
        | exact TC.tk_ack _ _ _ _ _ _ _ _ hS ‹_›
        | exact TC.tk_dec_nd _ _ _ _ _ _ _ hS ‹_›
        | exact TC.tk_fwd deg revN me os _ _ _ _ hS (by simp [h0]) ‹_› ‹_›
            (fun hk => TC.ds_decideDfs_new _ _ _ _ _ hk) (fun hk => TC.tk_port _ _ _ _ _ hk)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | exact TC.tk_a _ _ _ _ _ rfl (by simp)
            (by simp [TC.HF, clearScout, push, TC.ds_setS_par, TC.tk_setS_pAt, TC.tk_setS_pPort,
              TC.tk_setS_sib]) (Or.inl (by omega))
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact TC.tk_keep _ _ _ _
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact TC.tk_keep _ _ _ _
        | exact TC.tk_exec _ _ _ _ ‹_›
        | exact TC.tk_retc _ _ _ _ _ _ _ _ _ ‹_› ‹_›

/-- **The shape of one step of a settled agent**: no move, parent records kept, settled or a helper
whose record does not designate itself. -/
def TC.TsS (me : View) (out : Out) : Prop :=
  out.move = none ∧ TC.HF out.reg me.r ∧
    (out.role = 1 ∨ (out.role = 3 ∧ out.reg.dnew ≠ me.lab + 1))

theorem TC.tk_vac (me : View) (os ms : List View) (d : Dec)
    (hn : d.kind = 2 → ∃ y, d.new = y + 1 ∧ (y = 0 ∨ ∃ v ∈ ms, v.role = 2 ∧ v.lab = y))
    (hms : ∀ v ∈ ms, v ∈ os) (hz : me.lab = 0 → me.r.par = 0)
    (hlab : ∀ v ∈ os, v.lab ≠ me.lab) (hv : d.vac = true) (hk : d.kind = 2 ∨ d.new = 0)
    (hpv : me.r.par = 0 → d.vac = false) : d.new ≠ me.lab + 1 := by
  intro hn'
  rcases hk with hk | hk
  · obtain ⟨y, hy, hy'⟩ := hn hk
    rcases hy' with h0 | ⟨v, hv', _, hvl⟩
    · rw [hpv (hz (by omega))] at hv
      exact Bool.false_ne_true hv
    · exact hlab v (hms v hv') (by omega)
  · omega

theorem TC.tk_vacOut (me : View) (os ms : List View) (d : Dec) (G : ℕ)
    (hn : d.kind = 2 → ∃ y, d.new = y + 1 ∧ (y = 0 ∨ ∃ v ∈ ms, v.role = 2 ∧ v.lab = y))
    (hms : ∀ v ∈ ms, v ∈ os) (hz : me.lab = 0 → me.r.par = 0)
    (hlab : ∀ v ∈ os, v.lab ≠ me.lab) (hv : d.vac = true) (hf : TC.HF d.oreg me.r)
    (hk : d.kind = 2 ∨ d.new = 0) (hpv : me.r.par = 0 → d.vac = false) :
    TC.TsS me ⟨3, withDec { clearScout d.oreg with gsz := G, head := me.lab, mode := 0 } d, none⟩ :=
  ⟨rfl, hf, Or.inr ⟨rfl, TC.tk_vac me os ms d hn hms hz hlab hv hk hpv⟩⟩

theorem TC.tk_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hz : me.lab = 0 → me.r.par = 0) (hlab : ∀ v ∈ os, v.lab ≠ me.lab) :
    TC.TsS me (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
  · split_ifs with hc hv
    · exact TC.tk_vacOut me os _ _ _ (fun hk => TC.ds_decideDfs_new _ _ _ _ _ hk)
        (fun v hv' => (List.mem_filter.mp hv').1) hz hlab hv (TC.tk_oreg _ _ _ _ _)
        (TC.bs_decideDfs_new _ _ _ _ _) (TC.ds_decideDfs_vac _ _ _ _ _)
    · exact ⟨rfl, TC.tk_oreg _ _ _ _ _, Or.inl rfl⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩

/-! ## The run -/

theorem TC.tk_fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.par = min r.par (k + D + 8) ∧ r'.pAt = min r.pAt (k + D + 8) ∧
    r'.pPort = min r.pPort (k + D + 8) ∧ r'.sib = min r.sib (k + D + 8) ∧
    r'.last = min r.last (k + D + 8) ∧ r'.head = min r.head (k + D + 8) ∧
    r'.stage = min r.stage (k + D + 8) ∧ r'.dkind = min r.dkind (k + D + 8) ∧
    r'.dnew = min r.dnew (k + D + 8) ∧ r'.dport = min r.dport (k + D + 8) := by
  subst h
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.tk_fin_self {k D : ℕ} {r : Reg} (hk : r.kk = k) (h : ∀ x ∈ r.toList, x ≤ k + D + 8) :
    finish D k r = r := by
  unfold finish
  have : { r with kk := k } = r := by rw [← hk]
  rw [this]
  exact clamp_eq_self h

theorem TC.tk_rev_min {D : ℕ} (rv : Fin D → Fin D) (p B : ℕ) (hB : D ≤ B) :
    min (sh_revOf rv p) B = sh_revOf rv (min p B) := by
  by_cases hp : p < D
  · have hm : min p B = p := by omega
    rw [hm]
    show min (if h : p < D then (rv ⟨p, h⟩).val else 0) B = (if h : p < D then (rv ⟨p, h⟩).val else 0)
    rw [dif_pos hp]
    have := (rv ⟨p, hp⟩).isLt
    omega
  · have hm : ¬ min p B < D := by omega
    show min (if h : p < D then (rv ⟨p, h⟩).val else 0) B =
      (if h : min p B < D then (rv ⟨min p B, h⟩).val else 0)
    rw [dif_neg hp, dif_neg hm]
    omega

theorem TC.tk_os_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    ∀ v ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), ∃ a, a ≠ i ∧ R.pos t a = R.pos t i ∧
      v = viewOf (R.lt t a) := by
  intro v hv
  have hv' : v ∈ ((sh_osOf (coLights (R.pos t) (R.lt t) i) : List View) : Multiset View) :=
    Multiset.mem_coe.mpr hv
  rw [TC.osOf_coe] at hv'
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hv'
  unfold coLights at hm
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
  have ha' := (Finset.mem_filter.mp (Finset.mem_val.mp ha)).2
  exact ⟨a, ha'.1, ha'.2, rfl⟩

theorem TC.tk_deg_pos {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (hn : 2 ≤ n)
    (x : Fin n) : 0 < R.G.degree x := by
  obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ x := by
    by_cases hx : x.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hx; simp at hx⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at hx; simp at hx⟩
  rcases Relation.ReflTransGen.cases_head (R.hconn x y) with h | ⟨z, ⟨q, hq, _⟩, _⟩
  · exact absurd h.symm hy
  · omega

theorem TC.tk_nh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t' : ℕ}
    (home : Fin k → Fin n) (c : Fin k)
    (h1 : (R.lt t' c).mem.data.val = 1 → R.pos t' c = home c)
    (h2 : (R.lt t' c).mem.data.val ≠ 1 → TC.Pending R t' c →
      TC.mvP R.G (R.pos t' c) (decode (R.lt t' c).reg).dport = home c) :
    TC.nextHome R t' home c = home c := by
  unfold TC.nextHome
  split_ifs with ha hb
  · exact h1 ha
  · exact h2 ha hb
  · rfl

/-- One activation along the run, on decoded lights. -/
theorem TC.tk_bridge {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k)
    (ha : c ∈ R.act t) (hkk : (decode (R.lt t c).reg).kk = k) (hne : (R.lt t c).mem.data.val ≠ 0) :
    ∃ out : Out, step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out ∧
      decode (R.lt (t + 1) c).reg = finish D k out.reg ∧ (R.lt (t + 1) c).mem.data.val = out.role ∧
      R.pos (t + 1) c = stepTo R.G (R.pos t c) (toAct D out.move) := by
  have e := R.hact t c ha
  have hrole : 1 ≤ (viewOf (R.lt t c)).role ∧ (viewOf (R.lt t c)).role ≤ 3 := by
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    exact ⟨by show 1 ≤ (R.lt t c).mem.data.val; omega, by show (R.lt t c).mem.data.val ≤ 3; omega⟩
  have hR := TC.bs_step_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole.1 hrole.2
  have hreg := sh_rule_reg (deg := R.G.degree (R.pos t c)) (R.G.rev (R.pos t c)) (R.lt t c)
    (coLights (R.pos t) (R.lt t) c)
  have hmem := sh_rule_role (deg := R.G.degree (R.pos t c)) (R.G.rev (R.pos t c)) (R.lt t c)
    (coLights (R.pos t) (R.lt t) c)
  have hteam : teamSize (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = k := by
    have hn0 : ((viewOf (R.lt t c)).role == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [teamSize, hn0, Bool.false_eq_true, ↓reduceIte]
    exact hkk
  rw [hteam] at hreg
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [e.2, sh_relabel_reg, hreg, decode_encode]
  · rw [e.2, sh_relabel_mem, hmem]
    exact TC.bs_roleFin (by show _ < 4; omega)
  · rw [e.1]
    rfl

set_option maxHeartbeats 1000000 in
/-- The proof of `TC.tree_keep`. -/
theorem TC.tk_keep_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R t c) :
    TC.TreeAg R (t + 1) c ∧
    (((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
      ((R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3)) ∧
    (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
    (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt ∧
    (decode (R.lt (t + 1) c).reg).pPort = (decode (R.lt t c).reg).pPort ∧
    (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t c).reg).sib ∧
    TC.nextHome R (t + 1) home c = home c ∧
    (TC.DesigF R (t + 1) c → TC.DesigF R t c ∧ R.pos (t + 1) c = R.pos t c ∧
      decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg) := by
  obtain ⟨hkk, hne, hb3, -⟩ := h.basic
  obtain ⟨hI1, hI2, hI3, -, -⟩ := h.tree
  have hlabk := R.hlabk c
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  have hmin : ∀ x ∈ (decode (R.lt t c).reg).toList, min x (k + D + 8) = x :=
    fun x hx => min_eq_left (hsc x hx)
  by_cases ha : c ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t c ha
    have hD : TC.DesigF R (t + 1) c ↔ TC.DesigF R t c := by
      unfold TC.DesigF IsMember; rw [hl]
    have hP : TC.Pending R (t + 1) c ↔ TC.Pending R t c := by
      unfold TC.Pending IsMember; rw [hl]
    refine ⟨?_, fun h13 => by rw [hl]; exact h13, by rw [hl], by rw [hl], by rw [hl], by rw [hl],
      TC.tk_nh R home c (fun h1 => by rw [hl] at h1; rw [hp]; exact hI1 c h1)
        (fun _ hP' => by rw [hp, hl]; exact (hI2 c (hP.mp hP')).symm),
      fun hd => ⟨hD.mp hd, hp, by rw [hl]⟩⟩
    unfold TC.TreeAg
    rw [hl, hD]
    exact hc
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨e_par, e_pAt, e_pPort, e_sib, -, -, e_stage, e_dkind, e_dnew, e_dport⟩ := TC.tk_fin hdec
  have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hos := TC.bs_os_lab R t c
  rw [hlabi] at hos
  have eV : viewOf (R.lt t c) = ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩ := by
    simp [viewOf, ARun.label_eq R t c]
  have hpos0 : out.move = none → R.pos (t + 1) c = R.pos t c := fun hm => by rw [hpos, hm]; rfl
  have nP_st : out.reg.stage ≠ 4 → ¬ TC.Pending R (t + 1) c := fun hs hP => by
    have := hP.2.1; rw [e_stage] at this; omega
  have nD_st : out.reg.stage ≠ 4 → ¬ TC.DesigF R (t + 1) c := fun hs hD => by
    have := hD.2.1; rw [e_stage] at this; omega
  have nP_dn : out.reg.dnew ≠ R.lab c + 1 → ¬ TC.Pending R (t + 1) c := fun hn hP => by
    have := hP.2.2.1; rw [e_dnew] at this; omega
  have nD_dn : out.reg.dnew ≠ R.lab c + 1 → ¬ TC.DesigF R (t + 1) c := fun hn hD => by
    have := hD.2.2.2; rw [e_dnew] at this; omega
  have nD_dk : out.reg.dkind ≠ 2 → ¬ TC.DesigF R (t + 1) c := fun hn hD => by
    have := hD.2.2.1; rw [e_dkind] at this; omega
  suffices key : TC.TreeAg R (t + 1) c ∧
      (((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
        ((R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3)) ∧
      TC.HF out.reg (decode (R.lt t c).reg) ∧ TC.nextHome R (t + 1) home c = home c ∧
      (TC.DesigF R (t + 1) c → TC.DesigF R t c ∧ R.pos (t + 1) c = R.pos t c ∧
        decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg) by
    obtain ⟨k1, k2, ⟨f1, f2, f3, f4⟩, k4, k5⟩ := key
    refine ⟨k1, k2, ?_, ?_, ?_, ?_, k4, k5⟩
    · rw [e_par, f1]; exact hmin _ (by simp [Reg.toList])
    · rw [e_pAt, f2]; exact hmin _ (by simp [Reg.toList])
    · rw [e_pPort, f3]; exact hmin _ (by simp [Reg.toList])
    · rw [e_sib, f4]; exact hmin _ (by simp [Reg.toList])
  by_cases hr1 : (R.lt t c).mem.data.val = 1
  · -- a settled agent
    have hstep : stepSettled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 1 from hr1]
    have hS := TC.tk_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      (fun h0 => (h.root c (by rw [← hlabi]; exact h0)).2) (TC.bs_os_lab R t c)
    rw [hstep] at hS
    obtain ⟨hmv, hf, hro⟩ := hS
    rw [hlabi] at hro
    have hp' := hpos0 hmv
    have h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3 := by
      rcases hro with h' | ⟨h', _⟩ <;> omega
    refine ⟨h13.elim Or.inl (fun h' => Or.inr (Or.inl h')), fun _ => h13, hf,
      TC.tk_nh R home c (fun _ => by rw [hp']; exact hI1 c hr1) (fun hn1 hP => ?_), fun hD => ?_⟩
    · rcases hro with h' | ⟨_, hdn⟩
      · exact absurd (by omega) hn1
      · exact absurd hP (nP_dn hdn)
    · rcases hro with h' | ⟨_, hdn⟩
      · exfalso; have := hD.1; unfold IsMember at this; omega
      · exact absurd hD (nD_dn hdn)
  -- a member (unsettled or helper)
  have hm : (R.lt t c).mem.data.val = 2 ∨ (R.lt t c).mem.data.val = 3 := by
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    omega
  have hcD : (R.lt t c).mem.data.val = 2 → TC.DesigF R t c := by
    intro h2
    rcases hc with h' | h' | h'
    · omega
    · omega
    · exact h'
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]
    rcases hm with h2 | h3
    · simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t c)).role = 3 from h3]
  have hM := TC.tk_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep, eV] at hM
  unfold TC.TsM at hM
  dsimp only at hM
  rcases hM with ⟨hro, hst, hf, hc'⟩ | hk | ⟨hk, hs4, hdn⟩ | ⟨hs0, hro, hmv, hst, hf, hdk, hret⟩ |
    ⟨hs3, hro, hmv, hst, hf, hnd, hkn⟩ | ⟨hs3, -, -, -, -, -, -, -, -, -, -, -, hnew, -⟩ |
    ⟨h3, hlh, hs4, hro, hmv, hst, hf, hdk, hdn, hdp⟩
  · -- no record in stage `DEC`
    rcases hm with h2 | h3
    · exfalso; obtain ⟨_, d1, d2, d3⟩ := hcD h2; omega
    · have h3' : (R.lt (t + 1) c).mem.data.val = 3 := by omega
      exact ⟨Or.inr (Or.inl h3'), fun _ => Or.inr h3', hf,
        TC.tk_nh R home c (fun h1 => absurd h1 (by omega)) (fun _ hP => absurd hP (nP_st hst)),
        fun hD => absurd hD (nD_st hst)⟩
  · -- the light is kept
    subst hk
    have hr' : (R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val := hrol
    have hreg : decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg := by
      rw [hdec]; exact TC.tk_fin_self (hkk c) hsc
    have hp' : R.pos (t + 1) c = R.pos t c := by rw [hpos]; rfl
    have hD : TC.DesigF R (t + 1) c ↔ TC.DesigF R t c := by
      unfold TC.DesigF IsMember; rw [hreg, hr']
    have hP : TC.Pending R (t + 1) c ↔ TC.Pending R t c := by
      unfold TC.Pending IsMember; rw [hreg, hr']
    refine ⟨?_, fun h13 => by rw [hr']; exact h13, ⟨rfl, rfl, rfl, rfl⟩,
      TC.tk_nh R home c (fun h1 => by rw [hr'] at h1; rw [hp']; exact hI1 c h1)
        (fun _ hP' => by rw [hp', hreg]; exact (hI2 c (hP.mp hP')).symm),
      fun hd => ⟨hD.mp hd, hp', hreg⟩⟩
    unfold TC.TreeAg
    rw [hr', hD]
    exact hc
  · -- a designated member settles at its target
    subst hk
    have hr1' : (R.lt (t + 1) c).mem.data.val = 1 := hrol
    have hPt : TC.Pending R t c := ⟨hm, hs4, hdn, hb3 c hm hs4 hdn⟩
    exact ⟨Or.inl hr1', fun _ => Or.inl hr1', TC.tk_homeOnly _,
      TC.tk_nh R home c (fun _ => by rw [hpos]; exact (hI2 c hPt).symm) (fun h' => absurd hr1' h'),
      fun hD => absurd hD.1 (by unfold IsMember; omega)⟩
  · -- a retrace record
    rcases hm with h2 | h3
    · exfalso; obtain ⟨_, d1, _, _⟩ := hcD h2; omega
    · have h3' : (R.lt (t + 1) c).mem.data.val = 3 := by omega
      have hp' := hpos0 hmv
      refine ⟨Or.inr (Or.inl h3'), fun _ => Or.inr h3', hf,
        TC.tk_nh R home c (fun h1 => absurd h1 (by omega)) (fun _ hP => ?_),
        fun hD => absurd hD (nD_dk hdk)⟩
      have hdn' : out.reg.dnew = R.lab c + 1 := by
        have h1 := hP.2.2.1
        rw [e_dnew] at h1
        have hlt : R.lab c + 1 < k + D + 8 :=
          lt_of_lt_of_le (Nat.succ_lt_succ hlabk) (Nat.add_le_add (Nat.le_add_right k D) (show 1 ≤ 8 by norm_num))
        rcases le_total out.reg.dnew (k + D + 8) with hle | hle
        · rwa [min_eq_left hle] at h1
        · rw [min_eq_right hle] at h1
          exact absurd h1 (Nat.ne_of_gt hlt)
      obtain ⟨o, ho, ho1, v, hv, hv3, hvl, halt⟩ := hret hdn'
      rcases List.mem_cons.mp (List.mem_filter.mp hv).1 with hv' | hvo
      swap
      · exact absurd hvl (hos v hvo)
      subst hv'
      dsimp only at halt
      rcases List.mem_cons.mp ho with ho' | hoo
      · subst ho'; dsimp only at ho1; omega
      obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t c o hoo
      have hla : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
      have hha : home a = R.pos t c := by rw [← hpa]; exact (hI1 a ho1).symm
      rw [hp', e_dport]
      rcases halt with ⟨hpar, hpat⟩ | ⟨hpar, hpp⟩
      · rw [hla] at hpar
        obtain ⟨a', ha'l, -, hca, -⟩ := hI3 c hc (by omega)
        rw [show a' = a from R.hlab (by omega)] at hca
        rw [← hpat, hmin (decode (R.lt t c).reg).pAt (by simp [Reg.toList]), hca, hha]
      · have hpar' : R.lab c + 1 = (decode (R.lt t a).reg).par := hpar
        have hpp' : out.reg.dport = (decode (R.lt t a).reg).pPort := hpp
        obtain ⟨a'', ha''l, -, -, hac⟩ := hI3 a (Or.inl ho1) (by omega)
        rw [show a'' = c from R.hlab (by omega)] at hac
        have hsa := sh_run_selfOk R t a
        rw [hkk a] at hsa
        rw [hpp', min_eq_left (hsa (decode (R.lt t a).reg).pPort (by simp [Reg.toList])), hac, hha]
  · -- a DFS record that does not designate the agent
    rcases hm with h2 | h3
    · exfalso; obtain ⟨_, d1, _, _⟩ := hcD h2; omega
    · have h3' : (R.lt (t + 1) c).mem.data.val = 3 := by omega
      have hndn : out.reg.dnew ≠ R.lab c + 1 := fun hn => by
        rcases hkn with hk2 | hk0
        · exact hnd ⟨hk2, hn⟩
        · omega
      exact ⟨Or.inr (Or.inl h3'), fun _ => Or.inr h3', hf,
        TC.tk_nh R home c (fun h1 => absurd h1 (by omega)) (fun _ hP => absurd hP (nP_dn hndn)),
        fun hD => absurd hD (nD_dn hndn)⟩
  · -- a forward designation: impossible for a tree agent
    exfalso
    rcases hm with h2 | h3
    · obtain ⟨_, d1, _, _⟩ := hcD h2; omega
    · rcases hnew with h0 | ⟨v, hv, hv2, hvl⟩
      · have := (h.root c h0).1; omega
      · rcases List.mem_cons.mp (List.mem_filter.mp hv).1 with hv' | hvo
        · subst hv'; dsimp only at hv2; omega
        · exact hos v hvo hvl
  · -- the self-acknowledgement of a helper owner
    have h3' : (R.lt (t + 1) c).mem.data.val = 3 := by omega
    have hp' := hpos0 hmv
    have hnoD : ¬ TC.DesigF R t c := fun hD => by
      have hpar := (h.recd.1 c hD).1
      obtain ⟨a, hal, hlt⟩ := h.disc.2 c hc (by omega)
      rw [show a = c from R.hlab (by omega)] at hlt
      exact lt_irrefl _ hlt
    refine ⟨Or.inr (Or.inl h3'), fun _ => Or.inr h3', hf,
      TC.tk_nh R home c (fun h1 => absurd h1 (by omega)) (fun _ hP => ?_), fun hD => ?_⟩
    · obtain ⟨_, hs', hn', hk'⟩ := hP
      rw [e_stage] at hs'
      rw [e_dnew] at hn'
      rw [e_dkind] at hk'
      have hPt : TC.Pending R t c := ⟨Or.inr h3, hs4, by omega, by omega⟩
      rw [hp', e_dport, hdp, hmin (decode (R.lt t c).reg).dport (by simp [Reg.toList])]
      exact (hI2 c hPt).symm
    · exfalso
      apply hnoD
      obtain ⟨_, hs', hk', hn'⟩ := hD
      rw [e_stage] at hs'
      rw [e_dkind] at hk'
      rw [e_dnew] at hn'
      exact ⟨Or.inr h3, hs4, by omega, by omega⟩

/-- **A tree agent keeps its records for one round**: it is a tree agent at `t + 1`, an owner
(settled or helper) stays an owner, the parent records `par/pAt/pPort/sib` and the home are kept,
and a designated forward member that is still one has kept its register and its node. -/
theorem TC.tree_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R t c) :
    TC.TreeAg R (t + 1) c ∧
    (((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
      ((R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3)) ∧
    (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
    (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt ∧
    (decode (R.lt (t + 1) c).reg).pPort = (decode (R.lt t c).reg).pPort ∧
    (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t c).reg).sib ∧
    TC.nextHome R (t + 1) home c = home c ∧
    (TC.DesigF R (t + 1) c → TC.DesigF R t c ∧ R.pos (t + 1) c = R.pos t c ∧
      decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg) := by
  exact TC.tk_keep_core R hroot hinit ht h c hc

/-- **A fresh tree agent**: an agent that is a tree agent at `t + 1` but not at `t` is a designated
forward member that has not moved, with `par = lab o + 1`, `pAt = dport` (a valid port),
`pPort` the reverse port, `sib = last o` and `last = 0`, where `o` is the owner of its head, an owner
at `t` whose home is the node. -/
theorem TC.tree_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R (t + 1) c) (hn : ¬ TC.TreeAg R t c) :
    TC.DesigF R (t + 1) c ∧ R.pos (t + 1) c = R.pos t c ∧ ∃ o,
      R.lab o = (decode (R.lt (t + 1) c).reg).head ∧
      ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) ∧ home o = R.pos t c ∧
      (decode (R.lt (t + 1) c).reg).par = R.lab o + 1 ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt (t + 1) c).reg).dport ∧
      (decode (R.lt (t + 1) c).reg).dport < R.G.degree (R.pos t c) ∧
      (decode (R.lt (t + 1) c).reg).pPort =
        sh_revOf (R.G.rev (R.pos t c)) (decode (R.lt (t + 1) c).reg).dport ∧
      (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t o).reg).last ∧
      (decode (R.lt (t + 1) c).reg).last = 0 := by
  obtain ⟨hkk, hne, hb3, hb4⟩ := h.basic
  have hlabk := R.hlabk c
  have hsc : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t c
    rw [hkk c] at this
    exact this
  have hmin : ∀ x ∈ (decode (R.lt t c).reg).toList, min x (k + D + 8) = x :=
    fun x hx => min_eq_left (hsc x hx)
  have hn3 : ¬ (R.lt t c).mem.data.val = 3 := fun e => hn (Or.inr (Or.inl e))
  have hnD : ¬ TC.DesigF R t c := fun e => hn (Or.inr (Or.inr e))
  have h2 : (R.lt t c).mem.data.val = 2 := by
    have hn1 : ¬ (R.lt t c).mem.data.val = 1 := fun e => hn (Or.inl e)
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    omega
  have ha : c ∈ R.act t := by
    by_contra ha
    obtain ⟨_, hl⟩ := R.hidle t c ha
    apply hn
    unfold TC.TreeAg TC.DesigF IsMember at hc ⊢
    rw [hl] at hc
    exact hc
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨e_par, e_pAt, e_pPort, e_sib, e_last, e_head, e_stage, e_dkind, e_dnew, e_dport⟩ :=
    TC.tk_fin hdec
  have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hos := TC.bs_os_lab R t c
  rw [hlabi] at hos
  have eV : viewOf (R.lt t c) = ⟨R.lab c, (R.lt t c).mem.data.val, decode (R.lt t c).reg⟩ := by
    simp [viewOf, ARun.label_eq R t c]
  have hcD : (R.lt (t + 1) c).mem.data.val = 2 → TC.DesigF R (t + 1) c := by
    intro h2'
    rcases hc with h' | h' | h'
    · omega
    · omega
    · exact h'
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
  have hM := TC.tk_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep, eV] at hM
  unfold TC.TsM at hM
  dsimp only at hM
  rcases hM with ⟨hro, hst, -, -⟩ | hk | ⟨hk, hs4, hdn⟩ | ⟨-, hro, -, -, -, hdk, -⟩ |
    ⟨-, hro, -, -, -, hnd, -⟩ |
    ⟨hs3, hmode, hro, hmv, hst, hdk, hdn, hdp, hpa, hpp, hlst, hhd, -, o', ho', hol, hpar, hsib⟩ |
    ⟨h3, -⟩
  · exfalso
    have := (hcD (by omega)).2.1
    rw [e_stage] at this
    omega
  · exfalso
    subst hk
    have hr' : (R.lt (t + 1) c).mem.data.val = (R.lt t c).mem.data.val := hrol
    have hreg : decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg := by
      rw [hdec]; exact TC.tk_fin_self (hkk c) hsc
    obtain ⟨_, hs', hk', hn'⟩ := hcD (by omega)
    rw [hreg] at hs' hk' hn'
    exact hnD ⟨Or.inl h2, hs', hk', hn'⟩
  · exfalso
    rcases hb3 c (Or.inl h2) hs4 hdn with hk2 | hk4 | hk5
    · exact hnD ⟨Or.inl h2, hs4, hk2, hdn⟩
    · exact hn3 (hb4 c (Or.inl h2) hs4 hdn (Or.inl hk4))
    · exact hn3 (hb4 c (Or.inl h2) hs4 hdn (Or.inr hk5))
  · exfalso
    have := (hcD (by omega)).2.2.1
    rw [e_dkind] at this
    omega
  · exfalso
    obtain ⟨_, _, hk', hn'⟩ := hcD (by omega)
    rw [e_dkind] at hk'
    rw [e_dnew] at hn'
    exact hnd ⟨by omega, by omega⟩
  · -- the forward designation
    have hr2' : (R.lt (t + 1) c).mem.data.val = 2 := by omega
    have hp' : R.pos (t + 1) c = R.pos t c := by rw [hpos, hmv]; rfl
    obtain ⟨o, hol', -, hho⟩ := h.mode.1 c (Or.inl h2) hmode
    have ho13 := h.mode.2.1 c (Or.inl h2) hmode (by omega) o hol'
    have hbase : TC.baseOf R t c = R.pos t c := by
      unfold TC.baseOf
      rw [if_neg (show ¬ (decode (R.lt t c).reg).stage = 2 by omega)]
    rw [hbase] at hho
    have hoeq : o' = viewOf (R.lt t o) := by
      rcases List.mem_cons.mp ho' with h' | hoo
      · exfalso
        subst h'
        dsimp only at hol
        have e : o = c := R.hlab (by omega)
        rw [e] at ho13
        omega
      · obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t c o' hoo
        have hla : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
        rw [R.hlab (show R.lab a = R.lab o by omega)]
    subst hoeq
    have hlo : (viewOf (R.lt t o)).lab = R.lab o := by simp [viewOf, ARun.label_eq R t o]
    have hlo2 := R.hlabk o
    have hso := sh_run_selfOk R t o
    rw [hkk o] at hso
    have hdeg : 0 < R.G.degree (R.pos t c) := by
      obtain ⟨z, hz⟩ := exists_lab_zero R c.pos
      have hz1 := (h.root z hz).1
      have hzc : z.val ≠ c.val := fun e => by
        rw [Fin.ext e] at hz1; omega
      have := z.isLt
      have := c.isLt
      exact TC.tk_deg_pos R (by have := R.hkn; omega) _
    refine ⟨⟨Or.inl hr2', by rw [e_stage, hst]; omega, by rw [e_dkind, hdk]; omega,
      by rw [e_dnew, hdn]; omega⟩, hp', o, ?_, ho13, hho, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_head, hhd, hmin (decode (R.lt t c).reg).head (by simp [Reg.toList])]
      exact hol'
    · rw [e_par, hpar, hlo]; omega
    · rw [e_pAt, e_dport, hpa]
    · rw [e_dport]; rcases hdp with hd | hd <;> omega
    · rw [e_pPort, hpp, e_dport]; exact TC.tk_rev_min _ _ _ (by omega)
    · rw [e_sib, hsib]
      show min (decode (R.lt t o).reg).last (k + D + 8) = (decode (R.lt t o).reg).last
      exact min_eq_left (hso _ (by simp [Reg.toList]))
    · rw [e_last, hlst]; omega
  · exfalso
    omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
