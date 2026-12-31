module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clause `AnchorsOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: anchor records (fLab, aPort) and loop0 of owners exact.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 28 clauses
after the fourth extension ruling of 14 Dec 23:43 on #3722 (clauses 21-28 added; earlier: 16 clauses after
the restub ruling of 14 Dec): `h.probe` (stages 3 and 4 before the ack) and `h.recd` (M2)
now exclude the #3744 fragment).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `AnchorsOk` holds at round `t + 1` | `TC.anchors_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DesigAnchOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.desigAnch_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `Loop0Ok` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.loop0_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| (helpers) anchor shapes of one step (`TC.AnM`, `TC.AnS`), the DFS decision (`TC.an_dfs`, `TC.an_lrn`), the clause `TC.AnT` and its transfer, the acknowledgement (`TC.an_ackCore`, `TC.an_ackS`, `TC.an_ackH`), one round (`TC.an_main`) | `TC.an_*` | PROVED |

Proof.  `TC.AnT` is the clause of `AnchorsOk` together with `Loop0Ok` for one agent.  It holds at
round `t` for owners (`h.anchors`, `h.loopz`) and for designated forward members (`h.dan`,
`OwnTree` I3, `ParPortOk`: the parent is an owner behind port `pPort`; a port-`0` loop would put
the unvisited home on the parent's visited home).  An owner at `t + 1` was a tree agent at `t`
(`TC.tree_fresh`, roles).  Its anchor fields are kept by every step (`TC.AnM`, `TC.AnS`), except
an acknowledgement of a DFS record by a settled owner or by a self-acknowledging helper owner; a
designated member of role `3` would be a helper that is a designated forward member, excluded by
`HomesOk`.  At an acknowledgement every member stands at the node in `DEC`, unacknowledged
(`DecCountOk`, `GrpNode`, `SyncOk`), so `ProbeOk` gives every probe result on all members
(`TC.resolve_perm`), and `decideDfs` writes (`TC.an_dfs`): the loop record (the probe of port `0`
resolves to the owner itself, so port `0` is a loop; `fLab := par + 1` by I3 and `ParPortOk`, or
the old `fLab < 2` by `Loop0Ok`), the record learned from the probe of the `f`-port (an owner at
its far end; on a port-`0` loop it would be the owner itself, which is the loop case), or the new
owner of a kind-`2` record (`OwnMode` I10 at the head of the group, a tree agent behind the decided
port; on a port-`0` loop the decided port would lead to the visited home of the owner, against
`ProbeOk`).  Tree agents keep their homes (`TC.tree_keep`), and the clamp of the written register
keeps these values (`TC.an_min`).  A fresh designated forward member wrote `loop0 := 0` and the
`fromPar` record in stage `RET` (`TC.AnM`, `TC.tree_fresh`).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Anchor fields over one step -/

/-- The anchor fields `fLab/aPort/loop0` of two registers agree. -/
def TC.AF (r r0 : Reg) : Prop := r.fLab = r0.fLab ∧ r.aPort = r0.aPort ∧ r.loop0 = r0.loop0

theorem TC.an_setS_f (r : Reg) (i q : ℕ) : (setS r i q).fLab = r.fLab := by
  unfold setS; split <;> rfl

theorem TC.an_setS_a (r : Reg) (i q : ℕ) : (setS r i q).aPort = r.aPort := by
  unfold setS; split <;> rfl

theorem TC.an_setS_l (r : Reg) (i q : ℕ) : (setS r i q).loop0 = r.loop0 := by
  unfold setS; split <;> rfl

theorem TC.an_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.AF (walk deg revN me os).reg me.r := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [TC.AF, push, TC.an_setS_f, TC.an_setS_a, TC.an_setS_l]

theorem TC.an_exec (me : View) : TC.AF (execute me).reg me.r ∧
    ((execute me).reg.stage = 4 → (execute me).reg = me.r) := by
  unfold execute
  simp only []
  split_ifs <;> simp [TC.AF, homeOnly, clearDec, clearScout]

/-- **The anchor shapes of one step of a member**: anchor fields kept (and a designated forward
record at the end was one at the start), the forward designation (Rule, stage `RET`), or the
self-acknowledgement of a helper owner. -/
def TC.AnM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  (TC.AF out.reg me.r ∧ (out.reg.stage = 4 → out.reg.dkind = 2 → out.reg.dnew = me.lab + 1 →
      me.r.stage = 4 ∧ me.r.dkind = 2 ∧ me.r.dnew = me.lab + 1)) ∨
  (out.role = me.role ∧ out.reg.stage = 4 ∧ out.reg.dkind = 2 ∧ out.reg.dnew = me.lab + 1 ∧
      out.reg.loop0 = 0 ∧
      out.reg.fLab = (if out.reg.pPort = 0 then out.reg.par + 1 else 0) ∧
      out.reg.aPort = (if out.reg.pPort = 0 then out.reg.pAt else 0)) ∨
  (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧ me.role = 3 ∧
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
      me.r.tick ≠ me.r.dtgt ∧
      out.reg = (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg)

theorem TC.an_keep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (m : Option ℕ) :
    TC.AnM deg revN me os ⟨me.role, me.r, m⟩ :=
  Or.inl ⟨⟨rfl, rfl, rfl⟩, fun h1 h2 h3 => ⟨h1, h2, h3⟩⟩

theorem TC.an_stne (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out)
    (hf : TC.AF out.reg me.r) (hs : out.reg.stage ≠ 4) : TC.AnM deg revN me os out :=
  Or.inl ⟨hf, fun h => absurd h hs⟩

theorem TC.an_walkM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    TC.AnM deg revN me os (walk deg revN me os) :=
  TC.an_stne _ _ _ _ _ (TC.an_walk deg revN me os) (TC.tk_walk_f deg revN me os hst).2.2.2.2

theorem TC.an_execM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.AnM deg revN me os (execute me) := by
  obtain ⟨hf, hs⟩ := TC.an_exec me
  refine Or.inl ⟨hf, fun h1 h2 h3 => ?_⟩
  have e := hs h1
  rw [e] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem TC.an_ret_kind (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).kind ≠ 2 := by
  unfold decideRet
  dsimp only
  split_ifs <;> simp

theorem TC.an_retM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (d : Dec)
    (hk : d.kind ≠ 2) : TC.AnM deg revN me os ⟨me.role, withDec me.r d, none⟩ :=
  Or.inl ⟨⟨rfl, rfl, rfl⟩, fun _ h2 _ => absurd h2 hk⟩

theorem TC.an_dnd (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (d : Dec)
    (hc : ¬ (d.kind == 2 && me.lab + 1 == d.new) = true) :
    TC.AnM deg revN me os ⟨me.role, withDec me.r d, none⟩ := by
  refine Or.inl ⟨⟨rfl, rfl, rfl⟩, fun _ h2 h3 => ?_⟩
  exfalso
  apply hc
  change d.kind = 2 at h2
  change d.new = me.lab + 1 at h3
  simp [h2, h3]

theorem TC.an_fwd (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (b : View → Bool) (d : Dec) (r' : Reg)
    (_hf : (me :: os).find? (fun v => v.lab == me.r.head && b v) = some o)
    (hc : (d.kind == 2 && me.lab + 1 == d.new) = true)
    (hr : r'.stage = 4 ∧ r'.dkind = d.kind ∧ r'.dnew = d.new ∧ r'.loop0 = 0 ∧
      r'.pPort = revN d.port ∧ r'.par = o.lab + 1 ∧ r'.pAt = d.port ∧
      r'.fLab = (if (revN d.port == 0) = true then o.lab + 2 else 0) ∧
      r'.aPort = (if (revN d.port == 0) = true then d.port else 0)) :
    TC.AnM deg revN me os ⟨me.role, r', none⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  refine Or.inr (Or.inl ⟨rfl, h1, h2.trans hc.1, h3.trans hc.2.symm, h4, ?_, ?_⟩)
  · show r'.fLab = (if r'.pPort = 0 then r'.par + 1 else 0)
    rw [h8, h5, h6]
    by_cases hz : revN d.port = 0
    · simp [hz]
    · simp [hz]
  · show r'.aPort = (if r'.pPort = 0 then r'.pAt else 0)
    rw [h9, h5, h7]
    by_cases hz : revN d.port = 0
    · simp [hz]
    · simp [hz]

theorem TC.an_ackM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hm : me.r.mode = 0)
    (h : (me.lab == me.r.head && me.role == 3 &&
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length == me.r.gsz &&
      me.r.tick != me.r.dtgt) = true) :
    TC.AnM deg revN me os
      ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact Or.inr (Or.inr ⟨hs, hm, h.1.1.1, h.1.1.2, h.1.2, h.2, rfl⟩)

/-- Every step of a member has one of the anchor shapes `TC.AnM`. -/
theorem TC.an_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.AnM deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact TC.an_walkM deg revN me os h2
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact TC.an_keep _ _ _ _ _
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split)
    all_goals (try split)
    all_goals first
        | (exfalso; omega)
        | exact TC.an_keep _ _ _ _ _
        | exact TC.an_execM _ _ _ _
        | exact TC.an_ackM _ _ _ _ hS h0 ‹_›
        | exact TC.an_dnd _ _ _ _ _ ‹_›
        | exact TC.an_fwd _ _ _ _ _ _ _ _ ‹_› ‹_› ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | exact TC.an_stne _ _ _ _ _ ⟨rfl, rfl, rfl⟩ (by simp)
        | exact TC.an_stne _ _ _ _ _
            (by simp [TC.AF, push, TC.an_setS_f, TC.an_setS_a, TC.an_setS_l]) (by simp)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact TC.an_keep _ _ _ _ _
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact TC.an_keep _ _ _ _ _
        | exact TC.an_execM _ _ _ _
        | exact TC.an_retM _ _ _ _ _ (TC.an_ret_kind _ _ _ _ _)

/-- **The anchor shapes of one step of a settled agent**: anchor fields kept, or the owner's fields
of the acknowledged decision of its group. -/
def TC.AnS (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  TC.AF out.reg me.r ∨
  ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
    ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
      (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
    me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
    TC.AF out.reg (decideDfs deg revN me
      (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg

theorem TC.an_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.AnS deg revN me os (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · left; exact ⟨rfl, rfl, rfl⟩
  · rename_i g0 hg
    split_ifs with hc hv
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, ⟨rfl, rfl, rfl⟩⟩
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, ⟨rfl, rfl, rfl⟩⟩
    · left; exact ⟨rfl, rfl, rfl⟩

/-! ## The DFS decision and the anchor fields of the owner -/

/-- The probe results the owner reads (`probed` in `decideDfs`). -/
def TC.prb (ms : List View) : List (ℕ × Option ℕ) :=
  ms.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none)

/-- The port of the `f`-neighbour as `decideDfs` computes it (`cport`). -/
def TC.cp (r : Reg) : ℕ := if r.loop0 == 1 then 1 else 0

/-- The anchor record the owner learns from the probe of its `f`-port (`learned` in `decideDfs`). -/
def TC.lrn (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) : ℕ × ℕ :=
  if o.r.fLab == 0 then
    match (TC.prb ms).find? (fun e => (probeOrder deg revN o.r).getD e.1 0 == TC.cp o.r) with
    | some (_, some ℓ) => (ℓ + 2, revN (TC.cp o.r))
    | some (_, none) => (1, revN (TC.cp o.r))
    | none => (o.r.fLab, o.r.aPort)
  else (o.r.fLab, o.r.aPort)

theorem TC.an_cp (r : Reg) : TC.cp r = TC.fPort r := by
  unfold TC.cp TC.fPort
  by_cases h : r.loop0 = 1 <;> simp [h]

theorem TC.an_prb_mem {ms : List View} {e : ℕ × Option ℕ} (he : e ∈ TC.prb ms) :
    ∃ m ∈ ms, 0 < m.r.job ∧ e = (m.r.job - 1, resolve ms m) := by
  obtain ⟨m, hm, heq⟩ := List.mem_filterMap.mp he
  split at heq
  · exact ⟨m, hm, ‹_›, (Option.some.inj heq).symm⟩
  · cases heq

theorem TC.an_lrn (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) :
    TC.lrn deg revN o ms = (o.r.fLab, o.r.aPort) ∨ (TC.lrn deg revN o ms).1 = 1 ∨
    ∃ e ∈ TC.prb ms, (probeOrder deg revN o.r).getD e.1 0 = TC.cp o.r ∧
      ∃ ℓ, e.2 = some ℓ ∧ TC.lrn deg revN o ms = (ℓ + 2, revN (TC.cp o.r)) := by
  unfold TC.lrn
  split
  · split
    · rename_i heq
      right; right
      have hm := List.mem_of_find?_eq_some heq
      have hq := List.find?_some heq
      simp only [beq_iff_eq] at hq
      exact ⟨_, hm, hq, _, rfl, rfl⟩
    · right; left; rfl
    · left; rfl
  · left; rfl

theorem TC.an_dfs (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    ((decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 ∧
      ¬ (o.r.loop0 = 0 ∧ ∃ e ∈ TC.prb ms, (probeOrder deg revN o.r).getD e.1 0 = 0 ∧
        e.2 = some o.lab) ∧
      (TC.AF (decideDfs deg revN o ms G).oreg o.r ∨
        ((decideDfs deg revN o ms G).oreg.fLab, (decideDfs deg revN o ms G).oreg.aPort) =
          TC.lrn deg revN o ms ∨
        ((decideDfs deg revN o ms G).kind = 2 ∧
          ((decideDfs deg revN o ms G).oreg.fLab, (decideDfs deg revN o ms G).oreg.aPort) =
            (if ((decideDfs deg revN o ms G).port == TC.cp o.r &&
                (TC.lrn deg revN o ms).1 == 1) = true
             then ((decideDfs deg revN o ms G).head' + 2, revN (decideDfs deg revN o ms G).port)
             else TC.lrn deg revN o ms)))) ∨
    (o.r.loop0 = 0 ∧ (decideDfs deg revN o ms G).oreg.loop0 = 1 ∧
      (∃ e ∈ TC.prb ms, (probeOrder deg revN o.r).getD e.1 0 = 0 ∧ e.2 = some o.lab) ∧
      ((0 < o.r.par ∧ o.r.pPort = 1 ∧ (decideDfs deg revN o ms G).oreg.fLab = o.r.par + 1 ∧
          (decideDfs deg revN o ms G).oreg.aPort = o.r.pAt) ∨
        ((decideDfs deg revN o ms G).oreg.fLab = o.r.fLab ∧
          (decideDfs deg revN o ms G).oreg.aPort = o.r.aPort))) := by
  generalize hd : decideDfs deg revN o ms G = d
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · rename_i hLF
    subst hd
    right
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hLF
    obtain ⟨hl0, e, he, he2⟩ := hLF
    refine ⟨hl0, ?_, ⟨e, he, by simpa using he2⟩, ?_⟩
    · dsimp only; split <;> rfl
    · dsimp only
      split
      · rename_i hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        exact Or.inl ⟨hp.1, hp.2, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rename_i hLF
    have nLF : ¬ (o.r.loop0 = 0 ∧ ∃ e ∈ TC.prb ms, (probeOrder deg revN o.r).getD e.1 0 = 0 ∧
        e.2 = some o.lab) := by
      rintro ⟨h0, e, he, h1, h2⟩
      apply hLF
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
      exact ⟨h0, e, he, by rw [h1, h2]; simp⟩
    left
    split at hd
    · split at hd
      · split at hd
        · subst hd; exact ⟨rfl, nLF, Or.inr (Or.inl rfl)⟩
        · subst hd; exact ⟨rfl, nLF, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · subst hd; exact ⟨rfl, nLF, Or.inr (Or.inl rfl)⟩
    · subst hd; exact ⟨rfl, nLF, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-! ## The clause at one round, and its transfer -/

/-- The anchor clause of `TC.AnchorsOk` and the clause `TC.Loop0Ok` for the register `r` of `c`. -/
def TC.AnT {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (c : Fin k) (r : Reg) : Prop :=
  (2 ≤ r.fLab → TC.fPort r < R.G.degree (home c) ∧
      r.aPort = sh_revOf (R.G.rev (home c)) (TC.fPort r) ∧
      ∃ a, TC.TreeAg R t a ∧ R.lab a + 2 = r.fLab ∧ home a = TC.mvP R.G (home c) (TC.fPort r)) ∧
  (r.loop0 = 1 → 0 < R.G.degree (home c) ∧ TC.mvP R.G (home c) 0 = home c) ∧
  (r.loop0 = 0 → 0 < R.G.degree (home c) → TC.mvP R.G (home c) 0 = home c → r.fLab < 2)

theorem TC.an_shift {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home home' : Fin k → Fin n} (c : Fin k) {r : Reg} (hA : TC.AnT R t home c r)
    (hc : home' c = home c)
    (hk : ∀ a, TC.TreeAg R t a → TC.TreeAg R (t + 1) a ∧ home' a = home a) :
    TC.AnT R (t + 1) home' c r := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨fun hf => ?_, fun hl => ?_, fun hl hd hm => ?_⟩
  · obtain ⟨p1, p2, a, ha, hl, hh⟩ := h1 hf
    obtain ⟨ka, kh⟩ := hk a ha
    exact ⟨by rw [hc]; exact p1, by rw [hc]; exact p2, a, ka, hl, by rw [kh, hc]; exact hh⟩
  · rw [hc]; exact h2 hl
  · rw [hc] at hd hm; exact h3 hl hd hm

theorem TC.an_af {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} (c : Fin k) {r r2 : Reg} (hA : TC.AnT R t home c r)
    (hf : TC.AF r2 r) : TC.AnT R t home c r2 := by
  obtain ⟨e1, e2, e3⟩ := hf
  have ef : TC.fPort r2 = TC.fPort r := by simp only [TC.fPort, e3]
  unfold TC.AnT
  rw [e1, e2, e3, ef]
  exact hA

theorem TC.an_rev_le {D : ℕ} (rv : Fin D → Fin D) (q : ℕ) : sh_revOf rv q ≤ D := by
  show (if h : q < D then (rv ⟨q, h⟩).val else 0) ≤ D
  split
  · exact le_of_lt (rv _).isLt
  · exact Nat.zero_le _

theorem TC.an_m1 {x B : ℕ} (hB : 2 ≤ B) : min x B = 1 ↔ x = 1 := by omega

theorem TC.an_m0 {x B : ℕ} (hB : 2 ≤ B) : min x B = 0 ↔ x = 0 := by omega

theorem TC.an_m2 {x B : ℕ} (h : 2 ≤ min x B) : 2 ≤ x := by omega

theorem TC.an_mlt {x B : ℕ} (h : x < 2) : min x B < 2 := by omega

theorem TC.an_me {x B : ℕ} (h : x ≤ B) : min x B = x := min_eq_left h

theorem TC.an_min {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} (c : Fin k) {r r2 : Reg} (hA : TC.AnT R t home c r)
    (e1 : r2.fLab = min r.fLab (k + D + 8)) (e2 : r2.aPort = min r.aPort (k + D + 8))
    (e3 : r2.loop0 = min r.loop0 (k + D + 8)) : TC.AnT R t home c r2 := by
  obtain ⟨h1, h2, h3⟩ := hA
  have hB : 2 ≤ k + D + 8 := by omega
  have l1 : r2.loop0 = 1 ↔ r.loop0 = 1 := by rw [e3]; exact TC.an_m1 hB
  have l0 : r2.loop0 = 0 ↔ r.loop0 = 0 := by rw [e3]; exact TC.an_m0 hB
  have ef : TC.fPort r2 = TC.fPort r := by
    unfold TC.fPort
    by_cases hr : r.loop0 = 1
    · rw [ite_eq_left hr, ite_eq_left (l1.mpr hr)]
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr (l1.mp h))]
  refine ⟨fun hf => ?_, fun hl => h2 (l1.mp hl), fun hl hd hm => ?_⟩
  · have hf' : 2 ≤ r.fLab := by rw [e1] at hf; exact TC.an_m2 hf
    obtain ⟨p1, p2, a, ha, hl, hh⟩ := h1 hf'
    have hla : R.lab a + 2 ≤ k + D + 8 := by have := R.hlabk a; omega
    have hrv : r.aPort ≤ k + D + 8 := by
      have := TC.an_rev_le (R.G.rev (home c)) (TC.fPort r); rw [p2]; omega
    have ff : r2.fLab = r.fLab := by rw [e1, ← hl]; exact TC.an_me hla
    have fa : r2.aPort = r.aPort := by rw [e2]; exact TC.an_me hrv
    rw [ff, fa, ef]
    exact ⟨p1, p2, a, ha, hl, hh⟩
  · rw [e1]; exact TC.an_mlt (h3 (l0.mp hl) hd hm)

theorem TC.an_fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.fLab = min r.fLab (k + D + 8) ∧ r'.aPort = min r.aPort (k + D + 8) ∧
    r'.loop0 = min r.loop0 (k + D + 8) := by
  subst h
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

/-- The two ends of an edge through valid ports. -/
theorem TC.an_rev {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (x : Fin n) (q : ℕ) (hq : q < G.degree x) :
    sh_revOf (G.rev x) q < G.degree (TC.mvP G x q) ∧
    sh_revOf (G.rev (TC.mvP G x q)) (sh_revOf (G.rev x) q) = q := by
  have hd : q < D := lt_of_lt_of_le hq (G.degree_le x)
  have e1 : TC.mvP G x q = G.nbr x ⟨q, hd⟩ := by simp only [TC.mvP, toAct, dite_eq_left hd, stepTo]
  have e2 : sh_revOf (G.rev x) q = (G.rev x ⟨q, hd⟩).val := by simp only [sh_revOf, dite_eq_left hd]
  have hv := G.rev_valid x ⟨q, hd⟩ hq
  have hs := G.rev_spec x ⟨q, hd⟩ hq
  rw [e1, e2]
  refine ⟨hv, ?_⟩
  have e3 : sh_revOf (G.rev (G.nbr x ⟨q, hd⟩)) (G.rev x ⟨q, hd⟩).val =
      (G.rev (G.nbr x ⟨q, hd⟩) (G.rev x ⟨q, hd⟩)).val := by
    simp only [sh_revOf, dite_eq_left (G.rev x ⟨q, hd⟩).isLt]
  rw [e3]
  have hv2 := G.rev_valid (G.nbr x ⟨q, hd⟩) (G.rev x ⟨q, hd⟩) hv
  have hs2 := G.rev_spec (G.nbr x ⟨q, hd⟩) (G.rev x ⟨q, hd⟩) hv
  rw [hs] at hv2 hs2
  by_contra hne
  have hne' : G.rev (G.nbr x ⟨q, hd⟩) (G.rev x ⟨q, hd⟩) ≠ ⟨q, hd⟩ := fun e => hne (by rw [e])
  exact G.nbr_inj x _ _ hv2 hq hne' hs2

/-- The parent of a tree agent: an owner at the far end of the parent port, which is a valid port
at the agent's home and returns by `pAt`. -/
theorem TC.an_par {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : TC.TreeAg R t c) (hp : 0 < (decode (R.lt t c).reg).par) :
    ∃ a, R.lab a + 1 = (decode (R.lt t c).reg).par ∧
      ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∧
      home a = TC.mvP R.G (home c) (decode (R.lt t c).reg).pPort ∧
      (decode (R.lt t c).reg).pPort < R.G.degree (home c) ∧
      sh_revOf (R.G.rev (home c)) (decode (R.lt t c).reg).pPort = (decode (R.lt t c).reg).pAt := by
  obtain ⟨a, hla, ha, hc1, hc2⟩ := h.tree.2.2.1 c hc hp
  obtain ⟨hq, hdeg, hpp⟩ := h.port c a hc hp hla
  have e2 : sh_revOf (R.G.rev (home a)) (decode (R.lt t c).reg).pAt =
      (decode (R.lt t c).reg).pPort := by
    rw [hpp]; simp only [sh_revOf, dite_eq_left hq]
  obtain ⟨r1, r2⟩ := TC.an_rev R.G (home a) _ hdeg
  rw [e2, ← hc1] at r1 r2
  exact ⟨a, hla, ha, hc2, r1, r2⟩

/-- **The clause at round `t`** for an owner or a designated forward member. -/
theorem TC.an_tree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) ∨ TC.DesigF R t c) :
    TC.AnT R t home c (decode (R.lt t c).reg) := by
  rcases hc with ho | hD
  · obtain ⟨a1, a2⟩ := h.anchors c ho
    exact ⟨a1, a2, h.loopz c ho⟩
  · obtain ⟨l0, fl, ap⟩ := h.dan c hD
    have hT : TC.TreeAg R t c := Or.inr (Or.inr hD)
    obtain ⟨m1, -, -, -⟩ := h.recd.1 c hD
    have hpar : 0 < (decode (R.lt t c).reg).par := by rw [m1]; omega
    obtain ⟨a, hla, ha, hha, hpd, hrv⟩ := TC.an_par R h c hT hpar
    have hfp : TC.fPort (decode (R.lt t c).reg) = 0 := by simp [TC.fPort, l0]
    have hp0 : 2 ≤ (decode (R.lt t c).reg).fLab → (decode (R.lt t c).reg).pPort = 0 := by
      intro hf
      by_contra hne
      rw [fl, ite_eq_right hne] at hf
      omega
    refine ⟨fun hf => ?_, fun hl => by rw [l0] at hl; omega, fun _ _ hm => ?_⟩
    · have hz := hp0 hf
      rw [hfp]
      rw [hz] at hpd hrv hha
      have hTa : TC.TreeAg R t a := by
        rcases ha with h1 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h3)
      refine ⟨hpd, by rw [ap, ite_eq_left hz, hrv], a, hTa, ?_, hha⟩
      rw [fl, ite_eq_left hz]; omega
    · by_contra hf
      have hz := hp0 (by omega)
      rw [hz] at hha
      have hv := h.homes.2.1 a ha
      rw [hha, hm] at hv
      exact h.homes.2.2.2 c hD hv

/-! ## The acknowledgement -/

/-- A port of the probe order is a port of the node (as `TC.sc_probeOrder_lt`). -/
theorem TC.an_po_lt {deg : ℕ} {revN : ℕ → ℕ} {o : Reg} {i : ℕ}
    (hi : i < (probeOrder deg revN o).length) : (probeOrder deg revN o).getD i 0 < deg := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hm := List.getElem_mem hi
  unfold probeOrder at hm
  have := (List.mem_filter.mp hm).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

set_option maxHeartbeats 1000000 in
/-- **The owner's anchor fields after an acknowledgement**: the owner `o` (settled or a helper)
acknowledges the DFS record of its group, every member is at its node in stage `DEC`, in DFS mode
with head `lab o`, and not yet acknowledged. -/
theorem TC.an_ackCore {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (o g : Fin k) (ho : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3)
    (hho : home o = R.pos t o) (hgM : IsMember R t g)
    (hgs4 : (decode (R.lt t g).reg).stage = 4) (hgm0 : (decode (R.lt t g).reg).mode = 0)
    (hpos : R.pos t g = R.pos t o) (hgh : (decode (R.lt t g).reg).head = R.lab o)
    (htk : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t g).reg).dtgt)
    (hall : ∀ j, IsMember R t j → R.pos t j = R.pos t o ∧ (decode (R.lt t j).reg).stage = 4 ∧
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab o) :
    TC.AnT R t home o (decideDfs (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz).oreg := by
  have hoM : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases ho with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h3)
  have hTo : TC.TreeAg R t o := by
    rcases ho with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
  have hdt : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      (decode (R.lt t a).reg).dtgt = (decode (R.lt t g).reg).dtgt := by
    intro a ha hsa
    have he := congrArg (fun l => l.getD 3 0) (h.sync.1 a g ha hsa hgM hgs4)
    simp only [decRec] at he
    simpa using he
  have hnack : ∀ a, IsMember R t a → ¬ TC.Acked R t a := fun a ha hA =>
    htk ((hA o (hall a ha).1.symm (hall a ha).2.2.2.symm hoM).trans (hdt a ha (hall a ha).2.1))
  have hperm := TC.ta_perm_all R t g hgM (fun j hj => (hall j hj).1.trans hpos.symm)
  have hres : ∀ m, resolve (TC.msAt R t g) m = resolve (TC.allMs R t) m :=
    fun m => TC.resolve_perm hperm (TC.ta_anch R h g) m
  have hPr : ∀ m ∈ TC.msAt R t g, 0 < m.r.job →
      m.r.job - 1 < (probeOrder (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (decode (R.lt t o).reg)).length ∧
      (resolve (TC.msAt R t g) m = none → ¬ TC.Visited R t (TC.mvP R.G (R.pos t o)
        ((probeOrder (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
          (decode (R.lt t o).reg)).getD (m.r.job - 1) 0))) ∧
      (∀ l, resolve (TC.msAt R t g) m = some l → ∃ a,
        ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) ∧ R.lab a = l ∧
        home a = TC.mvP R.G (R.pos t o)
          ((probeOrder (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
            (decode (R.lt t o).reg)).getD (m.r.job - 1) 0)) := by
    intro m hm hj
    obtain ⟨j, hjM, -, rfl⟩ := TC.ta_member_at R t g m hm
    obtain ⟨-, hjs, hjm, hjh⟩ := hall j hjM
    have hpr := h.probe j o hjM hjm (Or.inr ⟨hjs, hnack j hjM⟩) hj hjh.symm
    have jx := h.jobx j o hjM hjm (Or.inr (Or.inr (Or.inr ⟨hjs, hnack j hjM⟩))) hjh.symm
    rw [hho] at hpr jx
    rw [hres]
    refine ⟨?_, hpr.1, hpr.2⟩
    obtain ⟨jx1, jx2⟩ := jx
    have hj' : 0 < (decode (R.lt t j).reg).job := hj
    show (decode (R.lt t j).reg).job - 1 < _
    by_cases hlt : (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab j)).card <
        (probeOrder (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
          (decode (R.lt t o).reg)).length
    · rw [jx1 hlt, Nat.add_sub_cancel]; exact hlt
    · have := jx2 (Nat.le_of_not_lt hlt)
      rw [this] at hj'
      exact absurd hj' (Nat.lt_irrefl 0)
  have eV : viewOf (R.lt t o) = ⟨R.lab o, (R.lt t o).mem.data.val, decode (R.lt t o).reg⟩ := by
    simp [viewOf, ARun.label_eq R t o]
  have hD := TC.an_dfs (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
    (viewOf (R.lt t o)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  have hM2 := h.recd.2 g o hgM hgs4 hgm0 hpos.symm hgh.symm hoM htk
  rw [hpos] at hM2
  have hAo := TC.an_tree R h o (Or.inl ho)
  have hvis : TC.Visited R t (R.pos t o) := hho ▸ h.homes.2.1 o ho
  have hpar := TC.an_par R h o hTo
  rw [eV] at hD hM2 ⊢
  have hLr := TC.an_lrn (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
    ⟨R.lab o, (R.lt t o).mem.data.val, decode (R.lt t o).reg⟩ (TC.msAt R t g)
  have hfwd := fun hk => TC.ta_fwd (deg := R.G.degree (R.pos t o))
    (revN := sh_revOf (R.G.rev (R.pos t o)))
    (o := ⟨R.lab o, (R.lt t o).mem.data.val, decode (R.lt t o).reg⟩) (ms := TC.msAt R t g)
    (G := (decode (R.lt t g).reg).gsz) rfl hk
  generalize decideDfs (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
    ⟨R.lab o, (R.lt t o).mem.data.val, decode (R.lt t o).reg⟩ (TC.msAt R t g)
    (decode (R.lt t g).reg).gsz = d at hD hM2 hfwd ⊢
  generalize TC.lrn (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
    ⟨R.lab o, (R.lt t o).mem.data.val, decode (R.lt t o).reg⟩ (TC.msAt R t g) = L at hD hLr
  dsimp only at hD hLr hfwd
  have hA2 := hAo
  unfold TC.AnT at hA2
  rw [hho] at hA2
  -- the anchor learned from the probe of the `f`-port
  have lrnCase : d.oreg.loop0 = (decode (R.lt t o).reg).loop0 →
      ¬ ((decode (R.lt t o).reg).loop0 = 0 ∧ ∃ e ∈ TC.prb (TC.msAt R t g),
        (probeOrder (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
          (decode (R.lt t o).reg)).getD e.1 0 = 0 ∧ e.2 = some (R.lab o)) →
      (d.oreg.fLab, d.oreg.aPort) = L → TC.AnT R t home o d.oreg := by
    intro hl0 nLF hFL
    rcases hLr with hLe | hL1 | ⟨e, he, hec, ℓ, he2, hLe⟩
    · rw [hLe] at hFL
      simp only [Prod.mk.injEq] at hFL
      exact TC.an_af R o hAo ⟨hFL.1, hFL.2, hl0⟩
    · have hf1 : d.oreg.fLab = 1 := by rw [← hL1, ← hFL]
      unfold TC.AnT
      rw [hho]
      refine ⟨fun hf => absurd hf (by rw [hf1]; decide), fun hl => hA2.2.1 (hl0 ▸ hl),
        fun _ _ _ => by rw [hf1]; decide⟩
    · rw [hLe] at hFL
      simp only [Prod.mk.injEq] at hFL
      obtain ⟨hf1, ha1⟩ := hFL
      obtain ⟨m, hm, hj, rfl⟩ := TC.an_prb_mem he
      dsimp only at hec he2
      obtain ⟨hlt, -, hsome⟩ := hPr m hm hj
      obtain ⟨a, ha, hla, hha⟩ := hsome ℓ he2
      have hTa : TC.TreeAg R t a := by
        rcases ha with h1 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h3)
      have ef : TC.fPort d.oreg = TC.cp (decode (R.lt t o).reg) := by
        rw [TC.an_cp]; simp only [TC.fPort, hl0]
      have hpd : TC.cp (decode (R.lt t o).reg) < R.G.degree (R.pos t o) := by
        rw [← hec]; exact TC.an_po_lt hlt
      unfold TC.AnT
      rw [hho, ef, hf1, ha1]
      refine ⟨fun _ => ⟨hpd, rfl, a, hTa, by rw [hla], by rw [hha, hec]⟩,
        fun hl => hA2.2.1 (hl0 ▸ hl), fun hl _ hm' => ?_⟩
      exfalso
      have hl' : (decode (R.lt t o).reg).loop0 = 0 := hl0 ▸ hl
      have hc0 : TC.cp (decode (R.lt t o).reg) = 0 := by simp [TC.cp, hl']
      have hao : a = o := h.homes.1 a o hTa hTo (by rw [hha, hec, hc0, hm', hho])
      apply nLF
      exact ⟨hl', _, he, by rw [hec, hc0], by rw [he2, ← hla, hao]⟩
  rcases hD with ⟨hl0, nLF, hK | hL | ⟨hk2, hF⟩⟩ |
      ⟨ol0, nl1, ⟨e, he, he0, he1⟩, hcase⟩
  · exact TC.an_af R o hAo hK
  · exact lrnCase hl0 nLF hL
  · by_cases hc : (d.port == TC.cp (decode (R.lt t o).reg) && L.1 == 1) = true
    · rw [ite_eq_left hc] at hF
      simp only [Prod.mk.injEq] at hF
      obtain ⟨hf1, ha1⟩ := hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hpc, -⟩ := hc
      obtain ⟨m, hm, hj, hrn, hport⟩ := hfwd hk2
      obtain ⟨hlt, hnv, -⟩ := hPr m hm hj
      have hpd : d.port < R.G.degree (R.pos t o) := by
        rw [hport]; exact TC.an_po_lt hlt
      have ek : (decode (R.lt t g).reg).dkind = d.kind := congrArg Reg.dkind hM2
      have eh : (decode (R.lt t g).reg).dhead = d.head' := congrArg Reg.dhead hM2
      have ep : (decode (R.lt t g).reg).dport = d.port := congrArg Reg.dport hM2
      obtain ⟨a, hla, -, hor⟩ := h.mode.2.2.1 g hgM hgm0 hgs4 (Or.inl (ek.trans hk2))
      have hTa : TC.TreeAg R t a ∧ home a = TC.mvP R.G (R.pos t o) d.port := by
        rcases hor with ⟨hT, hh⟩ | ⟨-, h2a, h3a, -⟩
        · exact ⟨hT, by rw [hh, hpos, ep]⟩
        · exfalso
          have := (hall a (Or.inl h2a)).2.1
          rw [h3a] at this
          exact absurd this (by decide)
      have ef : TC.fPort d.oreg = d.port := by
        rw [hpc, TC.an_cp]; simp only [TC.fPort, hl0]
      unfold TC.AnT
      rw [hho, ef, hf1, ha1]
      refine ⟨fun _ => ⟨hpd, rfl, a, hTa.1, by rw [hla, eh], hTa.2⟩,
        fun hl => hA2.2.1 (hl0 ▸ hl), fun hl _ hm' => ?_⟩
      exfalso
      have hl' : (decode (R.lt t o).reg).loop0 = 0 := hl0 ▸ hl
      have hp0 : d.port = 0 := by rw [hpc]; simp [TC.cp, hl']
      apply hnv hrn
      rw [← hport, hp0, hm']
      exact hvis
    · rw [ite_eq_right hc] at hF
      exact lrnCase hl0 nLF hF
  · -- a loop at port `0` was found
    obtain ⟨m, hm, hj, rfl⟩ := TC.an_prb_mem he
    dsimp only at he0 he1
    obtain ⟨hlt, -, hsome⟩ := hPr m hm hj
    obtain ⟨a, -, hla, hha⟩ := hsome _ he1
    have hao : a = o := R.hlab hla
    rw [hao, hho, he0] at hha
    have hdeg : 0 < R.G.degree (R.pos t o) := by
      have := TC.an_po_lt hlt
      rw [he0] at this
      exact this
    have ef : TC.fPort d.oreg = 1 := by simp [TC.fPort, nl1]
    unfold TC.AnT
    rw [hho, ef]
    refine ⟨fun hf => ?_, fun _ => ⟨hdeg, hha.symm⟩, fun hl => absurd (hl.symm.trans nl1) (by decide)⟩
    rcases hcase with ⟨hp0, hpp, hf1, ha1⟩ | ⟨hf1, ha1⟩
    · obtain ⟨b, hlb, hb, hhb, hpd, hrv⟩ := hpar hp0
      rw [hho, hpp] at hhb hpd hrv
      have hTb : TC.TreeAg R t b := by
        rcases hb with h1 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h3)
      rw [ha1, hf1]
      exact ⟨hpd, hrv.symm, b, hTb, by rw [← hlb], hhb⟩
    · exfalso
      rw [hf1] at hf
      have := hA2.2.2 ol0 hdeg hha.symm
      omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- A settled owner acknowledges the DFS record of its group (as `TC.ta_ackS`). -/
theorem TC.an_ackS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (c : Fin k) (hr1 : (R.lt t c).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
      v.r.head == (viewOf (R.lt t c)).lab)).head? = some g0)
    (hdecs : (((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v &&
      v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htick : (viewOf (R.lt t c)).r.tick ≠ g0.r.dtgt) (hg0st : g0.r.stage = 4) :
    TC.AnT R t home c (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
        (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
        g0.r.gsz).oreg := by
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hpos, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g :=
    TC.ta_notAcked R t g c hpos.symm hghead.symm (Or.inl hr1) htk
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hpos.symm hghead.symm (Or.inl hr1) htk
  rw [hpos] at hrec
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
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
      · rw [jx1 hlt]; exact hlt
      · rw [jx2 (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  have hagree := TC.ack_agree R t g c hpos.symm hgM hr1 hgrp (R.G.degree (R.pos t c))
    (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t g).reg).gsz hok
  have hall' : ∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4 ∧
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c :=
    fun j hj => ⟨(hall j hj).1, (hall j hj).2.2.2, (hall j hj).2.1, (hall j hj).2.2.1⟩
  have hcore := TC.an_ackCore R h c g (Or.inl hr1) homei.symm hgM hgs4 hgm0 hpos hghead htk hall'
  exact (congrArg (fun X : Dec => TC.AnT R t home c X.oreg) hagree).mpr hcore

set_option maxHeartbeats 1000000 in
open Classical in
/-- A helper owner acknowledges its own DFS record (as `TC.ta_ackH`). -/
theorem TC.an_ackH {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (c : Fin k) (h3 : (R.lt t c).mem.data.val = 3)
    (hs4 : (decode (R.lt t c).reg).stage = 4) (hm0 : (decode (R.lt t c).reg).mode = 0)
    (hlh : R.lab c = (decode (R.lt t c).reg).head)
    (hlen : ((TC.msAt R t c).filter (fun v => [4].contains v.r.stage)).length =
      (decode (R.lt t c).reg).gsz)
    (htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t c).reg).dtgt) :
    TC.AnT R t home c (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).oreg := by
  have hmem : IsMember R t c := Or.inr h3
  have hM2 := h.recd.2 c c hmem hs4 hm0 rfl hlh (Or.inr hmem) htk
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  have hnA : ¬ TC.Acked R t c := TC.ta_notAcked R t c c rfl hlh (Or.inr hmem) htk
  have hk4 : (decode (R.lt t c).reg).dkind = 1 ∨ (decode (R.lt t c).reg).dkind = 2 ∨
      (decode (R.lt t c).reg).dkind = 3 ∨ (decode (R.lt t c).reg).dkind = 6 := by
    generalize decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz = d at hM2 hXk
    have ek : (decode (R.lt t c).reg).dkind = d.kind := congrArg Reg.dkind hM2
    rw [ek]; exact hXk
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t c).reg).gsz := by
    rcases hk4 with e | e | e | e
    · exact (h.count c ⟨hmem, hs4, hm0, Or.inl e⟩).2 hnA
    · exact (h.count c ⟨hmem, hs4, hm0, Or.inr (Or.inl e)⟩).2 hnA
    · exact (h.count c ⟨hmem, hs4, hm0, Or.inr (Or.inr e)⟩).2 hnA
    · exact h.grp.2 c hmem hs4 hm0 e hnA
  have hall0 := TC.ta_allDec R t c _ hmem hs4 hcard hlen
  have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4 ∧
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c := by
    intro j hj
    obtain ⟨p, s⟩ := hall0 j hj
    obtain ⟨gm, gh⟩ := h.grp.1 c j hmem hs4 hm0 hk4 hnA hj p
    exact ⟨p, s, gm, gh.trans hlh.symm⟩
  obtain ⟨o', ho', -, hh⟩ := h.mode.1 c hmem hm0
  have hoc : o' = c := R.hlab (ho'.trans hlh.symm)
  rw [hoc] at hh
  have homeC : home c = R.pos t c := by simpa [TC.baseOf, hs4] using hh
  exact TC.an_ackCore R h c c (Or.inr h3) homeC hmem hs4 hm0 rfl hlh.symm htk hall

/-! ## One round -/

set_option maxHeartbeats 1000000 in
/-- **The clause for an owner at round `t + 1`.** -/
theorem TC.an_main {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3) :
    TC.AnT R (t + 1) (TC.nextHome R (t + 1) home) c (decode (R.lt (t + 1) c).reg) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsh : ∀ a, TC.TreeAg R t a →
      TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a = home a :=
    fun a ha => ⟨(TC.tree_keep R hroot hinit ht h a ha).1,
      (TC.tree_keep R hroot hinit ht h a ha).2.2.2.2.2.2.1⟩
  have hrole : ∀ i, (R.lt t i).mem.data.val = 1 ∨ (R.lt t i).mem.data.val = 2 ∨
      (R.lt t i).mem.data.val = 3 := by
    intro i
    have := hne i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    omega
  have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  -- `c` is a tree agent at `t`
  have hTc : TC.TreeAg R t c := by
    by_contra hn
    have hT1 : TC.TreeAg R (t + 1) c := by
      rcases h13 with h1 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h3)
    obtain ⟨hD, -⟩ := TC.tree_fresh R hroot hinit ht h c hT1 hn
    have h2 : (R.lt t c).mem.data.val = 2 := by
      rcases hrole c with e | e | e
      · exact absurd (Or.inl e) hn
      · exact e
      · exact absurd (Or.inr (Or.inl e)) hn
    have h3' : (R.lt (t + 1) c).mem.data.val = 3 := by
      rcases h13 with e | e
      · rcases hD.1 with e' | e'
        · rw [e] at e'; exact absurd e' (by decide)
        · rw [e] at e'; exact absurd e' (by decide)
      · exact e
    by_cases ha : c ∈ R.act t
    · obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
      have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
        rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
      have hro := TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      rw [hstep] at hro
      have hr2 : (viewOf (R.lt t c)).role = 2 := h2
      rw [hr2, ← hrol, h3'] at hro
      rcases hro with e | e <;> exact absurd e (by decide)
    · obtain ⟨-, hl⟩ := R.hidle t c ha
      rw [hl, h2] at h3'
      exact absurd h3' (by decide)
  have hAt := TC.an_tree R h c (by
    rcases hTc with e | e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr e)
  have hc' := (hsh c hTc).2
  by_cases ha : c ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t c ha
    rw [hl]
    exact TC.an_shift R c hAt hc' hsh
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨e1, e2, e3⟩ := TC.an_fin hdec
  have fin : ∀ r, TC.AnT R t home c r → TC.AF out.reg r →
      TC.AnT R (t + 1) (TC.nextHome R (t + 1) home) c (decode (R.lt (t + 1) c).reg) :=
    fun r hr hf => TC.an_shift R c (TC.an_min R c (TC.an_af R c hr hf) e1 e2 e3) hc' hsh
  rcases hrole c with hr1 | h2 | h3
  · have hstep : stepSettled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 1 from hr1]
    have hS := TC.an_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hS
    rcases hS with hf | ⟨g0, hg0, hdecs, htick, hg0st, hf⟩
    · exact fin _ hAt hf
    · exact fin _ (TC.an_ackS R h c hr1 g0 hg0 hdecs htick hg0st) hf
  · have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
    have hM := TC.an_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hM
    rcases hM with ⟨hf, -⟩ | ⟨hro, -⟩ | ⟨-, -, -, hr3, -⟩
    · exact fin _ hAt hf
    · exfalso
      have e : (R.lt (t + 1) c).mem.data.val = 2 := by rw [hrol, hro]; exact h2
      rcases h13 with e' | e' <;> (rw [e] at e'; exact absurd e' (by decide))
    · exfalso
      have e : (R.lt t c).mem.data.val = 3 := hr3
      rw [h2] at e
      exact absurd e (by decide)
  · have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 3 from h3]
    have hM := TC.an_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hM
    rcases hM with ⟨hf, -⟩ | ⟨hro, hs, hdk, hdn, -⟩ | ⟨hs4, hm0, hlh, -, hlen, htk, hreg⟩
    · exact fin _ hAt hf
    · exfalso
      obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
      have hlabk := R.hlabk c
      have hD1 : TC.DesigF R (t + 1) c := by
        refine ⟨Or.inr (by rw [hrol, hro]; exact h3), ?_, ?_, ?_⟩
        · rw [e_stage, hs]; exact TC.an_me (by omega)
        · rw [e_dkind, hdk]; exact TC.an_me (by omega)
        · rw [e_dnew, hdn, hlabi]; exact TC.an_me (by omega)
      have hDt := ((TC.tree_keep R hroot hinit ht h c hTc).2.2.2.2.2.2.2 hD1).1
      exact h.homes.2.2.2 c hDt (h.homes.2.1 c (Or.inr h3))
    · have hlh' : R.lab c = (decode (R.lt t c).reg).head := by rw [← hlabi]; exact hlh
      have hms : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem =
          TC.msAt R t c := rfl
      have hgz : (viewOf (R.lt t c)).r.gsz = (decode (R.lt t c).reg).gsz := rfl
      rw [hms, hgz] at hreg hlen
      have hs4' : (decode (R.lt t c).reg).stage = 4 := hs4
      have hm0' : (decode (R.lt t c).reg).mode = 0 := hm0
      have htk' : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t c).reg).dtgt := htk
      have hA := TC.an_ackH R h c h3 hs4' hm0' hlh' hlen htk'
      rw [← hreg] at hA
      exact fin _ hA ⟨rfl, rfl, rfl⟩

/-- **`AnchorsOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.anchors_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.AnchorsOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro c h13
  have hA := TC.an_main R hroot hinit ht h c h13
  exact ⟨hA.1, hA.2.1⟩

/-- **`DesigAnchOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.desigAnch_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DesigAnchOk R (t + 1) := by
  intro c hD
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hT1 : TC.TreeAg R (t + 1) c := Or.inr (Or.inr hD)
  by_cases hT : TC.TreeAg R t c
  · obtain ⟨hDt, -, hreg⟩ := (TC.tree_keep R hroot hinit ht h c hT).2.2.2.2.2.2.2 hD
    rw [hreg]
    exact h.dan c hDt
  obtain ⟨-, -, o, -, -, -, hpar, hpAt, hdp, hpP, -, -⟩ :=
    TC.tree_fresh R hroot hinit ht h c hT1 hT
  have h2 : (R.lt t c).mem.data.val = 2 := by
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    rcases (by omega : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 2 ∨
        (R.lt t c).mem.data.val = 3) with e | e | e
    · exact absurd (Or.inl e) hT
    · exact e
    · exact absurd (Or.inr (Or.inl e)) hT
  have ha : c ∈ R.act t := by
    by_contra ha
    obtain ⟨-, hl⟩ := R.hidle t c ha
    apply hT
    unfold TC.TreeAg
    unfold TC.DesigF IsMember at hD ⊢
    rw [hl] at hD
    exact Or.inr (Or.inr hD)
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
  have hM := TC.an_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep] at hM
  obtain ⟨e_par, e_pAt, e_pPort, -, -, -, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
  obtain ⟨e_fLab, e_aPort, e_loop0⟩ := TC.an_fin hdec
  have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hlk := R.hlabk c
  have hlo := R.hlabk o
  rcases hM with ⟨-, hb⟩ | ⟨-, -, -, -, h0, hf, hap⟩ | ⟨-, -, -, hr3, -⟩
  · exfalso
    obtain ⟨-, hDs, hDk, hDn⟩ := hD
    have s4 : out.reg.stage = 4 := by rw [e_stage] at hDs; omega
    have k2 : out.reg.dkind = 2 := by rw [e_dkind] at hDk; omega
    have n1 : out.reg.dnew = (viewOf (R.lt t c)).lab + 1 := by
      rw [e_dnew] at hDn; rw [hlabi]; omega
    obtain ⟨b1, b2, b3⟩ := hb s4 k2 n1
    exact hT (Or.inr (Or.inr ⟨Or.inl h2, b1, b2, by rw [← hlabi]; exact b3⟩))
  · have hdeg := R.G.degree_le (R.pos t c)
    have hrv := TC.an_rev_le (R.G.rev (R.pos t c)) (decode (R.lt (t + 1) c).reg).dport
    have oP : out.reg.pPort = (decode (R.lt (t + 1) c).reg).pPort := by
      rw [hpP] at e_pPort ⊢; omega
    have oPar : out.reg.par = (decode (R.lt (t + 1) c).reg).par := by
      rw [hpar] at e_par ⊢; omega
    have oPAt : out.reg.pAt = (decode (R.lt (t + 1) c).reg).pAt := by
      rw [hpAt] at e_pAt ⊢; omega
    refine ⟨by rw [e_loop0, h0]; simp, ?_, ?_⟩
    · rw [e_fLab, hf, oP, oPar]
      split_ifs <;> omega
    · rw [e_aPort, hap, oP, oPAt]
      split_ifs <;> omega
  · exfalso
    have e : (R.lt t c).mem.data.val = 3 := hr3
    rw [h2] at e
    exact absurd e (by decide)

/-- **`Loop0Ok` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.loop0_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.Loop0Ok R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro c h13 h0 hd hm
  exact (TC.an_main R hroot hinit ht h c h13).2.2 h0 hd hm

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
