module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCnt
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfsStopClosedInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeBPrime

@[expose] public section

/-!
# Runs of `rootedRule`: the port-`0` neighbours of helpers' homes are visited (hub task 4095 split)

Two clauses needed for the Can-Vacate clause Q3 (`CI.Q3`, `Run/ChargeCnt.lean`; its one-round step
`CI.q3_succ`, `Run/ChargeQ3.lean`). Both are stated with the intrinsic home `FF.HomeAt` (the node where
the helper was last settled), not with a ghost home.

* `CI.Q3S`: every node whose port `0` enters the home of a helper `a` of `f`-depth `2` (the anchor of `a`
  is itself a helper) is visited. Finding of #4443 (17 Dec, accepted by the coordinator).
* `CI.Q3H`: every node whose port `0` enters the home of a helper `a` with `opn = 0` is visited. The
  companion clause of the #4443 finding.

They hold on every round after the start phase while an unsettled agent exists. Simulation (hub task
4095, lane 2, 17 Dec 2026, `ownscratch/lane2/4095/Sim2.lean` = `ownscratch/lane3/4443/S.lean` plus checks;
Rule copy identical to the library file): random loop-free graphs, k = 4..20, 10 seeds, schedules 0-3,
680 runs, every round with an unsettled agent: `CI.Q3S` and `CI.Q3H` 0 violations.

Hand argument (#4443 notes): an owner `a` turns helper only by vacating (`decideDfs`, Rule l.452-506,
`vacOK` l.433) with `dep = 0` and a parent. If its anchor `b` is a helper, `depthL (lab b) ≥ 1`, so `vacOK`
forces `ehL = b2n opn = 0`: no `R0` port of `home a` at an index at least the forward index (kind 2) or in
the batch (kind 3), by the probe order (`probeOrder`, Alg. 4). `R0` ports below `ptr` lead to visited nodes
(`CL.Inv.ptr`, `Run/MacroMoveDfsStopClosedInv.lean`); ports of the current batch are resolved, hence
visited (probe facts of `TC.Cert`); the parent port leads to the visited home of the parent. The same
argument with `opn = 0` gives `CI.Q3H` at the vacating round. When the anchor `b` vacates while `a` is
already a helper, `vacOK` gives `1 + ehL a ≤ ehL b ≤ 1`, so `opn a = 0` and `CI.Q3H` gives `CI.Q3S`.
Helpers keep their home, `fLab` and `opn` in mode `0` (`FF.ch_cls`), and visited nodes stay visited.
Tools: `CL.inv_all` / `CL.cert_from` for the certificate and `CL.Inv` at every round, `BP.aux_all`
(`Run/ChargeBPrime.lean`) as a model of an internal induction from `t0`, `FF.lf_q_succ` for homes.

Proof as formalised. `CL.inv_all` needs side hypotheses (`hgroup`, `howner`, `hprior`) that are not
available unconditionally, so the clause "probe entries below `ptr` are visited" is replaced by the
invariant `Q.PV`, proved here for the owners that matter: a settled agent with a parent and `dep = 0`
has only made batch decisions (kinds `2` and `3` set `dep := 1`, a port-`0` loop is excluded by `hloop`),
so every probe entry below its `ptr` was resolved in an earlier batch and is visited (`Q.pv_all`, from
`cl_probe_visited` and `cl_decideDfs_branches`). A vacating owner (`Q.vacVis`): its `R0` neighbour `v`
(`Q.r0`: port `q` of the home with reverse port `0`) is its parent's home, or a probe entry `j`; below
`ptr` by `Q.PV`; in a kind-`3` decision the batch covers `[ptr, len)` (`Q.k3`) and every probe resolved;
in a kind-`2` decision, `j` below the forward index `i` lies in the batch (`TC.JobsExact`) and is resolved
by the minimality of `i`, while `j ≥ i` means `opn = true` (`Q.dd2`): the new `opn` is `1` (against
`CI.Q3H`) and `vacOK` passed with `opn = true` (against a helper anchor, `depthL ≥ 1`). A helper keeps
`opn` (`Q.opn_keep`: it never becomes a designee and, with `dep = 1`, its own acknowledgement keeps `opn`).

| source | Lean name | status |
|---|---|---|
| (definitions) port-`0` neighbours of depth-2 helpers and of closed helpers are visited | `CI.Q3S`, `CI.Q3H` | DEFINED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (cf. Lemma 7 p. 18, Alg. 5): both clauses on every round with an unsettled agent | `CI.q3s_all` | PROVED |
| ours: one step of a member and of a helper keeps `opn` | `Q.om_step`, `Q.opn_keep` | PROVED |
| ours: decision facts (`opn`, `par`, `dep` of a vacating owner, kind-`3` coverage, kind-`2` openness) | `Q.dd_opn`, `Q.dd_par`, `Q.vac_dep`, `Q.k3`, `Q.dd2` | PROVED |
| ours: one round of a settled agent with its owner fields | `Q.set_out`, `Q.ack2` | PROVED |
| ours: before its first departure every probe entry of an owner below `ptr` is visited | `Q.PV`, `Q.pv_succ`, `Q.pv_all` | PROVED |
| ours: the port-`0` neighbours of a vacating owner | `Q.r0`, `Q.vacVis` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
([Pattanayak2025OptimalAsync] p. 5 "simple graph").
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Q3S**: every node whose port `0` enters the home of a helper anchored at a helper is visited. -/
def CI.Q3S {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ a b (x v : Fin n) (p : Fin D), FF.HomeAt R t a x → (R.lt t b).mem.data.val = 3 →
    (decode (R.lt t a).reg).fLab = R.lab b + 2 → p.val = 0 → p.val < R.G.degree v →
    R.G.nbr v p = x → TC.Visited R t v

/-- **Q3H**: every node whose port `0` enters the home of a helper with `opn = 0` is visited. -/
def CI.Q3H {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ a (x v : Fin n) (p : Fin D), FF.HomeAt R t a x → (decode (R.lt t a).reg).opn = 0 →
    p.val = 0 → p.val < R.G.degree v → R.G.nbr v p = x → TC.Visited R t v

/-! ## Helpers: one step of a member keeps `opn`; facts on the DFS decision -/

theorem Q.setS_opn (r : Reg) (i q : ℕ) : (setS r i q).opn = r.opn := by
  unfold setS; split <;> rfl

theorem Q.walk_opn (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.opn = me.r.opn := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, Q.setS_opn]

theorem Q.exec_opn (me : View) : (execute me).reg.opn = me.r.opn := by
  unfold execute
  simp only []
  split_ifs <;> simp [homeOnly, clearDec, clearScout]

/-- The shapes of one step of a member for the field `opn`. -/
def Q.OM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  out.reg.opn = me.r.opn ∨
  (out.role = me.role ∧ out.reg.stage = 4 ∧ out.reg.dkind = 2 ∧ out.reg.dnew = me.lab + 1) ∨
  (me.r.stage = 4 ∧ me.role = 3 ∧
    out.reg = (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg)

theorem Q.om_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (h : (me.lab == me.r.head && me.role == 3 &&
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length == me.r.gsz &&
      me.r.tick != me.r.dtgt) = true) :
    Q.OM deg revN me os
      ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact Or.inr (Or.inr ⟨hs, h.1.1.2, rfl⟩)

theorem Q.om_fwd (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (d : Dec) (r' : Reg)
    (hc : (d.kind == 2 && me.lab + 1 == d.new) = true)
    (hr : r'.stage = 4 ∧ r'.dkind = d.kind ∧ r'.dnew = d.new) :
    Q.OM deg revN me os ⟨me.role, r', none⟩ := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact Or.inr (Or.inl ⟨rfl, hr.1, hr.2.1.trans hc.1, hr.2.2.trans hc.2.symm⟩)

theorem Q.om_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    Q.OM deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inl (Q.walk_opn deg revN me os)
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact Or.inl rfl
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split)
    all_goals (try split)
    all_goals first
        | (exfalso; omega)
        | exact Or.inl rfl
        | exact Or.inl (Q.exec_opn _)
        | exact Q.om_ack _ _ _ _ hS ‹_›
        | exact Q.om_fwd _ _ _ _ _ _ ‹_› ⟨rfl, rfl, rfl⟩
        | (left; simp [push, Q.setS_opn])
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl rfl
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl rfl
        | exact Or.inl (Q.exec_opn _)

theorem Q.dd_par (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.par = o.r.par ∧
    (decideDfs deg revN o ms G).oreg.pPort = o.r.pPort := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

theorem Q.dd_opn (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hV : ¬ (decideDfs deg revN o ms G).vac = true) :
    (decideDfs deg revN o ms G).oreg.opn = o.r.opn := by
  generalize hd : decideDfs deg revN o ms G = d at hV ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst hd; dsimp only; split <;> rfl
  · split at hd
    · split at hd
      · split at hd
        all_goals (subst hd; dsimp only at hV ⊢)
        all_goals first | rfl | exact ite_eq_right hV
      · subst hd; rfl
    · subst hd; dsimp only at hV ⊢
      exact ite_eq_right hV

theorem Q.vac_dep (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hv : (decideDfs deg revN o ms G).vac = true) :
    o.r.dep = 0 ∧ 0 < o.r.par := by
  generalize hd : decideDfs deg revN o ms G = d at hv
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst hd; dsimp only at hv; exact absurd hv (by decide)
  · split at hd
    · split at hd
      · split at hd
        · rename_i hp
          subst hd; dsimp only at hv
          have := (Bool.and_eq_true _ _).mp hv
          exact ⟨by simpa using this.1, by simpa using hp⟩
        · subst hd; dsimp only at hv; exact absurd hv (by decide)
      · subst hd; dsimp only at hv; exact absurd hv (by decide)
    · subst hd; dsimp only at hv
      have h1 := (Bool.and_eq_true _ _).mp hv
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      exact ⟨by simpa using h2.1, by simpa using h2.2⟩

theorem Q.k3 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 3) :
    (probeOrder deg revN o.r).length ≤ o.r.ptr + G := by
  generalize hd : decideDfs deg revN o ms G = d at hk
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst hd; dsimp only at hk; exact absurd hk (by decide)
  · split at hd
    · split at hd
      · assumption
      · subst hd; dsimp only at hk; exact absurd hk (by decide)
    · subst hd; dsimp only at hk; exact absurd hk (by decide)

theorem Q.dd2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) :
    ∃ i, (∃ m ∈ ms, 0 < m.r.job ∧ resolve ms m = none ∧ i = m.r.job - 1) ∧
      (∀ m ∈ ms, 0 < m.r.job → resolve ms m = none → i ≤ m.r.job - 1) ∧
      ((∃ j, i ≤ j ∧ j < (probeOrder deg revN o.r).length ∧
          revN ((probeOrder deg revN o.r).getD j 0) = 0) →
        (decideDfs deg revN o ms G).vac = true →
        (decideDfs deg revN o ms G).oreg.opn = 1 ∧
        vacOK (ms.filter (fun h => h.role == 3)) o.lab
          (decideDfs deg revN o ms G).oreg.fLab true = true) := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst hd; simp at hk
  · have hmemU : ∀ m ∈ ms, 0 < m.r.job → resolve ms m = none →
        m.r.job - 1 ∈ ((TC.prb ms).filter (fun e => e.2.isNone)).map (·.1) := by
      intro m hm hj hr
      refine List.mem_map.mpr ⟨(m.r.job - 1, none), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      exact List.mem_filterMap.mpr ⟨m, hm, by rw [ite_eq_left hj, hr]⟩
    split at hd
    · split at hd
      · split at hd <;> (subst hd; simp at hk)
      · subst hd; simp at hk
    · rename_i i0 is hU
      have hU' : ((TC.prb ms).filter (fun e => e.2.isNone)).map (·.1) = i0 :: is := hU
      have hle : ∀ x ∈ i0 :: is, is.foldl min i0 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact TC.foldl_min_le_init is x
        · exact TC.foldl_min_le_mem is i0 _ h'
      have hmi : is.foldl min i0 ∈ i0 :: is := by
        rcases TC.foldl_min_mem is i0 with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      refine ⟨is.foldl min i0, ?_, fun m hm hj hr => hle _ (hU' ▸ hmemU m hm hj hr), ?_⟩
      · rw [← hU'] at hmi
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hmi
        obtain ⟨he1, he2⟩ := List.mem_filter.mp he
        obtain ⟨m, hm, hj, rfl⟩ := TC.an_prb_mem he1
        exact ⟨m, hm, hj, Option.isNone_iff_eq_none.mp he2, heq.symm⟩
      · rintro ⟨j, h1, h2, h3⟩ hv
        have ho : (List.range (probeOrder deg revN o.r).length).any (fun j =>
            decide (is.foldl min i0 ≤ j) && revN ((probeOrder deg revN o.r).getD j 0) == 0) =
            true := by
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq]
          exact ⟨j, h2, h1, h3⟩
        subst hd
        dsimp only at hv ⊢
        rw [ho] at hv ⊢
        rw [hv]
        exact ⟨rfl, ((Bool.and_eq_true _ _).mp hv).2⟩


/-! ## One round of a helper keeps `opn` -/

theorem Q.opn_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h3 : (R.lt t c).mem.data.val = 3) (h3' : (R.lt (t + 1) c).mem.data.val = 3) :
    (decode (R.lt (t + 1) c).reg).opn = (decode (R.lt t c).reg).opn := by
  have hbd : (decode (R.lt t c).reg).opn = min (decode (R.lt t c).reg).opn (k + D + 8) := by
    have hf := TC.rm_fin D k (decode (R.lt t c).reg)
    rw [FF.ch_same R h c] at hf
    exact hf.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases ha : c ∈ R.act t
  swap
  · rw [(R.hidle t c ha).2]
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (h.basic.1 c) (h.basic.2.1 c)
  have hstep := (FF.ch_stepM R t c (Or.inr h3)).symm.trans hout
  have hM := Q.om_step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep] at hM
  have hfo : (finish D k out.reg).opn = min out.reg.opn (k + D + 8) :=
    (TC.rm_fin D k out.reg).2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hM with e | ⟨hro, hs, hdk, hdn⟩ | ⟨-, -, hreg⟩
  · rw [hdec, hfo, e]; exact hbd.symm
  · exfalso
    obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
    have hlabk := R.hlabk c
    have hlabi := FF.ch_lab R t c
    have hD1 : TC.DesigF R (t + 1) c := by
      refine ⟨Or.inr (by rw [hrol, hro]; exact h3), ?_, ?_, ?_⟩
      · rw [e_stage, hs]; exact TC.an_me (by omega)
      · rw [e_dkind, hdk]; exact TC.an_me (by omega)
      · rw [e_dnew, hdn, hlabi]; exact TC.an_me (by omega)
    have hTc := FF.ch_tree_t R hroot hinit ht h c (Or.inr h3')
    have hDt := ((TC.tree_keep R hroot hinit ht h c hTc).2.2.2.2.2.2.2 hD1).1
    exact h.homes.2.2.2 c hDt (h.homes.2.1 c (Or.inr h3))
  · have hdep : (viewOf (R.lt t c)).r.dep = 1 := h.hdep c h3
    have hnv : ¬ (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) ((viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
          isMem) (viewOf (R.lt t c)).r.gsz).vac = true := by
      intro hv
      have := (Q.vac_dep _ _ _ _ _ hv).1
      omega
    rw [hdec, hfo, hreg, Q.dd_opn _ _ _ _ _ hnv]
    exact hbd.symm

/-! ## One round of a settled agent, with the owner fields -/

/-- The owner fields of two registers agree. -/
def Q.Fld (r s : Reg) : Prop :=
  r.opn = s.opn ∧ r.ptr = s.ptr ∧ r.loop0 = s.loop0 ∧ r.par = s.par ∧ r.pPort = s.pPort ∧
    r.fLab = s.fLab ∧ r.dep = s.dep

/-- The owner fields of `r` are those of `s`, clamped at `B`. -/
def Q.FldM (r s : Reg) (B : ℕ) : Prop :=
  r.opn = min s.opn B ∧ r.ptr = min s.ptr B ∧ r.loop0 = min s.loop0 B ∧ r.par = min s.par B ∧
    r.pPort = min s.pPort B

theorem Q.set_out (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ ∨
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
      me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧ (stepSettled deg revN me os).move = none ∧
      Q.Fld (stepSettled deg revN me os).reg (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg ∧
      (((stepSettled deg revN me os).role = 1 ∧ (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).vac =
            false) ∨
        ((stepSettled deg revN me os).role = 3 ∧ (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).vac =
            true)) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        Or.inr ⟨rfl, hv⟩⟩
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨rfl, by simpa using hv⟩⟩
    · left; rfl

/-- **One round of a settled agent** (`BP.ack` with the node and the owner fields). -/
theorem Q.ack2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h1 : (R.lt t c).mem.data.val = 1) :
    ((R.lt (t + 1) c).mem.data.val = 1 ∧ decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg ∧
      R.pos (t + 1) c = R.pos t c) ∨
    ∃ w d, BP.Ack R t c w d ∧ R.pos (t + 1) c = R.pos t c ∧
      Q.FldM (decode (R.lt (t + 1) c).reg) d.oreg (k + D + 8) := by
  by_cases ha : c ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t c ha
    left; rw [hl]; exact ⟨h1, rfl, hp⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t c ha (h.basic.1 c) (h.basic.2.1 c)
  have hstep := (FF.ch_stepS R t c h1).symm.trans hout
  have hS := Q.set_out (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
  rw [hstep] at hS
  rcases hS with hk | ⟨g0, hg0, hlen, htk, hg4, hmv, hF, hro⟩
  · left
    rw [hk] at hdec hrol hpos
    exact ⟨hrol, hdec.trans (FF.ch_same R h c), by simpa [stepTo, toAct] using hpos⟩
  right
  obtain ⟨w, rfl, hw, hw4, hwm, hwh, hwp, hwt, hall4, hcard, hag⟩ :=
    cl_settled_ack_info R h c h1 g0 hg0 hlen htk hg4
  have hgz : (viewOf (R.lt t w)).r.gsz = (decode (R.lt t w).reg).gsz := rfl
  rw [hgz, hag] at hF hro
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hF
  obtain ⟨e1, e2, -⟩ := BP.fin hdec
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, fo, fl, fp, fpa, fpp, -⟩ := TC.rm_fin D k out.reg
  have hrec := h.recd.2 w c hw hw4 hwm hwp.symm hwh.symm (Or.inl h1) hwt
  rw [hwp] at hrec
  refine ⟨w, _, ⟨hw, fun j hj => ?_, rfl, fun j hj => ?_, by rw [e1, o7], by rw [e2, o6], ?_⟩,
    by rw [hmv] at hpos; simpa [stepTo, toAct] using hpos, ?_⟩
  · obtain ⟨hp, h4⟩ := hall4 j hj
    obtain ⟨-, hm, hh, -⟩ := h.group.2.1 w j hw hj hw4 h4
    have hh' := hh.symm.trans hwh
    refine ⟨hp, h4, hm.symm.trans hwm, hh', TC.ta_notAcked R t j c hp.symm hh'.symm (Or.inl h1) ?_⟩
    rw [← (BP.dr (h.sync.1 w j hw hw4 hj h4)).2.2.2.1]; exact hwt
  · obtain ⟨hp, h4⟩ := hall4 j hj
    obtain ⟨a1, a2, a3, -⟩ := BP.dr (h.sync.1 j w hj h4 hw hw4)
    obtain ⟨b1, b2, b3⟩ := BP.wd hrec
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
  · rw [hrol]; exact hro
  · rw [hdec]
    exact ⟨by rw [fo, o1], by rw [fp, o2], by rw [fl, o3], by rw [fpa, o4], by rw [fpp, o5]⟩

/-! ## Before its first departure every probe entry of an owner below `ptr` is visited -/

/-- **(PV)** a settled agent with a parent and `dep = 0` has visited every probe entry below `ptr`. -/
def Q.PV {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c, BP.Y R t c → ∀ idx, idx < (decode (R.lt t c).reg).ptr →
    idx < (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (decode (R.lt t c).reg)).length →
    TC.Visited R t (TC.mvP R.G (R.pos t c) ((probeOrder (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).getD idx 0))

theorem Q.card_lt {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred (fun j => P j ∧ Q j)] (i : α) (hi : P i) (hq : ¬ Q i) :
    (Finset.univ.filter (fun j => P j ∧ Q j)).card < (Finset.univ.filter P).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, by simp [hi], by simp [hq]⟩
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.1

theorem Q.pv_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hA : BP.Aux R t)
    (hP : Q.PV R t) : Q.PV R (t + 1) := by
  classical
  intro c hY idx hi hl
  obtain ⟨hc1, hcp, hcd⟩ := hY
  have hfin := TC.rm_fin D k (decode (R.lt t c).reg)
  rw [FF.ch_same R h c] at hfin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, b0, bp, bpar, bpP, -⟩ := hfin
  rcases BP.role h c with e | e | e
  · rcases Q.ack2 R h c e with ⟨-, er, ep⟩ | ⟨w, d, hk, ep, f1, f2, f3, f4, f5⟩
    · simp only [er, ep] at hi hl hcp hcd ⊢
      exact cl_visited_mono (hP c ⟨e, hcp, hcd⟩ idx hi hl)
    obtain ⟨p1, p2⟩ := Q.dd_par (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz
    rw [← hk.dec] at p1 p2
    have hpar' : (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par := by
      rw [f4, p1]; exact bpar.symm
    have hpP' : (decode (R.lt (t + 1) c).reg).pPort = (decode (R.lt t c).reg).pPort := by
      rw [f5, p2]; exact bpP.symm
    have hpt : 0 < (decode (R.lt t c).reg).par := hpar' ▸ hcp
    have hdep : (decode (R.lt t c).reg).dep = 0 := by
      have h2 := TC.hd_oreg (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz
      rw [← hk.dec] at h2
      have := hk.dep
      rw [hcd] at this
      rcases h2 with e2 | e2
      · rw [e2] at this; omega
      · change d.oreg.dep = (decode (R.lt t c).reg).dep at e2
        rw [e2] at this; omega
    have hl0 := BP.loop0 R hloop h c e
    have hdd := BP.dd (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz hl0 hpt
      (BP.noLF R hloop h c w d e hk)
    rw [← hk.dec] at hdd
    have hdep1 : d.oreg.dep ≠ 1 := by
      intro e1; have := hk.dep; rw [hcd, e1] at this; omega
    rcases hdd with ⟨hres, hk1, -, -, -⟩ | ⟨-, -, hd1, -⟩ | ⟨-, -, -, -, -, -, hd1, -⟩
    rotate_left
    · exact absurd hd1 hdep1
    · exact absurd hd1 hdep1
    have hbr := cl_decideDfs_branches (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz
    dsimp only at hbr
    rw [← hk.dec] at hbr
    have hPO : ∀ (lo : d.oreg.loop0 = (decode (R.lt t c).reg).loop0),
        probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (decode (R.lt (t + 1) c).reg) = probeOrder (R.G.degree (R.pos t c))
          (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg) := by
      intro lo
      exact cl_probeOrder_congr _ _ (by rw [f3, lo]; exact b0.symm) hpar' hpP'
    rw [ep] at hl ⊢
    have hYt : BP.Y R t c := ⟨e, hpt, hdep⟩
    rcases hbr with ⟨-, ⟨m, hm, hj, h0, hr⟩, -⟩ | ⟨-, hlo, hpo, -⟩ | ⟨-, -, hlo, hpo, -⟩ |
      ⟨-, -, -, hk2, -⟩
    · exact absurd ⟨m, hm, hj, h0, hr⟩ (BP.noLF R hloop h c w d e hk)
    · rw [hPO hlo] at hl ⊢
      have hi' : idx < (decode (R.lt t c).reg).ptr := by
        rw [f2, hpo] at hi; exact lt_of_lt_of_le hi (min_le_left _ _)
      exact cl_visited_mono (hP c hYt idx hi' hl)
    · rw [hPO hlo] at hl ⊢
      by_cases hlt : idx < (decode (R.lt t c).reg).ptr
      · exact cl_visited_mono (hP c hYt idx hlt hl)
      apply cl_visited_mono
      have hhome : home c = R.pos t c := (h.tree.1 c e).symm
      have hw4 := (hk.all w hk.mem).2.1
      have hwm := (hk.all w hk.mem).2.2.1
      have hcnt := (h.count w ⟨hk.mem, hw4, hwm, Or.inl ((hk.rcd w hk.mem).1.trans hk1)⟩).2
        (hk.all w hk.mem).2.2.2.2
      have hi2 : idx < (decode (R.lt t c).reg).ptr +
          (Finset.univ.filter (fun j => IsMember R t j)).card := by
        rw [f2, hpo] at hi
        have := lt_of_lt_of_le hi (min_le_left _ _)
        rw [hcnt]; exact this
      obtain ⟨m, hm, hjob, hvis⟩ := cl_probe_visited R t h w c hk.mem
        (fun j hj => ⟨(hk.all j hj).1.trans (hk.all w hk.mem).1.symm, (hk.all j hj).2.2.1,
          (hk.all j hj).2.2.2.1, Or.inr ⟨(hk.all j hj).2.1, (hk.all j hj).2.2.2.2⟩⟩)
        (by omega) hi2 (by rw [hhome]; exact hl)
      have := hvis (Option.isSome_iff_ne_none.mpr (hres m hm (by omega)))
      unfold CL.tgt at this
      rw [hhome] at this
      exact this
    · rw [hk1] at hk2; exact absurd hk2 (by decide)
  · obtain ⟨-, -, -, -, -, hptr, -⟩ := BP.settle R h c (Or.inl e) hc1
    have := (hA.des c ⟨(BP.settle2 R h c e hc1).1, e⟩).2
    rw [hptr, this] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · have := (BP.h_settle R h c e hc1).2.2.2
    omega

theorem Q.pv_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) :
    ∀ t, t0 ≤ t → Q.PV R t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rintro c ⟨h1, hp, -⟩
    exfalso
    rcases TC.init_cases R hinit c with ⟨-, -, e⟩ | ⟨-, e, -⟩
    · rw [e] at hp; exact absurd hp (lt_irrefl 0)
    · omega
  | succ t ht ih =>
    obtain ⟨home, disc, h⟩ := CL.cert_from R hroot hinit t ht
    exact Q.pv_succ R hloop h (BP.aux_all R hroot hinit hloop t ht).2 ih

/-! ## The port-`0` neighbours of a vacating owner -/

theorem Q.r0 {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v x : Fin n) (p : Fin D) (hp0 : p.val = 0) (hpd : p.val < G.degree v) (hx : G.nbr v p = x) :
    ∃ q, q < G.degree x ∧ TC.mvP G x q = v ∧ sh_revOf (G.rev x) q = 0 := by
  subst hx
  have hq := G.rev_valid v p hpd
  have hb : G.nbr (G.nbr v p) (G.rev v p) = v := G.rev_spec v p hpd
  refine ⟨(G.rev v p).val, hq, by rw [← cl_nbr_eq_mvP]; exact hb, ?_⟩
  have hr := G.rev_valid (G.nbr v p) (G.rev v p) hq
  rw [hb] at hr
  have hs := G.rev_spec (G.nbr v p) (G.rev v p) hq
  rw [hb] at hs
  show (if h : (G.rev v p).val < D then (G.rev (G.nbr v p) ⟨(G.rev v p).val, h⟩).val else 0) = 0
  rw [dite_eq_left (G.rev v p).isLt]
  simp only [Fin.eta]
  by_contra hne
  apply G.nbr_inj v _ p hr hpd _ hs
  intro e
  apply hne
  rw [e]; exact hp0

theorem Q.eh_ge (H : List View) (f ℓ op : ℕ) : op ≤ ehL H (f + 1) ℓ op := by
  rw [ehL.eq_2]
  exact (FF.ch_foldl_ge (fun h => min 3 (1 + ehL H f h.lab h.r.opn)) _ op).1

/-- **The port-`0` neighbours of a vacating owner** are visited, unless the forward decision leaves
an open entry entered by port `0` (then the new `opn` is `1`, and the vacating test passed with
`opn = true`). -/
theorem Q.vacVis {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hP : Q.PV R t)
    (c w : Fin k) (d : Dec) (h1 : (R.lt t c).mem.data.val = 1) (hk : BP.Ack R t c w d)
    (hv : d.vac = true) (v : Fin n) (p : Fin D) (hp0 : p.val = 0) (hpd : p.val < R.G.degree v)
    (hx : R.G.nbr v p = R.pos t c) :
    TC.Visited R t v ∨ (d.kind = 2 ∧ d.oreg.opn = 1 ∧
      vacOK ((TC.msAt R t w).filter (fun h => h.role == 3)) (viewOf (R.lt t c)).lab
        d.oreg.fLab true = true) := by
  classical
  have hvd := Q.vac_dep (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz (hk.dec ▸ hv)
  change (decode (R.lt t c).reg).dep = 0 ∧ 0 < (decode (R.lt t c).reg).par at hvd
  have hhome : home c = R.pos t c := (h.tree.1 c h1).symm
  have hl0 := BP.loop0 R hloop h c h1
  obtain ⟨q, hq, hqv, hqr⟩ := Q.r0 R.G v (R.pos t c) p hp0 hpd hx
  by_cases hqp : q = (decode (R.lt t c).reg).pPort
  · left
    obtain ⟨a, -, ha13, -, hpa⟩ := h.tree.2.2.1 c (Or.inl h1) hvd.2
    rw [← hqv, hqp, ← hhome, ← hpa]
    exact h.homes.2.1 a ha13
  have hmem := cl_mem_probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (decode (R.lt t c).reg) q hq (fun _ => hqp)
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
  have hjq : (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (decode (R.lt t c).reg)).getD j 0 = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hje]
  rw [← hqv, ← hjq]
  by_cases hjp : j < (decode (R.lt t c).reg).ptr
  · left; exact hP c ⟨h1, hvd.2, hvd.1⟩ j hjp hj
  have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t w ∧
      (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab c ∧
      ((decode (R.lt t j).reg).stage = 3 ∨
        ((decode (R.lt t j).reg).stage = 4 ∧ ¬ TC.Acked R t j)) :=
    fun j hj => ⟨(hk.all j hj).1.trans (hk.all w hk.mem).1.symm, (hk.all j hj).2.2.1,
      (hk.all j hj).2.2.2.1, Or.inr ⟨(hk.all j hj).2.1, (hk.all j hj).2.2.2.2⟩⟩
  have hcnt : ∀ (hd : d.kind = 1 ∨ d.kind = 2 ∨ d.kind = 3),
      (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t w).reg).gsz :=
    fun hd => (h.count w ⟨hk.mem, (hk.all w hk.mem).2.1, (hk.all w hk.mem).2.2.1,
      (hk.rcd w hk.mem).1 ▸ hd⟩).2 (hk.all w hk.mem).2.2.2.2
  have hdd := BP.dd (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz hl0 hvd.2
    (BP.noLF R hloop h c w d h1 hk)
  rw [← hk.dec] at hdd
  rcases hdd with ⟨-, -, hv0, -⟩ | ⟨hres, hk3, -, -, -⟩ | ⟨-, -, -, hk2, -⟩
  · rw [hv] at hv0; exact absurd hv0 (by decide)
  · left
    have hlen := Q.k3 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz (hk.dec ▸ hk3)
    change (probeOrder _ _ (decode (R.lt t c).reg)).length ≤
      (decode (R.lt t c).reg).ptr + (decode (R.lt t w).reg).gsz at hlen
    obtain ⟨m, hm, hjob, hvis⟩ := cl_probe_visited R t h w c hk.mem hall (idx := j) (by omega)
      (by rw [hcnt (Or.inr (Or.inr hk3))]; omega) (by rw [hhome]; exact hj)
    have := hvis (Option.isSome_iff_ne_none.mpr (hres m hm (by omega)))
    unfold CL.tgt at this
    rw [hhome] at this
    exact this
  · have hdd2 := Q.dd2 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz (hk.dec ▸ hk2)
    rw [← hk.dec] at hdd2
    obtain ⟨i, ⟨m0, hm0, hj0, hr0, hi0⟩, hmin, hopn⟩ := hdd2
    by_cases hij : i ≤ j
    · right
      refine ⟨hk2, hopn ⟨j, hij, hj, ?_⟩ hv⟩
      show sh_revOf (R.G.rev (R.pos t c))
        ((probeOrder _ _ (decode (R.lt t c).reg)).getD j 0) = 0
      rw [hjq]; exact hqr
    left
    obtain ⟨j0, hj0M, -, rfl⟩ := TC.ta_member_at R t w m0 hm0
    obtain ⟨-, h4, hm0', hh, hnA⟩ := hk.all j0 hj0M
    have hx := h.jobx j0 c hj0M hm0' (Or.inr (Or.inr (Or.inr ⟨h4, hnA⟩))) hh.symm
    rw [hhome] at hx
    have hrank := Q.card_lt (fun j => IsMember R t j) (fun j => R.lab j < R.lab j0) j0 hj0M
      (lt_irrefl _)
    have hiB : i < (decode (R.lt t c).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j)).card := by
      by_cases hlt : (decode (R.lt t c).reg).ptr +
          (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab j0)).card <
          (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (decode (R.lt t c).reg)).length
      · have e := hx.1 hlt
        change (decode (R.lt t j0).reg).job = _ at e
        change i = (decode (R.lt t j0).reg).job - 1 at hi0
        omega
      · have e := hx.2 (by omega)
        change 0 < (decode (R.lt t j0).reg).job at hj0
        omega
    obtain ⟨m, hm, hjob, hvis⟩ := cl_probe_visited R t h w c hk.mem hall (idx := j) (by omega)
      (by omega) (by rw [hhome]; exact hj)
    have hs : (resolve (TC.msAt R t w) m).isSome = true := by
      rw [Option.isSome_iff_ne_none]
      intro hn
      have := hmin m hm (by omega) hn
      omega
    have := hvis hs
    unfold CL.tgt at this
    rw [hhome] at this
    exact this

/-- **Q3S and Q3H on every round with an unsettled agent** after the start phase. -/
theorem CI.q3s_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → CI.Uns R t → CI.Q3S R t ∧ CI.Q3H R t := by
  have hA := BP.aux_all R hroot hinit hloop
  have hPV := Q.pv_all R hroot hinit hloop
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    have hn3 : ∀ a, (R.lt t0 a).mem.data.val ≠ 3 := by
      intro a; rcases TC.init_cases R hinit a with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
    exact ⟨fun a _ _ _ _ ha => absurd ha.1 (hn3 a), fun a _ _ _ ha => absurd ha.1 (hn3 a)⟩
  | succ t ht ih =>
    intro hU'
    obtain ⟨hS, hH⟩ := ih (CI.uns_back R hroot hinit t ht hU')
    obtain ⟨home, disc, h⟩ := CL.cert_from R hroot hinit t ht
    have hC := (hA t ht).1
    have hC' := (hA (t + 1) (by omega)).1
    have hP := hPV t ht
    have hHome : ∀ a x, FF.HomeAt R (t + 1) a x → (R.lt t a).mem.data.val = 3 →
        FF.HomeAt R t a x := by
      rintro a x ⟨-, s, hs, hset, hno⟩ h3
      have hst : s < t := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | h'
        · exact h'
        · subst h'; have := hset.1; omega
      exact ⟨h3, s, hst, hset, fun u hu1 hu2 => hno u hu1 (by omega)⟩
    have hHome1 : ∀ a x, FF.HomeAt R (t + 1) a x → (R.lt t a).mem.data.val = 1 →
        x = R.pos t a := by
      rintro a x ⟨-, s, hs, hset, hno⟩ h1
      have hst : s = t := by
        by_contra hne
        exact hno t (by omega) (by omega) h1
      subst hst; exact hset.2.symm
    have hcls : ∀ a, (R.lt (t + 1) a).mem.data.val = 3 →
        ((R.lt t a).mem.data.val = 3 ∧
          (decode (R.lt (t + 1) a).reg).fLab = (decode (R.lt t a).reg).fLab) ∨
        ((R.lt t a).mem.data.val = 1 ∧ ∃ w d, BP.Ack R t a w d ∧ d.vac = true ∧
          Q.FldM (decode (R.lt (t + 1) a).reg) d.oreg (k + D + 8)) := by
      intro a ha3
      rcases FF.ch_cls R hroot hinit ht h hC.1 a (Or.inr ha3) with ⟨-, ef, e3⟩ | ⟨e1, -⟩
      · exact Or.inl ⟨e3 ha3, ef⟩
      · right
        refine ⟨e1, ?_⟩
        rcases Q.ack2 R h a e1 with ⟨e, -⟩ | ⟨w, d, hk, -, F⟩
        · rw [e] at ha3; exact absurd ha3 (by decide)
        · rcases hk.out with ⟨e, -⟩ | ⟨-, hv⟩
          · rw [e] at ha3; exact absurd ha3 (by decide)
          · exact ⟨w, d, hk, hv, F⟩
    have hinH : ∀ b w d y, BP.Ack R t b w d → (R.lt t y).mem.data.val = 3 →
        viewOf (R.lt t y) ∈ (TC.msAt R t w).filter (fun h => h.role == 3) := by
      intro b w d y hk hy
      refine List.mem_filter.mpr ⟨BP.mem_ms R t w y (Or.inr hy)
        ((hk.all y (Or.inr hy)).1.trans (hk.all w hk.mem).1.symm), ?_⟩
      show ((R.lt t y).mem.data.val == 3) = true
      simp [hy]
    have qH : CI.Q3H R (t + 1) := by
      intro a x v p hax hop hp0 hpd hx
      rcases hcls a hax.1 with ⟨h3, -⟩ | ⟨h1, w, d, hk, hv, F⟩
      · rw [Q.opn_keep R hroot hinit ht h a h3 hax.1] at hop
        exact cl_visited_mono (hH a x v p (hHome a x hax h3) hop hp0 hpd hx)
      · obtain rfl := hHome1 a x hax h1
        rcases Q.vacVis R hloop h hP a w d h1 hk hv v p hp0 hpd hx with hvis | ⟨-, ho, -⟩
        · exact cl_visited_mono hvis
        · exfalso
          rw [F.1, ho] at hop
          omega
    refine ⟨?_, qH⟩
    intro a b x v p hax hb3 hfa hp0 hpd hx
    rcases hcls a hax.1 with ⟨h3, ef⟩ | ⟨h1, w, d, hk, hv, -⟩
    · have hHt := hHome a x hax h3
      have hfa' : (decode (R.lt t a).reg).fLab = R.lab b + 2 := ef ▸ hfa
      rcases hcls b hb3 with ⟨hb3t, -⟩ | ⟨-, w, d, hk, hv, -⟩
      · exact cl_visited_mono (hS a b x v p hHt hb3t hfa' hp0 hpd hx)
      · apply cl_visited_mono
        refine hH a x v p hHt ?_ hp0 hpd hx
        obtain ⟨op, hop⟩ := FF.ch_dd_vac (R.G.degree (R.pos t b)) (sh_revOf (R.G.rev (R.pos t b)))
          (viewOf (R.lt t b)) (TC.msAt R t w) (decode (R.lt t w).reg).gsz (hk.dec ▸ hv)
        have hvc := (FF.ch_vac _ _ _ _ hop).2
        have hge : min 3 (1 + ehL ((TC.msAt R t w).filter (fun h => h.role == 3)) 2
            (viewOf (R.lt t a)).lab (viewOf (R.lt t a)).r.opn) ≤
            ehL ((TC.msAt R t w).filter (fun h => h.role == 3)) 3 (viewOf (R.lt t b)).lab
              (b2n op) :=
          FF.ch_eh_ge _ 2 _ _ (viewOf (R.lt t a)) (hinH b w d a hk h3)
            (by show (decode (R.lt t a).reg).fLab = _; rw [FF.ch_lab]; exact hfa')
        have h0 : (decode (R.lt t a).reg).opn ≤ ehL ((TC.msAt R t w).filter (fun h => h.role == 3))
            2 (viewOf (R.lt t a)).lab (viewOf (R.lt t a)).r.opn := Q.eh_ge _ 1 _ _
        omega
    · obtain rfl := hHome1 a x hax h1
      rcases Q.vacVis R hloop h hP a w d h1 hk hv v p hp0 hpd hx with hvis | ⟨-, -, hvac⟩
      · exact cl_visited_mono hvis
      exfalso
      have hlb := R.hlabk b
      have hF : d.oreg.fLab = R.lab b + 2 := by
        have := hk.flab; rw [hfa] at this; omega
      have hb3t : (R.lt t b).mem.data.val = 3 := by
        rcases hcls b hb3 with ⟨e, -⟩ | ⟨-, w', d', hk', -⟩
        · exact e
        · exfalso
          have e1 := (hk.all w hk.mem).2.2.2.1
          have e2 := (hk'.all w hk.mem).2.2.2.1
          have : b = a := R.hlab (e2.symm.trans e1)
          subst this
          exact hC'.2.1 _ _ _ hax.1 hfa.symm hax.1 hfa.symm hax.1
      have hdl : 1 ≤ depthL ((TC.msAt R t w).filter (fun h => h.role == 3)) 3 (R.lab b) :=
        FF.ch_dl_pos _ 2 (R.lab b) (viewOf (R.lt t b)) (hinH _ w d b hk hb3t) (FF.ch_lab R t b)
      have hvc := (FF.ch_vac _ _ _ _ hvac).2
      rw [hF, Nat.add_sub_cancel] at hvc
      have heh : b2n true ≤ ehL ((TC.msAt R t w).filter (fun h => h.role == 3)) 3
          (viewOf (R.lt t a)).lab (b2n true) := Q.eh_ge _ 2 _ _
      have hb1 : b2n true = 1 := rfl
      omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
