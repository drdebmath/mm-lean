module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeCnt
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeBPrime

@[expose] public section

/-!
# Runs of `rootedRule`: count (A) and DecDep after one round (hub task 4095 split)

One-round preservation for the joint charge invariant `CI.Joint` (`Run/ChargeCnt.lean`), used by
`CI.inv_all_of_step` and `rootedRule_chargeOk` in `Run/ChargeInv.lean`. Hypotheses: a graph without
self-loops (`hloop`; with `TC.Loop0Ok` it gives `loop0 = 0`), the traversal certificate `TC.Cert` and the
helper chains `FF.ChainOk` at `t`, the whole joint invariant at `t`, and an unsettled agent at `t` and at
`t + 1`. Restub of 17 Dec (coordinator ruling on the #4441 finding; statements unchanged, `CI.cntA_succ` and the `CA.*` lemmas kept): the missing clause HeadDep (a settled agent with a parent and `dep = 0` is the head of every DFS-mode member, or the `dhead` of an acknowledged member in `DEC`) is the proved run invariant `BP.Aux.at_` of `BP.aux_all` (`Run/ChargeBPrime.lean`, #4442, done), available at every round `t ≥ t0` from `hroot hinit hloop`, with `BP.Aux.des` and `BP.Aux.ret`. With it the dep-0 settled agent is the acknowledging owner, whose decision is the designee's kind-2 record (OwnMode J1, RecOk M2, `TC.ack_agree`), so its `oreg.dep = 1`. Route (coordinator ruling): the clauses through `FF.ch_cls`, `FF.ch_settled`, `FF.ch_m4d`, `FF.ch_exec`; a new settled agent comes from `execute` (`homeOnly` of the designee record: `par = o.lab + 1`, `dep = 0`); `decideDfs` writes `dep := 1` into the owner record at the acknowledgement, before the designee may execute (`TC.DecSyncOk`, `TC.Acked`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (cf. Lemma 7 p. 18, Alg. 5): count (A) after one round | `CI.cntA_succ` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (cf. Lemma 7 p. 18, Alg. 5): DecDep after one round | `CI.decDep_succ` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
([Pattanayak2025OptimalAsync] p. 5 "simple graph").
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- An unsettled member keeps its `dep` or writes `0` (a member that settles excepted). -/
theorem CA.dep_mem2 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hr : me.role = 2) :
    (stepMember deg revN me os).role = 1 ∨ (stepMember deg revN me os).reg.dep = me.r.dep ∨
      (stepMember deg revN me os).reg.dep = 0 := by
  unfold stepMember
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inr (Or.inl (TC.hd_walk _ _ _ _))
    | (rcases TC.hd_exec me with h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h))
    | exact Or.inr (Or.inr rfl)
    | exact Or.inr (Or.inl rfl)
    | (right; left; simp [push, TC.hd_setS]; done)
    | (exfalso; simp_all)

/-- A DFS-mode member in `DEC` that settles has read the tick of the owner of its head equal to its `dtgt`. -/
theorem CA.exec_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 4)
    (hm : me.r.mode = 0) (hr : me.role = 2) (h1 : (stepMember deg revN me os).role = 1)
    (v : View) (hv : v ∈ me :: os) (hvl : v.lab = me.r.head) (hvp : (v.role == 1 || isMem v) = true)
    (huq : ∀ w ∈ me :: os, w.lab = me.r.head → (w.role == 1 || isMem w) = true → w = v) :
    v.r.tick = me.r.dtgt := by
  unfold stepMember at h1
  simp only [hst, hm, Nat.reduceBEq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
    at h1
  cases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with
  | none =>
    have := List.find?_eq_none.mp hf v hv
    simp [hvl, hvp] at this
  | some o =>
    rw [hf] at h1
    have ho := List.find?_some hf
    have hom := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    have e := huq o hom ho.1 ho.2
    subst e
    have h3 : (me.role == 3) = false := by simp [hr]
    simp only [h3, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at h1
    split_ifs at h1 with hc
    · simpa using hc
    · simp at h1; omega

/-- `dep` after `finish`. -/
theorem CA.fin_dep {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.dep = min r.dep (k + D + 8) := by
  subst h; simp [finish, TC.hd_clamp]

/-- `homeOnly` keeps `par`. -/
theorem CA.ho_par (r : Reg) : (homeOnly r).par = r.par := rfl
/-- `homeOnly` keeps `dep`. -/
theorem CA.ho_dep (r : Reg) : (homeOnly r).dep = r.dep := rfl

/-- A member step to role `1` executes the member's own designation. -/
theorem CA.tsm_one {deg : ℕ} {revN : ℕ → ℕ} {me : View} {os : List View} {out : Out}
    (h : TC.TsM deg revN me os out) (hr : out.role = 1) (hm : me.role ≠ 1) :
    out = ⟨1, homeOnly me.r, some me.r.dport⟩ ∧ me.r.stage = 4 ∧ me.r.dnew = me.lab + 1 := by
  rcases h with ⟨h, -⟩ | h | h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩
  · exact absurd (hr.symm.trans h).symm hm
  · subst h; exact absurd hr hm
  · exact h
  all_goals exact absurd (hr.symm.trans h).symm hm

/-- A member step that does not settle keeps a positive `par`. -/
theorem CA.tsm_par {deg : ℕ} {revN : ℕ → ℕ} {me : View} {os : List View} {out : Out}
    (h : TC.TsM deg revN me os out) (hr : out.role ≠ 1) (hp : 0 < me.r.par) : 0 < out.reg.par := by
  rcases h with ⟨-, -, hf, -⟩ | h | ⟨h, -, -⟩ | ⟨-, -, -, -, hf, -⟩ | ⟨-, -, -, -, hf, -⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, o, -, -, hpo, -⟩ | ⟨-, -, -, -, -, -, hf, -⟩
  · rw [hf.1]; exact hp
  · subst h; exact hp
  · subst h; exact absurd rfl hr
  · rw [hf.1]; exact hp
  · rw [hf.1]; exact hp
  · rw [hpo]; omega
  · rw [hf.1]; exact hp

/-- After the start phase an unsettled agent has `dep = 0` and a helper has a parent. -/
theorem CA.aux {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ s, t0 ≤ s → ∀ i, ((R.lt s i).mem.data.val = 2 → (decode (R.lt s i).reg).dep = 0) ∧
      ((R.lt s i).mem.data.val = 3 → 0 < (decode (R.lt s i).reg).par) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro i
    rcases TC.init_cases R hinit i with ⟨_, h1, -⟩ | ⟨_, h2, hr⟩
    · exact ⟨fun h => by omega, fun h => by omega⟩
    · exact ⟨fun _ => by rw [hr], fun h => by omega⟩
  | succ s hs ih =>
    intro i
    obtain ⟨ih2, ih3⟩ := ih i
    by_cases ha : i ∈ R.act s
    · have e := (R.hact s i ha).2
      have hreg := sh_rule_reg (deg := R.G.degree (R.pos s i)) (R.G.rev (R.pos s i)) (R.lt s i)
        (coLights (R.pos s) (R.lt s) i)
      have hmem := sh_rule_role (deg := R.G.degree (R.pos s i)) (R.G.rev (R.pos s i)) (R.lt s i)
        (coLights (R.pos s) (R.lt s) i)
      have hrc := rootedRule_role_cases R hroot hinit s hs i
      unfold IsMember at hrc
      have hrole : 1 ≤ (viewOf (R.lt s i)).role ∧ (viewOf (R.lt s i)).role ≤ 3 := by
        show 1 ≤ (R.lt s i).mem.data.val ∧ (R.lt s i).mem.data.val ≤ 3
        omega
      have hR := TC.bs_step_role (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i)) hrole.1 hrole.2
      have hlab := TC.bs_os_lab R s i
      have hz : (viewOf (R.lt s i)).lab = 0 → (viewOf (R.lt s i)).r.par = 0 := fun h0 =>
        (TC.ds_root R hinit s hs i (by rw [← FF.ch_lab R s i]; exact h0)).2
      have hS := TC.tk_settled (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i)) hz hlab
      have hSO := FF.ch_settled (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i))
      have hM := TC.tk_stepMember (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i))
      have hMr := CI.stepMember_role (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i))
      have hMd := CA.dep_mem2 (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i))
      have hstS : (R.lt s i).mem.data.val = 1 → step (R.G.degree (R.pos s i))
          (sh_revOf (R.G.rev (R.pos s i))) (viewOf (R.lt s i))
          (sh_osOf (coLights (R.pos s) (R.lt s) i)) = stepSettled (R.G.degree (R.pos s i))
          (sh_revOf (R.G.rev (R.pos s i))) (viewOf (R.lt s i))
          (sh_osOf (coLights (R.pos s) (R.lt s) i)) := FF.ch_stepS R s i
      have hstM : ((R.lt s i).mem.data.val = 2 ∨ (R.lt s i).mem.data.val = 3) →
          step (R.G.degree (R.pos s i))
          (sh_revOf (R.G.rev (R.pos s i))) (viewOf (R.lt s i))
          (sh_osOf (coLights (R.pos s) (R.lt s) i)) = stepMember (R.G.degree (R.pos s i))
          (sh_revOf (R.G.rev (R.pos s i))) (viewOf (R.lt s i))
          (sh_osOf (coLights (R.pos s) (R.lt s) i)) := FF.ch_stepM R s i
      generalize step (R.G.degree (R.pos s i)) (sh_revOf (R.G.rev (R.pos s i)))
        (viewOf (R.lt s i)) (sh_osOf (coLights (R.pos s) (R.lt s) i)) = out at hreg hmem hR hstS hstM
      have hr' : (R.lt (s + 1) i).mem.data.val = out.role := by
        rw [e, sh_relabel_mem, hmem]; exact TC.bs_roleFin (by show _ < 4; omega)
      have hdec : decode (R.lt (s + 1) i).reg = finish D (teamSize (viewOf (R.lt s i))
          (sh_osOf (coLights (R.pos s) (R.lt s) i))) out.reg := by
        rw [e, sh_relabel_reg, hreg, decode_encode]
      have ed := CA.fin_dep hdec
      have ep := (TC.tk_fin hdec).1
      have hr2 : (viewOf (R.lt s i)).role = (R.lt s i).mem.data.val := rfl
      have hrr : (viewOf (R.lt s i)).r = decode (R.lt s i).reg := rfl
      rw [hr', ed, ep]
      rcases hrc with h1 | h2 | h3
      · rw [← hstS h1] at hS hSO
        refine ⟨fun h => by rcases hS.2.2 with e1 | ⟨e1, -⟩ <;> omega, fun h => ?_⟩
        rw [hS.2.1.1, hrr]
        rcases hSO with e1 | ⟨g0, -, -, -, -, -, ⟨e1, -⟩ | ⟨-, hv, -⟩⟩
        · rw [e1] at h; simp at h
        · omega
        · have hp : (viewOf (R.lt s i)).r.par ≠ 0 := fun h0 => by
            rw [TC.ds_decideDfs_vac _ _ _ _ _ h0] at hv; exact Bool.false_ne_true hv
          rw [hrr] at hp; omega
      · rw [← hstM (Or.inl h2)] at hM hMr hMd
        refine ⟨fun h => ?_, fun h => by rcases hMr with e1 | e1 <;> omega⟩
        rcases hMd (by rw [hr2]; exact h2) with e1 | e1 | e1
        · omega
        · rw [e1, hrr, ih2 h2]; simp
        · rw [e1]; simp
      · rw [← hstM (Or.inr h3)] at hM hMr hMd
        refine ⟨fun h => by rcases hMr with e1 | e1 <;> omega, fun h => ?_⟩
        have := CA.tsm_par hM (by omega) (by rw [hrr]; exact ih3 h3)
        omega
    · rw [(R.hidle s i ha).2]; exact ⟨ih2, ih3⟩


/-- One round of an agent that is settled at `t + 1`: a settled agent at `t` (parent kept, `dep`
kept or set to `1`), or a member that executes its own designation (records kept; an unsettled
one in DFS mode was acknowledged). -/
theorem CA.cls {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h1 : (R.lt (t + 1) c).mem.data.val = 1) :
    ((R.lt t c).mem.data.val = 1 ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      ((decode (R.lt (t + 1) c).reg).dep = (decode (R.lt t c).reg).dep ∨
        (decode (R.lt (t + 1) c).reg).dep = 1)) ∨
    (IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
      (decode (R.lt t c).reg).dnew = R.lab c + 1 ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).dep = (decode (R.lt t c).reg).dep ∧
      ((R.lt t c).mem.data.val = 2 → (decode (R.lt t c).reg).mode = 0 → TC.Acked R t c)) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hp0 := (TC.tk_fin (FF.ch_same R h c).symm).1
  have hd0 := CA.fin_dep (FF.ch_same R h c).symm
  have hlabi := FF.ch_lab R t c
  have hrr : (viewOf (R.lt t c)).r = decode (R.lt t c).reg := rfl
  have hr2 : (viewOf (R.lt t c)).role = (R.lt t c).mem.data.val := rfl
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
    have ep := (TC.tk_fin hdec).1
    have ed := CA.fin_dep hdec
    rw [hrol] at h1
    rw [ep, ed]
    rcases FF.ch_role R h c with r1 | r2 | r3
    · left
      rw [FF.ch_stepS R t c r1] at hout
      have hS := TC.tk_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
        (fun h0 => (h.root c (by rw [← hlabi]; exact h0)).2) (TC.bs_os_lab R t c)
      have hSO := FF.ch_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      rw [hout] at hS hSO
      refine ⟨r1, by rw [hS.2.1.1, hrr]; exact hp0.symm, ?_⟩
      rcases hSO with e1 | ⟨g0, -, -, -, -, -, ⟨-, e1⟩ | ⟨e1, -⟩⟩
      · left; rw [e1]; exact hd0.symm
      · rw [e1]
        rcases TC.hd_oreg (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c))
          ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
            v.r.head == (viewOf (R.lt t c)).lab)) g0.r.gsz with e2 | e2
        · right; rw [e2]; omega
        · left; rw [e2, hrr]; exact hd0.symm
      · omega
    all_goals
      have hm : IsMember R t c := by unfold IsMember; omega
      rw [FF.ch_stepM R t c hm] at hout
      have hM := TC.tk_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      rw [hout] at hM
      obtain ⟨e1, hs4, hdn⟩ := CA.tsm_one hM h1 (by rw [hr2]; omega)
      right
      refine ⟨hm, hs4, by rw [← hlabi]; exact hdn, ?_, ?_, ?_⟩
      · rw [e1]; dsimp only; rw [CA.ho_par, hrr]; exact hp0.symm
      · rw [e1]; dsimp only; rw [CA.ho_dep, hrr]; exact hd0.symm
      · intro r2' hmo o hpos hlab hro
        have hst' : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := hout
        have hv : viewOf (R.lt t o) ∈ viewOf (R.lt t c) ::
            sh_osOf (coLights (R.pos t) (R.lt t) c) := by
          by_cases hoc : o = c
          · subst hoc; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (FF.ch_os_mem R t c o hoc hpos)
        have hs4' : (viewOf (R.lt t c)).r.stage = 4 := by rw [hrr]; exact hs4
        have hmo' : (viewOf (R.lt t c)).r.mode = 0 := by rw [hrr]; exact hmo
        have hvl : (viewOf (R.lt t o)).lab = (viewOf (R.lt t c)).r.head := by
          rw [FF.ch_lab R t o, hrr]; exact hlab
        have hpred : ((viewOf (R.lt t o)).role == 1 || isMem (viewOf (R.lt t o))) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hro with e | e
          · exact Or.inl e
          · exact Or.inr ((TC.isMem_viewOf _).mpr e)
        have huq : ∀ w ∈ viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c),
            w.lab = (viewOf (R.lt t c)).r.head → (w.role == 1 || isMem w) = true →
            w = viewOf (R.lt t o) := by
          intro w hw hwl _
          rcases List.mem_cons.mp hw with e | e
          · subst e
            have : c = o := R.hlab (by rw [← hlabi, hwl, hrr, ← hlab])
            rw [this]
          · obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t c w e
            have : a = o := R.hlab (by rw [← FF.ch_lab R t a, hwl, hrr, ← hlab])
            rw [this]
        have key := CA.exec_ack (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hs4' hmo'
          (by rw [hr2]; exact r2') (by rw [hst']; exact h1) _ hv hvl hpred huq
        rw [hrr, show (viewOf (R.lt t o)).r = decode (R.lt t o).reg from rfl] at key
        exact key
  · have hl := (R.hidle t c ha).2
    rw [hl] at h1 ⊢
    exact Or.inl ⟨h1, rfl, Or.inl rfl⟩

/-- The core of `CI.cntA_succ`, from count (A) and DecDep at `t`. -/
theorem CA.cntA_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hA : CI.CntA R t) (hDD : CI.DecDep R t) : CI.CntA R (t + 1) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  have haux := CA.aux R hroot hinit t ht
  obtain ⟨-, -, hb3, hb4⟩ := h.basic
  have key : ∀ c, (R.lt (t + 1) c).mem.data.val = 1 →
      ((R.lt t c).mem.data.val = 1 ∧
        (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
        ((decode (R.lt (t + 1) c).reg).dep = (decode (R.lt t c).reg).dep ∨
          (decode (R.lt (t + 1) c).reg).dep = 1)) ∨
      ((decode (R.lt (t + 1) c).reg).dep = 1 ∧ 0 < (decode (R.lt (t + 1) c).reg).par) ∨
      ((R.lt t c).mem.data.val = 2 ∧ (decode (R.lt t c).reg).stage = 4 ∧
        (decode (R.lt t c).reg).mode = 0 ∧ (decode (R.lt t c).reg).dkind = 2 ∧
        (decode (R.lt t c).reg).dnew = R.lab c + 1 ∧ TC.Acked R t c ∧
        (decode (R.lt (t + 1) c).reg).dep = 0 ∧ 0 < (decode (R.lt (t + 1) c).reg).par) := by
    intro c hc
    rcases CA.cls R h c hc with hA | ⟨hm, hs4, hdn, ep, ed, hack⟩
    · exact Or.inl hA
    · right
      rcases hm with r2 | r3
      · right
        have hk : (decode (R.lt t c).reg).dkind = 2 := by
          rcases hb3 c (Or.inl r2) hs4 hdn with e | e | e
          · exact e
          all_goals have := hb4 c (Or.inl r2) hs4 hdn (by omega); omega
        have hmo := h.dsync.1 c (Or.inl r2) hs4 (Or.inr (Or.inl hk))
        have hD : TC.DesigF R t c := ⟨Or.inl r2, hs4, hk, hdn⟩
        have hpr := (h.recd.1 c hD).1
        refine ⟨r2, hs4, hmo, hk, hdn, hack r2 hmo, by rw [ed]; exact (haux c).1 r2, ?_⟩
        rw [ep, hpr]; omega
      · left
        exact ⟨by rw [ed]; exact h.hdep c r3, by rw [ep]; exact (haux c).2 r3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hl
    rcases key c hc with ⟨r1, ep, -⟩ | ⟨-, hp⟩ | ⟨-, -, -, -, -, -, -, hp⟩
    · rw [ep]; exact hA1 c r1 hl
    · exact hp
    · exact hp
  · intro c hc
    rcases key c hc with ⟨r1, -, ed | ed⟩ | ⟨ed, -⟩ | ⟨-, -, -, -, -, -, ed, -⟩
    · rw [ed]; exact hA2 c r1
    all_goals omega
  · intro c c' hc hc' hp hp' hd hd'
    have hsett : ∀ x m, (R.lt t x).mem.data.val = 1 → 0 < (decode (R.lt t x).reg).par →
        (R.lt t m).mem.data.val = 2 → (decode (R.lt t m).reg).stage = 4 →
        (decode (R.lt t m).reg).mode = 0 → (decode (R.lt t m).reg).dkind = 2 →
        (decode (R.lt t m).reg).dnew = R.lab m + 1 → TC.Acked R t m →
        (decode (R.lt t x).reg).dep = 1 := fun x m hx hpx hm hs hmo hk hn hak =>
      hDD m hm hs hmo hk hn hak x hx hpx
    rcases key c hc with ⟨r1, ep, ed⟩ | ⟨ed, -⟩ | ⟨r2, s4, m0, k2, n2, ak, -, -⟩ <;>
    rcases key c' hc' with ⟨r1', ep', ed'⟩ | ⟨ed', -⟩ | ⟨r2', s4', m0', k2', n2', ak', -, -⟩
    · exact hA3 c c' r1 r1' (by rw [← ep]; exact hp) (by rw [← ep']; exact hp')
        (by rcases ed with e | e <;> omega) (by rcases ed' with e | e <;> omega)
    all_goals try omega
    · have := hsett c c' r1 (by rw [← ep]; exact hp) r2' s4' m0' k2' n2' ak'
      rcases ed with e | e <;> omega
    · have := hsett c' c r1' (by rw [← ep']; exact hp') r2 s4 m0 k2 n2 ak
      rcases ed' with e | e <;> omega
    · have hag := h.sync.1 c c' (Or.inl r2) s4 (Or.inl r2') s4'
      simp only [decRec, List.cons.injEq] at hag
      exact R.hlab (by omega)

/-- **Count (A) after one round**: settled non-roots keep a parent record, `dep ≤ 1`, and at most one settled agent with a parent has `dep = 0`. -/
theorem CI.cntA_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hJ : CI.Joint R t home) (hu : CI.Uns R t) (hu' : CI.Uns R (t + 1)) :
    CI.CntA R (t + 1) := by
  exact CA.cntA_core R hroot hinit ht h hJ.1 hJ.2.2.2.2

/-- **DecDep after one round**: while an acknowledged forward designee waits in `DEC`, every settled agent with a parent has `dep = 1`. -/
theorem CI.decDep_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (hJ : CI.Joint R t home) (hu : CI.Uns R t) (hu' : CI.Uns R (t + 1)) :
    CI.DecDep R (t + 1) := by
  intro m hm2 hs4 hmo hk hdn hack c hc1 hpc
  have hC' := TC.cert_succ R hroot hinit ht h
  have hA := (BP.aux_all R hroot hinit hloop (t + 1) (by omega)).2
  have hle := hA.dep1 c hc1
  by_contra hne
  have hY : BP.Y R (t + 1) c := ⟨hc1, hpc, by omega⟩
  have hdh := ((hA.at_ c hY m (Or.inl hm2) hmo).2 hs4).1 (by omega) hack
  obtain ⟨a, ha, hn, -⟩ := hC'.mode.2.2.1 m (Or.inl hm2) hmo hs4 (Or.inl hk)
  have e1 : a = m := R.hlab (by have := hn hk; omega)
  subst e1
  have e2 : c = a := R.hlab (by rw [ha, hdh])
  subst e2
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
