module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTree
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: records are frozen during Retrace (hub task 3674 split)

Once a barrier is entered with every member in Retrace mode, `stepSettled` never fires again
(it reads mode-`0` groups only) and `withDec`, `execute`, `clearDec`, `clearScout`, `homeOnly`
keep the home fields; a helper only settles back (role `3` to `1`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19, for `rootedRule` (hub task 3702) | `RT.freeze` | PROVED (round induction on the traversal certificate `TC.Cert`, `FZ.cert_from`; one round `FZ.agent_step`) |
| (helpers) records under `finish`, one step in Retrace, register bound | `FZ.rec_finish`, `FZ.step_ok`, `FZ.sm_cases`, `FZ.run_regOk` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Helpers (hub task 3702) -/

/-- The five home records of a register. -/
def FZ.rec (r : Reg) : ℕ × ℕ × ℕ × ℕ × ℕ := (r.par, r.pAt, r.pPort, r.last, r.sib)

theorem FZ.regOk_of_reg_eq {k D : ℕ} {m m' : AMem rootedDs D} (h : m'.reg = m.reg)
    (hm : RegOk k D m) : RegOk k D m' := by
  unfold RegOk
  rw [h]
  exact hm

theorem FZ.card_coLights_succ_le {n k : ℕ} {L : Type*} (pos : Fin k → Fin n) (lt : Fin k → L)
    (i : Fin k) : Multiset.card (coLights pos lt i) + 1 ≤ k := by
  have hsub : (Finset.univ.filter fun a => a ≠ i ∧ pos a = pos i) ⊆ Finset.univ.erase i := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_erase.2 ⟨ha.1, Finset.mem_univ a⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [coLights, Multiset.card_map, Finset.card_val]
  omega

/-- The register bound along every run (as `RS.run_regOk`). -/
theorem FZ.run_regOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, RegOk k D (R.lt t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    exact FZ.regOk_of_reg_eq (m := { rootedInit D with label := some (R.lab i) })
      (by rw [R.hlt0 i]) (rootedInit_regOk k D (some (R.lab i)))
  | succ t ih =>
    intro i
    by_cases h : i ∈ R.act t
    · exact FZ.regOk_of_reg_eq (by rw [(R.hact t i h).2])
        (rootedRule_regOk (ih i) (FZ.card_coLights_succ_le _ _ i))
    · exact FZ.regOk_of_reg_eq (by rw [(R.hidle t i h).2]) (ih i)

/-- `finish` keeps the five records when they are within the cap. -/
theorem FZ.rec_finish (D kk : ℕ) (r s : Reg) (hrec : FZ.rec r = FZ.rec s)
    (hb : ∀ y ∈ s.toList, y ≤ kk + D + 8) : FZ.rec (finish D kk r) = FZ.rec s := by
  have h1 := hb s.par (by simp [Reg.toList])
  have h2 := hb s.pAt (by simp [Reg.toList])
  have h3 := hb s.pPort (by simp [Reg.toList])
  have h4 := hb s.last (by simp [Reg.toList])
  have h5 := hb s.sib (by simp [Reg.toList])
  have hc : FZ.rec (finish D kk r) = (min r.par (kk + D + 8), min r.pAt (kk + D + 8),
      min r.pPort (kk + D + 8), min r.last (kk + D + 8), min r.sib (kk + D + 8)) := by
    unfold finish
    cases r
    simp [Reg.clamp, Reg.ofList, Reg.toList, FZ.rec]
  rw [hc]
  simp only [FZ.rec, Prod.mk.injEq] at hrec ⊢
  obtain ⟨a, b, c, d, e⟩ := hrec
  rw [a, b, c, d, e]
  exact ⟨Nat.min_eq_left h1, Nat.min_eq_left h2, Nat.min_eq_left h3, Nat.min_eq_left h4,
    Nat.min_eq_left h5⟩

theorem FZ.finish_mode (D kk : ℕ) (r : Reg) :
    (finish D kk r).mode = min r.mode (kk + D + 8) := by
  unfold finish
  cases r
  simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- A settled agent ignores co-located members that are all in Retrace mode (as `RS.stepSettled_idle`). -/
theorem FZ.stepSettled_idle (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : ∀ v ∈ os, isMem v = true → v.r.mode ≠ 0) : stepSettled deg revN me os = ⟨1, me.r, none⟩ := by
  unfold stepSettled
  simp only
  split
  · rfl
  · rename_i g0 hg
    have hmem := List.mem_filter.mp (List.mem_of_mem_head? hg)
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    exact absurd hmem.2.1.2 (h g0 hmem.1 hmem.2.1.1)

/-- One step of a Retrace-mode member outside a walk: wait, decide (`withDec`) or execute. -/
theorem FZ.sm_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hm : me.r.mode ≠ 0)
    (hs : me.r.stage ≠ 2) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (∃ d, stepMember deg revN me os = ⟨me.role, withDec me.r d, none⟩) ∨
    (me.r.stage = 4 ∧ stepMember deg revN me os = execute me) := by
  have h2 : (me.r.stage == 2) = false := by simpa using hs
  have h0 : (me.r.mode == 0) = false := by simpa using hm
  unfold stepMember
  simp only [h2, h0, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr ⟨by assumption, rfl⟩)

theorem FZ.exec_settle (me : View) (hk : me.r.dkind = 4 ∨ me.r.dkind = 5)
    (hn : me.lab + 1 = me.r.dnew) : execute me = ⟨1, homeOnly me.r, some me.r.dport⟩ := by
  have h1 : (me.r.dkind == 1) = false := by rcases hk with h | h <;> simp [h]
  have h6 : (me.r.dkind == 6) = false := by rcases hk with h | h <;> simp [h]
  simp [execute, h1, h6, hn]

theorem FZ.exec_go (me : View) (hk : me.r.dkind = 4 ∨ me.r.dkind = 5)
    (hn : me.lab + 1 ≠ me.r.dnew) : execute me = ⟨me.role, clearDec (clearScout { me.r with
      stage := 0, gsz := me.r.dG, head := me.r.dhead, mode := me.r.dmode,
      carry := me.r.dcarry }), some me.r.dport⟩ := by
  have h1 : (me.r.dkind == 1) = false := by rcases hk with h | h <;> simp [h]
  have h6 : (me.r.dkind == 6) = false := by rcases hk with h | h <;> simp [h]
  simp [execute, h1, h6, hn]

theorem FZ.exec_six (me : View) (hk : me.r.dkind = 6) : execute me = ⟨me.role, me.r, none⟩ := by
  simp [execute, hk]

/-- What one step does to an agent in a Retrace phase. -/
def FZ.OutOk (me : View) (o : Out) : Prop :=
  FZ.rec o.reg = FZ.rec me.r ∧ ((o.role = 1 ∨ o.role = 3) ↔ (me.role = 1 ∨ me.role = 3)) ∧
  (me.role = 1 → o.role = 1 ∧ o.move = none) ∧
  ((o.role = 2 ∨ o.role = 3) → (me.role = 2 ∨ me.role = 3) ∧ o.reg.mode ≠ 0)

/-- **One step while every member is in Retrace mode**: records kept, a settled agent stays, a
member stays in Retrace mode or (a designated helper) settles. -/
theorem FZ.step_ok (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hr : me.role = 1 ∨ me.role = 2 ∨ me.role = 3)
    (hos : ∀ v ∈ os, isMem v = true → v.r.mode ≠ 0)
    (hmem : (me.role = 2 ∨ me.role = 3) → me.r.mode ≠ 0 ∧ (me.r.stage = 0 ∨ me.r.stage = 4) ∧
      (me.r.stage = 4 → (me.r.dkind = 4 ∨ me.r.dkind = 5 ∨ me.r.dkind = 6) ∧
        ((me.r.dkind = 4 ∨ me.r.dkind = 5) → me.r.dmode ≠ 0) ∧
        ((me.r.dkind = 4 ∨ me.r.dkind = 5) → me.lab + 1 = me.r.dnew → me.role = 3))) :
    FZ.OutOk me (step deg revN me os) := by
  rcases hr with h1 | h23
  · have e : step deg revN me os = ⟨1, me.r, none⟩ := by
      rw [show step deg revN me os = stepSettled deg revN me os by simp [step, h1]]
      exact FZ.stepSettled_idle deg revN me os hos
    rw [e]
    unfold FZ.OutOk
    exact ⟨rfl, by simp [h1], fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
  · have e : step deg revN me os = stepMember deg revN me os := by
      rcases h23 with h | h <;> simp [step, h]
    rw [e]
    obtain ⟨hm, hst, hdk⟩ := hmem h23
    have hne1 : me.role ≠ 1 := by omega
    rcases FZ.sm_cases deg revN me os hm (by omega) with e2 | ⟨d, e2⟩ | ⟨h4, e2⟩ <;> rw [e2] <;>
      unfold FZ.OutOk
    · exact ⟨rfl, Iff.rfl, fun h => absurd h hne1, fun _ => ⟨h23, hm⟩⟩
    · exact ⟨rfl, Iff.rfl, fun h => absurd h hne1, fun _ => ⟨h23, hm⟩⟩
    · obtain ⟨hk, hdm, hdes⟩ := hdk h4
      rcases hk with hk | hk | hk
      · by_cases hn : me.lab + 1 = me.r.dnew
        · rw [FZ.exec_settle me (Or.inl hk) hn]
          have h3 := hdes (Or.inl hk) hn
          exact ⟨rfl, by simp [h3], fun h => absurd h hne1, fun h => by simp at h⟩
        · rw [FZ.exec_go me (Or.inl hk) hn]
          exact ⟨rfl, Iff.rfl, fun h => absurd h hne1, fun _ => ⟨h23, hdm (Or.inl hk)⟩⟩
      · by_cases hn : me.lab + 1 = me.r.dnew
        · rw [FZ.exec_settle me (Or.inr hk) hn]
          have h3 := hdes (Or.inr hk) hn
          exact ⟨rfl, by simp [h3], fun h => absurd h hne1, fun h => by simp at h⟩
        · rw [FZ.exec_go me (Or.inr hk) hn]
          exact ⟨rfl, Iff.rfl, fun h => absurd h hne1, fun _ => ⟨h23, hdm (Or.inr hk)⟩⟩
      · rw [FZ.exec_six me hk]
        exact ⟨rfl, Iff.rfl, fun h => absurd h hne1, fun _ => ⟨h23, hm⟩⟩

/-- **One round of the run while every member is in Retrace mode** (under the certificate). -/
theorem FZ.agent_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {x : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R x home disc)
    (hall : ∀ j, IsMember R x j → (decode (R.lt x j).reg).mode ≠ 0) (i : Fin k) :
    FZ.rec (decode (R.lt (x + 1) i).reg) = FZ.rec (decode (R.lt x i).reg) ∧
    ((R.lt (x + 1) i).mem.data.val = 1 ∨ (R.lt (x + 1) i).mem.data.val = 3 ↔
      (R.lt x i).mem.data.val = 1 ∨ (R.lt x i).mem.data.val = 3) ∧
    ((R.lt x i).mem.data.val = 1 →
      (R.lt (x + 1) i).mem.data.val = 1 ∧ R.pos (x + 1) i = R.pos x i) ∧
    (IsMember R (x + 1) i → IsMember R x i ∧ (decode (R.lt (x + 1) i).reg).mode ≠ 0) := by
  by_cases ha : i ∈ R.act x
  · have e := R.hact x i ha
    have hne := h.basic.2.1 i
    have hlt4 : (R.lt x i).mem.data.val < 4 := (R.lt x i).mem.data.isLt
    have hr : (viewOf (R.lt x i)).role = 1 ∨ (viewOf (R.lt x i)).role = 2 ∨
        (viewOf (R.lt x i)).role = 3 := by
      show (R.lt x i).mem.data.val = 1 ∨ (R.lt x i).mem.data.val = 2 ∨
        (R.lt x i).mem.data.val = 3
      omega
    have hlabi : (viewOf (R.lt x i)).lab = R.lab i := by
      simp [viewOf, ARun.label_eq R x i]
    have hos : ∀ v ∈ sh_osOf (coLights (R.pos x) (R.lt x) i), isMem v = true → v.r.mode ≠ 0 := by
      intro v hv hmv
      have hv' : v ∈ ((sh_osOf (coLights (R.pos x) (R.lt x) i) : List View) : Multiset View) :=
        Multiset.mem_coe.mpr hv
      rw [TC.osOf_coe] at hv'
      obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hv'
      unfold coLights at hm
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hm
      exact hall a ((TC.isMem_viewOf _).1 hmv)
    have hmem : ((viewOf (R.lt x i)).role = 2 ∨ (viewOf (R.lt x i)).role = 3) →
        (viewOf (R.lt x i)).r.mode ≠ 0 ∧
        ((viewOf (R.lt x i)).r.stage = 0 ∨ (viewOf (R.lt x i)).r.stage = 4) ∧
        ((viewOf (R.lt x i)).r.stage = 4 →
          ((viewOf (R.lt x i)).r.dkind = 4 ∨ (viewOf (R.lt x i)).r.dkind = 5 ∨
            (viewOf (R.lt x i)).r.dkind = 6) ∧
          (((viewOf (R.lt x i)).r.dkind = 4 ∨ (viewOf (R.lt x i)).r.dkind = 5) →
            (viewOf (R.lt x i)).r.dmode ≠ 0) ∧
          (((viewOf (R.lt x i)).r.dkind = 4 ∨ (viewOf (R.lt x i)).r.dkind = 5) →
            (viewOf (R.lt x i)).lab + 1 = (viewOf (R.lt x i)).r.dnew →
            (viewOf (R.lt x i)).role = 3)) := by
      intro h23
      have hi : IsMember R x i := h23
      have hm := hall i hi
      refine ⟨hm, h.shape.2.2.2.2.2.1 i hi hm, fun hs => ⟨(h.deck i hi hs).2.1 hm,
        (h.deck i hi hs).2.2, fun hk hn => h.basic.2.2.2 i hi hs ?_ hk⟩⟩
      rw [← hlabi]
      exact hn.symm
    have hok := FZ.step_ok (R.G.degree (R.pos x i)) (sh_revOf (R.G.rev (R.pos x i)))
      (viewOf (R.lt x i)) (sh_osOf (coLights (R.pos x) (R.lt x) i)) hr hos hmem
    have hR := TC.bs_step_role (R.G.degree (R.pos x i)) (sh_revOf (R.G.rev (R.pos x i)))
      (viewOf (R.lt x i)) (sh_osOf (coLights (R.pos x) (R.lt x) i))
      (by show 1 ≤ (R.lt x i).mem.data.val; omega)
      (by show (R.lt x i).mem.data.val ≤ 3; omega)
    have hreg := sh_rule_reg (deg := R.G.degree (R.pos x i)) (R.G.rev (R.pos x i)) (R.lt x i)
      (coLights (R.pos x) (R.lt x) i)
    have hmr := sh_rule_role (deg := R.G.degree (R.pos x i)) (R.G.rev (R.pos x i)) (R.lt x i)
      (coLights (R.pos x) (R.lt x) i)
    have hmv : (rootedRule D (R.G.degree (R.pos x i)) (R.G.rev (R.pos x i)) (R.lt x i)
        (coLights (R.pos x) (R.lt x) i)).2 = toAct D (step (R.G.degree (R.pos x i))
          (sh_revOf (R.G.rev (R.pos x i))) (viewOf (R.lt x i))
          (sh_osOf (coLights (R.pos x) (R.lt x) i))).move := by
      unfold rootedRule; with_reducible rfl
    have hts : teamSize (viewOf (R.lt x i)) (sh_osOf (coLights (R.pos x) (R.lt x) i)) = k := by
      have h0 : ((viewOf (R.lt x i)).role == 0) = false := by
        simpa [viewOf] using hne
      simp only [teamSize, h0, Bool.false_eq_true, ite_false]
      exact h.basic.1 i
    rw [hts] at hreg
    have hb := (FZ.run_regOk R x i).2.2
    generalize step (R.G.degree (R.pos x i)) (sh_revOf (R.G.rev (R.pos x i)))
      (viewOf (R.lt x i)) (sh_osOf (coLights (R.pos x) (R.lt x) i)) = out at hok hR hreg hmr hmv
    have hdec : decode (R.lt (x + 1) i).reg = finish D k out.reg := by
      rw [e.2, sh_relabel_reg, hreg, decode_encode]
    have hrol : (R.lt (x + 1) i).mem.data.val = out.role := by
      rw [e.2, sh_relabel_mem, hmr]
      exact TC.bs_roleFin (by show out.role < 4; omega)
    have hpos : R.pos (x + 1) i = stepTo R.G (R.pos x i) (toAct D out.move) := by
      rw [e.1, hmv]
    obtain ⟨o1, o2, o3, o4⟩ := hok
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdec]
      exact FZ.rec_finish D k out.reg _ o1 hb
    · rw [hrol]
      exact o2
    · intro h1
      obtain ⟨a, b⟩ := o3 h1
      refine ⟨hrol.trans a, ?_⟩
      rw [hpos, b]
      rfl
    · intro hm
      have hm' : out.role = 2 ∨ out.role = 3 := by
        unfold IsMember at hm
        rwa [hrol] at hm
      obtain ⟨a, b⟩ := o4 hm'
      refine ⟨a, ?_⟩
      rw [hdec, FZ.finish_mode]
      omega
  · obtain ⟨hp, hl⟩ := R.hidle x i ha
    have hmx : IsMember R (x + 1) i ↔ IsMember R x i := by
      unfold IsMember
      rw [hl]
    rw [hmx, hp, hl]
    exact ⟨rfl, Iff.rfl, fun h => ⟨h, rfl⟩, fun hm => ⟨hm, hall i hm⟩⟩

/-- The certificate at every round from `t0` on (the proof of `TC.cert_all`, with its start round
bounded by `t0`). -/
theorem FZ.cert_from {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have hz : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hz⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex hz
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit0 : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have hall : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit0⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit0 ht h⟩
  exact fun t ht => hall t (hle.trans ht)

/-- **Records are frozen in Retrace.** After a Retrace entry `u0` (a barrier entered with every
member in mode `≠ 0`), every agent keeps `par`/`pAt`/`pPort`/`last`/`sib`, keeps having a home
(role `1` or `3`) exactly when it had one at `u0 + 1`, a settled agent stays settled and in place, and
every member stays in a Retrace mode (`≠ 0`). -/
theorem RT.freeze {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0) :
    ∀ x, u0 + 1 ≤ x → ∀ i,
      (decode (R.lt x i).reg).par = (decode (R.lt (u0 + 1) i).reg).par ∧
      (decode (R.lt x i).reg).pAt = (decode (R.lt (u0 + 1) i).reg).pAt ∧
      (decode (R.lt x i).reg).pPort = (decode (R.lt (u0 + 1) i).reg).pPort ∧
      (decode (R.lt x i).reg).last = (decode (R.lt (u0 + 1) i).reg).last ∧
      (decode (R.lt x i).reg).sib = (decode (R.lt (u0 + 1) i).reg).sib ∧
      ((R.lt x i).mem.data.val = 1 ∨ (R.lt x i).mem.data.val = 3 ↔
        (R.lt (u0 + 1) i).mem.data.val = 1 ∨ (R.lt (u0 + 1) i).mem.data.val = 3) ∧
      ((R.lt (u0 + 1) i).mem.data.val = 1 →
        (R.lt x i).mem.data.val = 1 ∧ R.pos x i = R.pos (u0 + 1) i) ∧
      (IsMember R x i → (decode (R.lt x i).reg).mode ≠ 0) := by
  have hcert := FZ.cert_from R hroot hinit
  have key : ∀ x, u0 + 1 ≤ x → ∀ i,
      FZ.rec (decode (R.lt x i).reg) = FZ.rec (decode (R.lt (u0 + 1) i).reg) ∧
      ((R.lt x i).mem.data.val = 1 ∨ (R.lt x i).mem.data.val = 3 ↔
        (R.lt (u0 + 1) i).mem.data.val = 1 ∨ (R.lt (u0 + 1) i).mem.data.val = 3) ∧
      ((R.lt (u0 + 1) i).mem.data.val = 1 →
        (R.lt x i).mem.data.val = 1 ∧ R.pos x i = R.pos (u0 + 1) i) ∧
      (IsMember R x i → (decode (R.lt x i).reg).mode ≠ 0) := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => intro i; exact ⟨rfl, Iff.rfl, fun h => ⟨h, rfl⟩, hE0.2.2 i⟩
    | succ x hx ih =>
      obtain ⟨home, disc, hc⟩ := hcert x (by omega)
      have hall : ∀ j, IsMember R x j → (decode (R.lt x j).reg).mode ≠ 0 :=
        fun j => (ih j).2.2.2
      intro i
      obtain ⟨s1, s2, s3, s4⟩ := FZ.agent_step R hc hall i
      obtain ⟨i1, i2, i3, -⟩ := ih i
      refine ⟨s1.trans i1, s2.trans i2, fun h => ?_, fun hm => (s4 hm).2⟩
      obtain ⟨a, b⟩ := i3 h
      obtain ⟨c, d⟩ := s3 a
      exact ⟨c, d.trans b⟩
  intro x hx i
  obtain ⟨h1, h2, h3, h4⟩ := key x hx i
  simp only [FZ.rec, Prod.mk.injEq] at h1
  obtain ⟨a, b, c, d, e⟩ := h1
  exact ⟨a, b, c, d, e, h2, h3, h4⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
