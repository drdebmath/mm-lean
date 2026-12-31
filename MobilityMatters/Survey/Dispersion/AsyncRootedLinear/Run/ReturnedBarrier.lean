module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsMacro
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ProbePhase
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Stable
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DecideExec

@[expose] public section

/-!
# Runs of `rootedRule`: a Returned round follows a DFS barrier with the same unsettled agents (hub task 3532 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5, Thm 2 p. 19, for `rootedRule` | `returned_dfsBarrier` | PROVED (under the stub's hypotheses `InitState`, `MacroInv` after `t0`) |
| (helper) the last barrier before a round; `Returned` is not a barrier; no `Returned` round after all agents settle | `RB.last_barrier`, `RB.returned_not_barrier`, `RB.allSettled_not_returned`, `RB.returned_member` | PROVED |
| (helper) Retrace members never return to mode `0` nor reach stage `RET` (`decideRet` gives mode `1`/`2` or the stop kind `6`; `execute` sets `mode := dmode`; a settled agent is idle without mode-`0` members) | `RB.RetOk`, `RB.RI`, `RB.ri_step`, `RB.ri_run`, `RB.ri_not_returned` | PROVED |
| (helper) between two `Returned` rounds with no barrier between, roles are unchanged (the content of subtask #3696): round induction with the traversal certificate (#3722) on every round (`DSC.cert_of_init`); before the owner's tick flips, `DSC.Pre` keeps every role (`DSC.pre_iter`); a flip is the acknowledgement (`DSC.ack_round`, `DSC.after_ack`), after which `DX.Exec` (members in `DEC` or executed in `ARR`) persists until the next barrier (`DX.exec_step`) and excludes `Returned` | `RB.decide_window` | PROVED |
| (helper) from a DFS barrier to a `Returned` round with no barrier between, roles are unchanged (`PP.ph_run` up to the first all-back round, then `RB.decide_window`) | `RB.dfs_window` | PROVED |

Proof. By `barrier_init` the start round `t0` is a barrier (an all-settled start has no
`Returned` round, `allSettled_stable`). Let `b < t` be the last barrier at or before `t` (`t`
itself is not a barrier: its members are in stage `RET`). By C2 its members share a mode `m`.
If `m ≠ 0`, the Retrace invariant `RB.RI` holds from `b` on and excludes `Returned R t`. So
`m = 0` and `b` is a DFS barrier; `RB.dfs_window` keeps every role from `b` to `t`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem RB.finish_f (D kk : ℕ) (r : Reg) :
    (finish D kk r).stage = min r.stage (kk + D + 8) ∧
    (finish D kk r).mode = min r.mode (kk + D + 8) ∧
    (finish D kk r).dmode = min r.dmode (kk + D + 8) ∧
    (finish D kk r).dkind = min r.dkind (kk + D + 8) := by
  cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

/-- A member register in Retrace: mode `≠ 0`, stage `ARR` or `DEC`, and a recorded decision
switches to a Retrace mode (or is the stop decision). -/
def RB.RetOk (r : Reg) : Prop :=
  r.mode ≠ 0 ∧ (r.stage = 0 ∨ r.stage = 4) ∧ (r.stage = 4 → r.dmode ≠ 0 ∨ r.dkind = 6)

theorem RB.retOk_finish (D kk : ℕ) (r : Reg) (h : RB.RetOk r) : RB.RetOk (finish D kk r) := by
  obtain ⟨c1, c2, c3, c4⟩ := RB.finish_f D kk r
  obtain ⟨hm, hs, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [c2]; omega
  · rw [c1]; rcases hs with hs | hs <;> omega
  · rw [c1, c3, c4]
    intro h4
    have h4' : r.stage = 4 := by rcases hs with hs | hs <;> omega
    rcases hd h4' with h' | h'
    · left; omega
    · right; omega

theorem RB.decideRet_mode (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).mode' ≠ 0 ∨ (decideRet o ms mode carry G).kind = 6 := by
  unfold decideRet
  dsimp only
  split_ifs <;> simp

theorem RB.execute_ret (me : View) (h : RB.RetOk me.r) (h4 : me.r.stage = 4) :
    (execute me).role = 1 ∨ ((execute me).role = me.role ∧ RB.RetOk (execute me).reg) := by
  obtain ⟨hm, -, hd⟩ := h
  have hd := hd h4
  unfold execute
  dsimp only
  split_ifs with h1 h2 h3
  · right; refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [clearScout, hm]
  · right; exact ⟨rfl, hm, Or.inr h4, fun _ => hd⟩
  · left; rfl
  · right
    have h6 : me.r.dkind ≠ 6 := by simpa using h2
    have hd' : me.r.dmode ≠ 0 := hd.resolve_right h6
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [clearDec, clearScout, hd']

theorem RB.stepMember_ret (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : RB.RetOk me.r) :
    (stepMember deg revN me os).role = 1 ∨
      ((stepMember deg revN me os).role = me.role ∧ RB.RetOk (stepMember deg revN me os).reg) := by
  have hst2 : (me.r.stage == 2) = false := by
    rcases h.2.1 with h0 | h0 <;> simp [h0]
  have hm : (me.r.mode == 0) = false := by simp [h.1]
  unfold stepMember
  simp only [hst2, hm, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Or.inr ⟨rfl, h⟩
  · split
    · split
      · right
        refine ⟨rfl, by simp [withDec, h.1], by simp [withDec], fun _ => ?_⟩
        simp only [withDec]
        exact RB.decideRet_mode _ _ _ _ _
      · exact Or.inr ⟨rfl, h⟩
    · split
      · exact RB.execute_ret me h (by assumption)
      · exact Or.inr ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩

theorem RB.stepSettled_noGrp (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hno : ∀ v ∈ os, isMem v = true → v.r.mode ≠ 0) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ := by
  unfold stepSettled
  simp only
  split
  · rfl
  · rename_i g0 hg
    have hmem := List.mem_filter.mp (List.mem_of_mem_head? hg)
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    exact absurd hmem.2.1.2 (hno g0 hmem.1 hmem.2.1.1)

/-- The Retrace invariant: every member register is `RB.RetOk`. -/
def RB.RI {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) : Prop :=
  ∀ i, IsMember R u i → RB.RetOk (decode (R.lt u i).reg)

theorem RB.ri_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hri : RB.RI R u) : RB.RI R (u + 1) := by
  intro i hi
  by_cases ha : i ∈ R.act u
  · have hr0 : (R.lt u i).mem.data.val ≠ 0 := by have := (hb i).2.1; omega
    have hrole := step_role (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i))
      (PP.os R u i) (hb i).2.1 (hb i).2.2
    have hlt : (PP.out R u i).role < rootedDs := by
      show (PP.out R u i).role < 4; unfold PP.out; omega
    obtain ⟨e1, e2, -⟩ := PP.act_eq R ha hr0 hlt
    have key : (PP.out R u i).role = 1 ∨ ((PP.out R u i).role = (R.lt u i).mem.data.val ∧
        RB.RetOk (PP.out R u i).reg) := by
      have h13 := (hb i).2
      obtain h1 | h23 : (R.lt u i).mem.data.val = 1 ∨ IsMember R u i := by
        unfold IsMember; omega
      · left
        unfold PP.out
        rw [PP.step_settled _ _ _ _ h1, RB.stepSettled_noGrp]
        intro v hv hm
        obtain ⟨j, -, -, rfl⟩ := PP.mem_os' R hv
        exact (hri j ((PP.isMem_iff R u j).1 hm)).1
      · unfold PP.out
        rw [PP.step_member _ _ (viewOf (R.lt u i)) _ h23]
        exact RB.stepMember_ret _ _ _ _ (hri i h23)
    rcases key with k1 | ⟨k1, k2⟩
    · unfold IsMember at hi; rw [e1, k1] at hi; omega
    · rw [e2]; exact RB.retOk_finish _ _ _ k2
  · have e := (R.hidle u i ha).2
    unfold IsMember at hi
    rw [e] at hi ⊢
    exact hri i hi

theorem RB.ri_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {b : ℕ}
    (hb : ∀ u, b ≤ u → ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (h0 : RB.RI R b) : ∀ u, b ≤ u → RB.RI R u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact h0
  | succ u hu ih => exact RB.ri_step R (hb u hu) ih

theorem RB.returned_member {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (h : Returned R t) : ∃ i, IsMember R t i ∧ (decode (R.lt t i).reg).stage = 3 ∧
      (decode (R.lt t i).reg).mode = 0 := by
  classical
  obtain ⟨G, hh, hGc, hG0, -, hall, -⟩ := h
  rw [← hGc] at hG0
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hG0
  have hi' := (Finset.mem_filter.mp hi).2
  exact ⟨i, hi', (hall i hi').1, (hall i hi').2.2.2⟩

theorem RB.ri_not_returned {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    (h : RB.RI R u) : ¬ Returned R u := by
  intro hret
  obtain ⟨i, hi, -, hm⟩ := RB.returned_member R hret
  exact (h i hi).1 hm

theorem RB.returned_not_barrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} (h : Returned R t) : ¬ Barrier R t := by
  rintro ⟨-, hB⟩
  obtain ⟨i, hi, h3, -⟩ := RB.returned_member R h
  have := (hB i i hi hi).2
  omega

theorem RB.allSettled_not_returned {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (h : AllSettled R t0) : ∀ t, t0 ≤ t → ¬ Returned R t := by
  intro t ht hret
  obtain ⟨i, hi, -, -⟩ := RB.returned_member R hret
  have := (allSettled_stable R h t ht).1 i
  unfold IsMember at hi; omega

theorem RB.last_barrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (h0 : Barrier R t0) :
    ∀ t, t0 ≤ t → ∃ b, t0 ≤ b ∧ b ≤ t ∧ Barrier R b ∧ ∀ v, b < v → v ≤ t → ¬ Barrier R v := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨t0, le_rfl, le_rfl, h0, fun v h1 h2 => by omega⟩
  | succ t ht ih =>
    by_cases hB : Barrier R (t + 1)
    · exact ⟨t + 1, by omega, le_rfl, hB, fun v h1 h2 => by omega⟩
    · obtain ⟨b, h1, h2, h3, h4⟩ := ih
      refine ⟨b, h1, by omega, h3, fun v hv1 hv2 => ?_⟩
      rcases Nat.lt_or_ge t v with hv | hv
      · have hv' : v = t + 1 := by omega
        rw [hv']; exact hB
      · exact h4 v hv1 hv

open Classical in
/-- **The decide window** (content of #3696): from a `Returned` round `t` to a `Returned` round
`u` with no barrier in `(t, u]`, no agent changes its role.  Until the owner `o` of the head flips
its tick, `DSC.Pre` keeps every role; a flip at a round `a < u` is the acknowledgement of the common
record, after which every member holds it in `DEC` or has executed it (stage `ARR`) until the next
barrier, so no member is in stage `RET` at `u`. -/
theorem RB.decide_window {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hinv : ∀ u, t0 ≤ u → MacroInv R u) {t u : ℕ} (ht : t0 ≤ t) (hret : Returned R t)
    (htu : t ≤ u) (hnb : ∀ v, t < v → v ≤ u → ¬ Barrier R v) (hret' : Returned R u) :
    ∀ j, (R.lt u j).mem.data.val = (R.lt t j).mem.data.val := by
  classical
  obtain ⟨G, h, hG, hGpos, -, hctx, hown⟩ := hret
  have hcert := DSC.cert_of_init R hroot hinit
  obtain ⟨i0, hi0'⟩ := Finset.card_pos.mp (hG ▸ hGpos)
  have hi0 : IsMember R t i0 := (Finset.mem_filter.mp hi0').2
  obtain ⟨o, hlo, -, -⟩ := hown i0 hi0
  obtain ⟨homeT, discT, hcT⟩ := hcert t ht
  have ho : (R.lt t o).mem.data.val ≠ 2 := by
    rcases hcT.mode.2.1 i0 hi0 (hctx i0 hi0).2.2.2 (by rw [(hctx i0 hi0).1]; decide) o
      (hlo.trans (hctx i0 hi0).2.2.1.symm) with e | e <;> rw [e] <;> decide
  have hP0 : DSC.Pre R t t o h G :=
    ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl,
      fun i hi => ⟨(hctx i hi).2.2.2, (hctx i hi).2.2.1, (hctx i hi).2.1⟩,
      fun i hi h4 => (DSC.ne_of h4 (hctx i hi).1 (by decide)).elim,
      Or.inr ⟨i0, hi0, by rw [(hctx i0 hi0).1]; decide⟩⟩
  by_cases hex : ∃ m, t + m < u ∧
      (decode (R.lt (t + m + 1) o).reg).tick ≠ (decode (R.lt (t + m) o).reg).tick
  swap
  · push Not at hex
    exact (DSC.pre_iter R hroot hinit ht hlo ho hP0 u htu (fun v h1 h2 => by
      have := hex (v - t) (by omega)
      rwa [show t + (v - t) = v by omega] at this)).1
  have hspec := Nat.find_spec hex
  have hmin : ∀ v, t ≤ v → v < t + Nat.find hex →
      (decode (R.lt (v + 1) o).reg).tick = (decode (R.lt v o).reg).tick := by
    intro v h1 h2
    have := Nat.find_min hex (show v - t < Nat.find hex by omega)
    push Not at this
    rw [show t + (v - t) = v by omega] at this
    exact this (by omega)
  generalize Nat.find hex = m at hspec hmin
  obtain ⟨hms, hflip⟩ := hspec
  have hta : t ≤ t + m := Nat.le_add_right _ _
  generalize t + m = a at hflip hmin hta hms
  obtain ⟨PA, -, -, -, PD, PE, -⟩ := DSC.pre_iter R hroot hinit ht hlo ho hP0 a hta hmin
  obtain ⟨homeA, discA, hcA⟩ := hcert a (by omega)
  have ho_a : (R.lt a o).mem.data.val ≠ 2 := by rw [PA o]; exact ho
  obtain ⟨w, hw, hpw, hall, -, -, htk, hpo, ho'⟩ := DSC.ack_round hcA hlo ho_a PD PE hflip
  have F1 := DSC.dd_tick (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G
  have F4 := DSC.dd_k2 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G
  have F5 := DSC.dd_k3 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G
  generalize decideDfs (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G = d at hall F1 F4 F5
  obtain ⟨AA1, AA2, AA3, -⟩ := DSC.after_ack hcA hlo PD PE hall hw hpw (htk.trans F1.symm) hpo ho'
  have e := (hall w hw).2.2
  have hkd : (decode (R.lt a w).reg).dkind = d.kind := congrArg Reg.dkind e
  have hnd : (decode (R.lt a w).reg).dnew = d.new := congrArg Reg.dnew e
  have hhd' : (decode (R.lt a w).reg).dhead = d.head' := congrArg Reg.dhead e
  have hw4 := (hall w hw).2.1
  have hwm := (PD w hw).1
  have hn6 : (decode (R.lt a w).reg).dkind ≠ 6 := (hinv a (by omega)).2.2.2.2.2.1 w hw hw4
  have hK : (decode (R.lt a w).reg).dkind = 1 ∨ (decode (R.lt a w).reg).dkind = 2 ∨
      (decode (R.lt a w).reg).dkind = 3 := by
    rcases (hcA.deck w hw hw4).1 hwm with h1 | h2 | h3 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exact absurd h6 hn6
  have hdm := (hcA.shape.2.2.2.2.1 w hw hw4 hwm).2.2
  have hdn : (decode (R.lt a w).reg).dkind ≠ 2 → (decode (R.lt a w).reg).dnew = 0 := by
    intro h2
    rcases hK with h1 | h2' | h3
    · exact (hcA.shape.2.2.2.1 w hw hw4 h1).1
    · exact absurd h2' h2
    · rw [hnd]; exact (F5 (hkd ▸ h3)).1
  have hdn2 : (decode (R.lt a w).reg).dkind = 2 →
      (decode (R.lt a w).reg).dnew = (decode (R.lt a w).reg).dhead + 1 := by
    intro h2
    rw [hnd, hhd']; exact (F4 (hkd ▸ h2)).2.2.1
  obtain ⟨y, hy, hy1⟩ : ∃ y : Fin n, ((decode (R.lt a w).reg).dkind ≠ 1 →
      y = TC.mvP R.G (R.pos a o) (decode (R.lt a w).reg).dport) ∧
      ((decode (R.lt a w).reg).dkind = 1 → y = R.pos a o) :=
    ⟨if (decode (R.lt a w).reg).dkind = 1 then R.pos a o
      else TC.mvP R.G (R.pos a o) (decode (R.lt a w).reg).dport,
      fun h1 => ite_eq_right h1, fun h1 => ite_eq_left h1⟩
  have hX : ∀ v, a + 1 ≤ v → v ≤ u →
      DX.Exec R v o h (decode (R.lt a w).reg) (R.pos a o) y := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base =>
      exact fun _ => ⟨AA2, AA3, fun i hi => Or.inl ⟨(AA1 i hi).1, (AA1 i hi).2.1,
        (AA1 i hi).2.2.1, (AA1 i hi).2.2.2.1, (AA1 i hi).2.2.2.2⟩⟩
    | succ v hv ih =>
      intro hv'
      obtain ⟨hm', dc', hcU⟩ := hcert v (by omega)
      exact (DX.exec_step hinit (by omega) hcU hlo hdn hdn2 hy hy1 hK hdm
        (hnb v (by omega) (by omega)) (ih (by omega))).1
  obtain ⟨-, -, P6⟩ := hX u (by omega) le_rfl
  obtain ⟨i, hi, hi3, -⟩ := RB.returned_member R hret'
  rcases P6 i hi with hh | hd
  · have := hh.1; omega
  · have := hd.1; omega

open Classical in
/-- **The DFS window**: from a DFS barrier `b` to a `Returned` round `u` with no barrier in
`(b, u]`, no agent changes its role: the probe phase keeps the roles up to the first round `a`
at which every member is back in stage `RET` (`PP.ph_run`), and `RB.decide_window` (the content of
#3696) covers `[a, u]`. -/
theorem RB.dfs_window {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hinv : ∀ u, t0 ≤ u → MacroInv R u) {b u : ℕ} (hb : t0 ≤ b) (hbar : Barrier R b)
    (hmode0 : ∀ i, IsMember R b i → (decode (R.lt b i).reg).mode = 0) (hbu : b ≤ u)
    (hnb : ∀ v, b < v → v ≤ u → ¬ Barrier R v) (hret : Returned R u) :
    ∀ j, (R.lt u j).mem.data.val = (R.lt b j).mem.data.val := by
  obtain ⟨⟨i0, hi0⟩, hbar2⟩ := id hbar
  obtain ⟨x, hx⟩ : ∃ x, R.pos b i0 = x := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h, (decode (R.lt b i0).reg).head = h := ⟨_, rfl⟩
  obtain ⟨G, m, hGc, -, hctx⟩ := (hinv b hb).2.2.1 hbar
  have hm0 : m = 0 := by rw [← (hctx i0 i0 hi0 hi0).2.1]; exact hmode0 i0 hi0
  obtain ⟨o, hlo, hpo, hro⟩ := (hinv b hb).2.2.2.1 hbar i0 hi0 (hmode0 i0 hi0)
  have hh : h < k := by rw [← hhdef, ← hlo]; exact R.hlabk o
  have hown : ∃ o, R.lab o = h ∧
      (((R.lt b o).mem.data.val = 1 ∧ R.pos b o = x) ∨ IsMember R b o) := by
    refine ⟨o, hlo.trans hhdef, ?_⟩
    rcases hro with h1 | h1
    · exact Or.inl ⟨h1, hpo.trans hx⟩
    · exact Or.inr h1
  have hG0 : 0 < G := by
    rw [← hGc]; exact Finset.card_pos.mpr ⟨i0, by simp [hi0]⟩
  have hbb : ∀ v, b ≤ v → ∀ j, (decode (R.lt v j).reg).kk = k ∧ 1 ≤ (R.lt v j).mem.data.val ∧
      (R.lt v j).mem.data.val ≤ 3 := fun v hv => basic_run R hinit v (le_trans hb hv)
  have hPh0 : PP.Ph R b x G h b := by
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun i hi => ?_, fun _ i hi => ?_⟩
    · obtain ⟨g1, g2, g3, -⟩ := hctx i i0 hi hi0
      exact ⟨g1, (g3 hm0).trans hhdef, g2.trans hm0,
        Or.inl ⟨(hbar2 i i0 hi hi0).1.trans hx, (hbar2 i i0 hi hi0).2⟩⟩
    · rw [(hbar2 i i0 hi hi0).2]; omega
  have hex : ∃ m, PP.AllDn R b x (b + m) ∧ b + m ≤ u := by
    by_contra hne
    push Not at hne
    have hPh := PP.ph_run R hbb hGc hh hown hPh0 (u - b) (fun v h1 h2 hall => by
      have := hne (v - b) (by rwa [show b + (v - b) = v by omega]); omega)
    rw [show b + (u - b) = u by omega] at hPh
    have hnot : ¬ PP.AllDn R b x u := fun hall => by
      have := hne (u - b) (by rwa [show b + (u - b) = u by omega]); omega
    apply hnot
    intro i hi
    have hiu : IsMember R u i := by unfold IsMember; rw [hPh.1 i]; exact hi
    obtain ⟨G', h', -, -, -, hall', -⟩ := hret
    have hs3 := (hall' i hiu).1
    obtain ⟨-, -, -, hc⟩ := hPh.2.2.1 i hi
    rcases hc with ⟨-, h0'⟩ | ⟨-, h0', -⟩ | ⟨hw, -⟩ | ⟨hv, -⟩
    · omega
    · omega
    · have := hw.1; omega
    · exact ⟨hv, hs3⟩
  obtain ⟨hA, hAu⟩ := Nat.find_spec hex
  have hmin : ∀ v, b ≤ v → v < b + Nat.find hex → ¬ PP.AllDn R b x v := by
    intro v h1 h2 hall
    exact Nat.find_min hex (show v - b < Nat.find hex by omega)
      ⟨by rwa [show b + (v - b) = v by omega], by omega⟩
  have hPha := PP.ph_run R hbb hGc hh hown hPh0 (Nat.find hex) hmin
  have hreta := PP.returned R hGc hG0 hown hPha hA
  have hS := RB.decide_window R hroot hinit hinv (t := b + Nat.find hex) (u := u)
    (by omega) hreta hAu (fun v h1 h2 => hnb v (by omega) h2) hret
  intro j
  rw [hS j]
  exact hPha.1 j

/-- **Back to the last barrier**: at a `Returned` round `t` after the start phase, the last
barrier `b < t` (at or after `t0`) is a DFS barrier, and no unsettled agent settled between `b`
and `t` (only the execution of a decision in stage `DEC` settles an agent, and after it the
group enters a new barrier before its next `Returned` round). -/
theorem returned_dfsBarrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hinv : ∀ u, t0 ≤ u → MacroInv R u) {t : ℕ} (ht : t0 ≤ t) (hret : Returned R t) :
    ∃ b, t0 ≤ b ∧ b < t ∧ DfsBarrier R b ∧
      ∀ j, (R.lt b j).mem.data.val = 2 → (R.lt t j).mem.data.val = 2 := by
  classical
  have hnB := RB.returned_not_barrier R hret
  rcases barrier_init R hroot hinit with hS | hB0
  · exact absurd hret (RB.allSettled_not_returned R hS t ht)
  obtain ⟨b, hb1, hb2, hbB, hlast⟩ := RB.last_barrier R hB0 t ht
  have hbt : b < t := lt_of_le_of_ne hb2 (fun e => hnB (by rw [← e]; exact hbB))
  obtain ⟨G, m, -, -, hctx⟩ := (hinv b hb1).2.2.1 hbB
  obtain ⟨i0, hi0⟩ := hbB.1
  by_cases hm : m = 0
  · have hmode0 : ∀ i, IsMember R b i → (decode (R.lt b i).reg).mode = 0 :=
      fun i hi => (hctx i i hi hi).2.1.trans hm
    refine ⟨b, hb1, hbt, ⟨hbB, i0, hi0, hmode0 i0 hi0⟩, fun j hj => ?_⟩
    rw [RB.dfs_window R hroot hinit hinv hb1 hbB hmode0 hb2 hlast hret j]
    exact hj
  · exfalso
    have hri : RB.RI R b := fun i hi =>
      ⟨by rw [(hctx i i hi hi).2.1]; exact hm, Or.inl (hbB.2 i i hi hi).2,
        fun h4 => by have := (hbB.2 i i hi hi).2; omega⟩
    exact RB.ri_not_returned R
      (RB.ri_run R (fun u hu => basic_run R hinit u (le_trans hb1 hu)) hri t hb2) hret

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
