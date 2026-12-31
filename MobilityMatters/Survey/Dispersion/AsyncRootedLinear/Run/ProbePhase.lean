module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv

@[expose] public section

/-!
# Runs of `rootedRule`: the probe phase takes `O(1)` epochs (hub task 3446 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (time of a probe batch: O(1) moves per scout), Alg. 4, for `rootedRule` | `rootedRule_probePhase` | PROVED (with `E = 11`; reads `MacroInv` only as the hypothesis of the statement) |
| (helper) one activation of a scout on its walk (Alg. 4, rules R1-R3c): at most 5 pushes, then path reversal | `PP.WalkOk`, `PP.wmu`, `PP.walk_spec` | PROVED |
| (helper) one activation of a member in stage ARR / RDY / OUT / RET | `PP.stepMember_A`, `PP.stepMember_B_wait`, `PP.stepMember_B_go`, `PP.stepMember_C`, `PP.stepMember_D` | PROVED |
| (helper) a settled agent does nothing while no member is in stage DEC | `PP.stepSettled_idle` | PROVED |
| (helper) the way back of a scout (reverse ports, `rev_spec`) | `PP.back`, `PP.back_push`, `PP.back_pop`, `PP.back_map_min` | PROVED |
| (helper) the probe-phase invariant and one round of it | `PP.StR`, `PP.Ph`, `PP.member_step`, `PP.other_step`, `PP.ph_step`, `PP.ph_run` | PROVED |
| (helper) the potential `PP.mu` (ARR 11, RDY 10, walking `≤ 9`, RET 0) drops by one per epoch | `PP.mu_mono`, `PP.epochs` | PROVED |
| (helper) all members back in stage RET gives `Returned` | `PP.returned` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.

Proof. Fix the barrier `t`, its node `x`, the group size `G` and the common head `h` (clause C2
of `MacroInv R t`; mode `0` by hypothesis) and the owner of `h` at `x` (clause C3). Until every
member is back at `x` in stage RET (`PP.AllDn`), the invariant `PP.Ph` holds: roles never change,
non-members do not move (a settled agent acts only on a member in stage DEC, `PP.stepSettled_idle`),
and every member is in one of four states (`PP.StR`): ARR at `x`; RDY at `x` with an empty way
back and a valid job port (`probeOrder` filters `p < deg`); walking (`PP.WalkOk`: stage OUT, walk
phase `1..4`, `1 ≤ slen ≤ 5`) with a way back `PP.back` from its node to `x` through the pushed
arrival ports (`rev_valid`, `rev_spec`); RET at `x`. While some member is in ARR all are in
ARR/RDY at `x`, so an activated ARR member counts `G` members in `[0, 1]` and finds the owner; an
RDY member leaves only when nobody is in ARR; a RET member waits, since fewer than `G` members are
in `[3, 4]` at `x`. Every activation lowers the potential `PP.mu` of an enabled member, so the
largest potential drops by one per epoch (`PP.epochs`) and after `11` epochs every member is in
RET at `x`; the first such round is in `(t, t + r]` and gives `Returned` (`PP.returned`). The
register cap `kk + D + 8` of `finish` leaves every field used here unchanged (`PP.StR_finish`).
The theorem uses `MacroInv` (C0-C3) only through its hypothesis, so it does not depend on the open
subtasks #3516-#3518 of `macroInv_run`.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem PP.getS_eq (r : Reg) (j : ℕ) :
    getS r j = if j = 0 then 0 else [r.s1, r.s2, r.s3, r.s4, r.s5].getD (j - 1) 0 := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | j + 6 => simp [getS]

theorem PP.clamp_f (B : ℕ) (r : Reg) :
    (Reg.clamp B r).stage = min r.stage B ∧ (Reg.clamp B r).gsz = min r.gsz B ∧
    (Reg.clamp B r).head = min r.head B ∧ (Reg.clamp B r).mode = min r.mode B ∧
    (Reg.clamp B r).job = min r.job B ∧ (Reg.clamp B r).jport = min r.jport B ∧
    (Reg.clamp B r).wph = min r.wph B ∧ (Reg.clamp B r).fs = min r.fs B ∧
    (Reg.clamp B r).slen = min r.slen B ∧ (Reg.clamp B r).s1 = min r.s1 B ∧
    (Reg.clamp B r).s2 = min r.s2 B ∧ (Reg.clamp B r).s3 = min r.s3 B ∧
    (Reg.clamp B r).s4 = min r.s4 B ∧ (Reg.clamp B r).s5 = min r.s5 B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem PP.getS_clamp (B : ℕ) (r : Reg) (j : ℕ) : getS (Reg.clamp B r) j = min (getS r j) B := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5⟩ := PP.clamp_f B r
  match j with
  | 0 => simp [getS]
  | 1 => simp [getS, h1]
  | 2 => simp [getS, h2]
  | 3 => simp [getS, h3]
  | 4 => simp [getS, h4]
  | 5 => simp [getS, h5]
  | j + 6 => simp [getS]

/-- Scout walk states. -/
def PP.WalkOk (r : Reg) : Prop :=
  r.stage = 2 ∧ 1 ≤ r.slen ∧ r.slen ≤ 5 ∧
  ((r.wph = 1 ∧ r.fs = 0 ∧ r.slen = 1) ∨
   (r.wph = 2 ∧ ((r.fs = 1 ∧ r.slen ≤ 2) ∨ (r.fs = 2 ∧ r.slen ≤ 4))) ∨
   (r.wph = 3 ∧ ((r.fs = 1 ∧ r.slen ≤ 3) ∨ r.fs = 2)) ∨ r.wph = 4)

/-- Remaining walk moves. -/
def PP.wmu (r : Reg) : ℕ := if r.wph = 4 then r.slen else 10 - r.slen

def PP.stk (r : Reg) : List ℕ := [r.s1, r.s2, r.s3, r.s4, r.s5]

def PP.WalkRes (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (o : Out) : Prop :=
  o.reg.gsz = r.gsz ∧ o.reg.head = r.head ∧ o.reg.mode = r.mode ∧
  ((∃ q, q < deg ∧ o.move = some q ∧ o.reg.slen = r.slen + 1 ∧
      (PP.stk o.reg).take (r.slen + 1) = (PP.stk r).take r.slen ++ [revN q] ∧
      PP.WalkOk o.reg ∧ PP.wmu o.reg < PP.wmu r) ∨
   (o.move = some (getS r r.slen) ∧ o.reg.slen = r.slen - 1 ∧ PP.stk o.reg = PP.stk r ∧
      ((o.reg.slen = 0 ∧ o.reg.stage = 3) ∨ (PP.WalkOk o.reg ∧ PP.wmu o.reg < PP.wmu r))))

theorem PP.walk_spec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : PP.WalkOk me.r) : PP.WalkRes deg revN me.r (walk deg revN me os) := by
  obtain ⟨l, ro, r⟩ := me
  obtain ⟨hst, hs1, hs5, hw⟩ := h
  simp only at hst hs1 hs5 hw ⊢
  have h5 : r.slen = 1 ∨ r.slen = 2 ∨ r.slen = 3 ∨ r.slen = 4 ∨ r.slen = 5 := by omega
  rcases hw with ⟨hw, hf, hs⟩ | ⟨hw, hf⟩ | ⟨hw, hf⟩ | hw
  all_goals
    unfold walk
    simp only [hw]
    split <;> (try split_ifs) <;>
    rcases h5 with h | h | h | h | h <;>
    simp_all [PP.WalkRes, PP.WalkOk, PP.wmu, top, push, setS, getS, PP.stk] <;>
    omega

theorem PP.mem_probeOrder {deg : ℕ} {revN : ℕ → ℕ} {o : Reg} {p : ℕ}
    (h : p ∈ probeOrder deg revN o) : p < deg := by
  unfold probeOrder at h
  have := (List.mem_filter.mp h).2
  simp at this
  exact this.1

theorem PP.stepMember_A (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 0) (hmode : me.r.mode = 0)
    (hown : ∃ v ∈ me :: os, v.lab = me.r.head ∧ (v.role = 1 ∨ isMem v = true))
    (hcnt : (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length =
      me.r.gsz) :
    (stepMember deg revN me os).role = me.role ∧ (stepMember deg revN me os).move = none ∧
    (stepMember deg revN me os).reg.stage = 1 ∧ (stepMember deg revN me os).reg.slen = 0 ∧
    (stepMember deg revN me os).reg.fs = 0 ∧
    (stepMember deg revN me os).reg.gsz = me.r.gsz ∧
    (stepMember deg revN me os).reg.head = me.r.head ∧
    (stepMember deg revN me os).reg.mode = 0 ∧
    (0 < (stepMember deg revN me os).reg.job → (stepMember deg revN me os).reg.jport < deg) := by
  obtain ⟨l, ro, r⟩ := me
  simp only at hst hmode hown hcnt ⊢
  have hf : ((View.mk l ro r :: os).find?
      (fun v => v.lab == r.head && (v.role == 1 || isMem v))).isSome := by
    rw [List.find?_isSome]
    obtain ⟨v, hv, h1, h2⟩ := hown
    exact ⟨v, hv, by simp [h1]; rcases h2 with h2 | h2 <;> simp [h2]⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hf
  unfold stepMember
  simp only [hst, hmode, ho, hcnt]
  simp only [show ((0:ℕ) == 2) = false from rfl, show ((0:ℕ) == 0) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split_ifs with hi
  · simp [clearScout, hmode]
    apply PP.mem_probeOrder (revN := revN) (o := o.r)
    rw [List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · simp [clearScout, hmode]

theorem PP.stepMember_B_wait (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 1) (hmode : me.r.mode = 0)
    (hA : ∃ v ∈ os, isMem v = true ∧ v.r.stage = 0) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  obtain ⟨l, ro, r⟩ := me
  simp only at hst hmode ⊢
  have hne : (((View.mk l ro r :: os).filter isMem).filter
      (fun v => [0].contains v.r.stage)).isEmpty = false := by
    obtain ⟨v, hv, h1, h2⟩ := hA
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨v, by simp [hv, h1, h2]⟩
  unfold stepMember
  simp only [hst, hmode, hne]
  simp

theorem PP.stepMember_B_go (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 1) (hmode : me.r.mode = 0)
    (hno : ∀ v ∈ os, isMem v = true → v.r.stage ≠ 0) :
    (0 < me.r.job ∧ stepMember deg revN me os =
        ⟨me.role, { push me.r (revN me.r.jport) with stage := 2, wph := 1 }, some me.r.jport⟩) ∨
    (me.r.job = 0 ∧ stepMember deg revN me os = ⟨me.role, { me.r with stage := 3, rk := 0 }, none⟩) := by
  obtain ⟨l, ro, r⟩ := me
  simp only at hst hmode ⊢
  have he : (((View.mk l ro r :: os).filter isMem).filter
      (fun v => [0].contains v.r.stage)).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro v hv
    simp only [List.mem_filter] at hv
    rcases List.mem_cons.mp hv.1 with rfl | h
    · simp [hst]
    · simp [hno v h hv.2]
  unfold stepMember
  simp only [hst, hmode, he]
  rcases Nat.eq_zero_or_pos r.job with h | h
  · right; simp [h]
  · left; simp [h]

theorem PP.stepMember_C (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 2) : stepMember deg revN me os = walk deg revN me os := by
  unfold stepMember
  simp [hst]

theorem PP.stepMember_D (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 3) (hmode : me.r.mode = 0)
    (hcnt : (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length ≠
      me.r.gsz) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  obtain ⟨l, ro, r⟩ := me
  simp only at hst hmode hcnt ⊢
  unfold stepMember
  simp only [hst, hmode]
  simp only [show ((3:ℕ) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all

theorem PP.stepSettled_idle (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hno : ∀ v ∈ os, isMem v = true → v.r.stage ≠ 4) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ := by
  unfold stepSettled
  simp only
  split
  · rfl
  · rename_i g0 hg
    have hmem := List.mem_filter.mp (List.mem_of_mem_head? hg)
    have h4 : g0.r.stage ≠ 4 := hno g0 hmem.1 (by simp at hmem; exact hmem.2.1.1)
    simp [h4]

theorem PP.step_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 2 ∨ me.role = 3) : step deg revN me os = stepMember deg revN me os := by
  rcases h with h | h <;> simp [step, h]

theorem PP.step_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 1) : step deg revN me os = stepSettled deg revN me os := by
  simp [step, h]

theorem PP.push_f (r : Reg) (q : ℕ) :
    (push r q).gsz = r.gsz ∧ (push r q).head = r.head ∧ (push r q).mode = r.mode ∧
    (push r q).fs = r.fs ∧ (push r q).slen = r.slen + 1 := by
  unfold push setS; split <;> simp

theorem PP.push0 (r : Reg) (q : ℕ) (h : r.slen = 0) : (push r q).s1 = q := by
  unfold push; rw [h]; simp [setS]

/-- Walk back along a reversed stack of arrival ports. -/
def PP.back {n D : ℕ} (Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) : List ℕ → Fin n → Option (Fin n)
  | [], v => some v
  | p :: ps, v =>
    if hp : p < Gr.degree v then PP.back Gr ps (Gr.nbr v ⟨p, lt_of_lt_of_le hp (Gr.degree_le v)⟩)
    else none

theorem PP.back_push {n D : ℕ} (Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n) (q : Fin D)
    (hq : q.val < Gr.degree v) (l : List ℕ) :
    PP.back Gr ((Gr.rev v q).val :: l) (Gr.nbr v q) = PP.back Gr l v := by
  have h1 := Gr.rev_valid v q hq
  have h2 := Gr.rev_spec v q hq
  simp [PP.back, h1, h2]

theorem PP.back_pop {n D : ℕ} (Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) {p : ℕ} {l : List ℕ} {v x : Fin n}
    (h : PP.back Gr (p :: l) v = some x) :
    ∃ hp : p < Gr.degree v,
      PP.back Gr l (Gr.nbr v ⟨p, lt_of_lt_of_le hp (Gr.degree_le v)⟩) = some x := by
  unfold PP.back at h
  split_ifs at h with hp
  exact ⟨hp, h⟩

theorem PP.back_map_min {n D : ℕ} (Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (B : ℕ) (hB : D ≤ B) :
    ∀ (l : List ℕ) (v : Fin n), PP.back Gr (l.map (fun x => min x B)) v = PP.back Gr l v
  | [], _ => rfl
  | p :: l, v => by
    have hd := Gr.degree_le v
    simp only [List.map_cons, PP.back]
    by_cases hp : p < Gr.degree v
    · have e : min p B = p := min_eq_left (by omega)
      simp only [e, hp, dite_true]
      exact PP.back_map_min Gr B hB l _
    · have e : ¬ min p B < Gr.degree v := by
        rcases le_total p B with h | h
        · rw [min_eq_left h]; exact hp
        · rw [min_eq_right h]; omega
      simp [hp, e]

theorem PP.take_stk (r : Reg) (s : ℕ) (h1 : 1 ≤ s) (h5 : s ≤ 5) :
    ((PP.stk r).take s).reverse = getS r s :: ((PP.stk r).take (s - 1)).reverse := by
  interval_cases s <;> simp [PP.stk, getS]

/-- The probe-phase state of a member: ARR at the head, RDY at the head, walking (with a way
back to the head), RET at the head. -/
def PP.StR {n D : ℕ} (Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (x : Fin n) (G h : ℕ) (r : Reg) (v : Fin n) :
    Prop :=
  r.gsz = G ∧ r.head = h ∧ r.mode = 0 ∧
  ((v = x ∧ r.stage = 0) ∨
   (v = x ∧ r.stage = 1 ∧ r.slen = 0 ∧ r.fs = 0 ∧ (0 < r.job → r.jport < Gr.degree x)) ∨
   (PP.WalkOk r ∧ PP.back Gr ((PP.stk r).take r.slen).reverse v = some x) ∨
   (v = x ∧ r.stage = 3))

/-- The potential of a member. -/
def PP.mu (r : Reg) : ℕ :=
  if r.stage = 0 then 11 else if r.stage = 1 then 10 else if r.stage = 2 then PP.wmu r else 0

theorem PP.StR_stage {n D : ℕ} {Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D} {x : Fin n} {G h : ℕ} {r : Reg}
    {v : Fin n} (hs : PP.StR Gr x G h r v) : r.stage ≤ 3 := by
  obtain ⟨-, -, -, h1 | h1 | h1 | h1⟩ := hs
  · omega
  · omega
  · have := h1.1.1; omega
  · omega

theorem PP.StR_low {n D : ℕ} {Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D} {x : Fin n} {G h : ℕ} {r : Reg}
    {v : Fin n} (hs : PP.StR Gr x G h r v) (hl : r.stage ≤ 1) :
    v = x ∧ (r.stage = 0 ∨ r.stage = 1) := by
  obtain ⟨-, -, -, h1 | h1 | h1 | h1⟩ := hs
  · exact ⟨h1.1, Or.inl h1.2⟩
  · exact ⟨h1.1, Or.inr h1.2.1⟩
  · have := h1.1.1; omega
  · omega

theorem PP.mu_le {n D : ℕ} {Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D} {x : Fin n} {G h : ℕ} {r : Reg}
    {v : Fin n} (hs : PP.StR Gr x G h r v) : PP.mu r ≤ 11 := by
  unfold PP.mu PP.wmu
  obtain ⟨-, -, -, h1 | h1 | h1 | h1⟩ := hs
  · simp [h1.2]
  · simp [h1.2.1]
  · obtain ⟨⟨h2, -, h5, -⟩, -⟩ := h1
    simp [h2]; split_ifs <;> omega
  · simp [h1.2]

theorem PP.mu_zero {n D : ℕ} {Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D} {x : Fin n} {G h : ℕ} {r : Reg}
    {v : Fin n} (hs : PP.StR Gr x G h r v) (h0 : PP.mu r = 0) : v = x ∧ r.stage = 3 := by
  unfold PP.mu PP.wmu at h0
  obtain ⟨-, -, -, h1 | h1 | h1 | h1⟩ := hs
  · simp [h1.2] at h0
  · simp [h1.2.1] at h0
  · obtain ⟨⟨h2, h3, h5, -⟩, -⟩ := h1
    simp [h2] at h0; split_ifs at h0 <;> omega
  · exact h1

theorem PP.StR_finish {n D k : ℕ} (Gr : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (x : Fin n) (G h : ℕ) (r : Reg)
    (v : Fin n) (hG : G ≤ k) (hh : h < k) (hs : PP.StR Gr x G h r v) :
    PP.StR Gr x G h (finish D k r) v ∧ PP.mu (finish D k r) = PP.mu r ∧
      (finish D k r).stage = r.stage := by
  have e : finish D k r = Reg.clamp (k + D + 8) { r with kk := k } := rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    PP.clamp_f (k + D + 8) { r with kk := k }
  have hstk : PP.stk (finish D k r) = (PP.stk r).map (fun x => min x (k + D + 8)) := by
    rw [e]; simp [PP.stk, c10, c11, c12, c13, c14]
  rw [← e] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  simp only at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hsg := PP.StR_stage hs
  have hst : (finish D k r).stage = r.stage := c1.trans (min_eq_left (by omega))
  have hdx := Gr.degree_le x
  obtain ⟨hg, hhd, hm, hcase⟩ := hs
  have hg' : (finish D k r).gsz = G := c2.trans ((min_eq_left (by omega)).trans hg)
  have hh' : (finish D k r).head = h := c3.trans ((min_eq_left (by omega)).trans hhd)
  have hm' : (finish D k r).mode = 0 := c4.trans ((min_eq_left (by omega)).trans hm)
  rcases hcase with ⟨hv, h0⟩ | ⟨hv, h0, hsl, hfs, hj⟩ | ⟨⟨h0, hs1, hs5, hw⟩, hb⟩ | ⟨hv, h0⟩
  · refine ⟨⟨hg', hh', hm', Or.inl ⟨hv, by omega⟩⟩, ?_, hst⟩
    simp [PP.mu, hst, h0]
  · refine ⟨⟨hg', hh', hm', Or.inr (Or.inl ⟨hv, by omega, c9.trans ((min_eq_left (by omega)).trans hsl),
      c8.trans ((min_eq_left (by omega)).trans hfs),
      fun hj' => ?_⟩)⟩, ?_, hst⟩
    · have hj0 : 0 < r.job := by
        rw [c5] at hj'
        rcases le_total r.job (k + D + 8) with h' | h'
        · rwa [min_eq_left h'] at hj'
        · omega
      have := hj hj0
      exact c6.trans (min_eq_left (by omega)) ▸ this
    · simp [PP.mu, hst, h0]
  · have hsl' : (finish D k r).slen = r.slen := c9.trans (min_eq_left (by omega))
    have hw' : (finish D k r).wph = r.wph := c7.trans (min_eq_left (by omega))
    have hfsv : r.wph ≠ 4 → (finish D k r).fs = r.fs := fun h4 =>
      c8.trans (min_eq_left (by rcases hw with h' | h' | h' | h' <;> omega))
    refine ⟨⟨hg', hh', hm', Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, by omega, ?_⟩, ?_⟩))⟩,
      ?_, hst⟩
    · rw [hw', hsl']
      rcases hw with h' | h' | h' | h'
      · rw [hfsv (by omega)]; exact Or.inl h'
      · rw [hfsv (by omega)]; exact Or.inr (Or.inl h')
      · rw [hfsv (by omega)]; exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
    · rw [hstk, hsl', ← List.map_take, ← List.map_reverse, PP.back_map_min Gr _ (by omega)]
      exact hb
    · simp [PP.mu, PP.wmu, hst, h0, hw', hsl']
  · refine ⟨⟨hg', hh', hm', Or.inr (Or.inr (Or.inr ⟨hv, by omega⟩))⟩, ?_, hst⟩
    simp [PP.mu, hst, h0]

/-- The reverse ports read by an activated agent. -/
def PP.revN {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k) :
    ℕ → ℕ :=
  fun q => if h : q < D then (R.G.rev (R.pos u i) ⟨q, h⟩).val else 0

/-- The co-located lights, decoded and sorted as the rule reads them. -/
def PP.os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k) :
    List View :=
  (((coLights (R.pos u) (R.lt u) i).map toKey).sort (· ≤ ·)).map fromKey

/-- The step an activated agent computes. -/
def PP.out {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k) : Out :=
  step (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i)) (PP.os R u i)

theorem PP.act_eq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ} {i : Fin k}
    (ha : i ∈ R.act u) (hr0 : (R.lt u i).mem.data.val ≠ 0) (hlt : (PP.out R u i).role < rootedDs) :
    (R.lt (u + 1) i).mem.data.val = (PP.out R u i).role ∧
    decode (R.lt (u + 1) i).reg = finish D (decode (R.lt u i).reg).kk (PP.out R u i).reg ∧
    R.pos (u + 1) i = stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move) := by
  obtain ⟨hp, hl⟩ := R.hact u i ha
  have ht : teamSize (viewOf (R.lt u i))
      ((((coLights (R.pos u) (R.lt u) i).map toKey).sort (· ≤ ·)).map fromKey) =
      (decode (R.lt u i).reg).kk := by
    simp [teamSize, viewOf, hr0]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl]
    simp only [rootedRule]
    exact roleFin_val hlt
  · rw [hl]
    simp only [rootedRule, decode_encode, ht]
    rfl
  · rw [hp]; rfl

theorem PP.viewOf_eq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    (i : Fin k) :
    viewOf (R.lt u i) = ⟨R.lab i, (R.lt u i).mem.data.val, decode (R.lt u i).reg⟩ := by
  simp [viewOf, R.label_eq]

theorem PP.mem_os' {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    {i : Fin k} {v : View} (hv : v ∈ PP.os R u i) :
    ∃ j, j ≠ i ∧ R.pos u j = R.pos u i ∧ viewOf (R.lt u j) = v := by
  obtain ⟨m, hm, rfl⟩ := mem_os.mp hv
  simp only [coLights, Multiset.mem_map, Finset.mem_val, Finset.mem_filter] at hm
  obtain ⟨j, ⟨-, hj, hp⟩, rfl⟩ := hm
  exact ⟨j, hj, hp, rfl⟩

theorem PP.os_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    {i j : Fin k} (hj : j ≠ i) (hp : R.pos u j = R.pos u i) :
    viewOf (R.lt u j) ∈ PP.os R u i := by
  refine mem_os.mpr ⟨R.lt u j, ?_, rfl⟩
  simp only [coLights, Multiset.mem_map, Finset.mem_val, Finset.mem_filter]
  exact ⟨j, ⟨Finset.mem_univ _, hj, hp⟩, rfl⟩

theorem PP.count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (i : Fin k)
    (P : View → Bool) :
    ((viewOf (R.lt u i) :: PP.os R u i).filter P).length =
      (Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧ P (viewOf (R.lt u j)) = true)).card := by
  have h1 : ((PP.os R u i).filter P).length = (Finset.univ.filter
      (fun j => (j ≠ i ∧ R.pos u j = R.pos u i) ∧ P (viewOf (R.lt u j)) = true)).card := by
    rw [PP.os, os_filter_length, coLights, Multiset.map_map, Multiset.filter_map,
      Multiset.card_map, ← Finset.filter_val, Finset.filter_filter]
    rfl
  set S := Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧ P (viewOf (R.lt u j)) = true)
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun j => j ≠ i)
  have e1 : S.filter (fun j => j ≠ i) = Finset.univ.filter
      (fun j => (j ≠ i ∧ R.pos u j = R.pos u i) ∧ P (viewOf (R.lt u j)) = true) := by
    ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [e1, ← h1] at hc
  rw [List.filter_cons]
  by_cases hP : P (viewOf (R.lt u i)) = true
  · have e2 : S.filter (fun j => ¬ j ≠ i) = {i} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        not_not]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨⟨rfl, hP⟩, rfl⟩
    rw [e2, Finset.card_singleton] at hc
    simp only [hP, ↓reduceIte, List.length_cons]
    omega
  · have e2 : S.filter (fun j => ¬ j ≠ i) = ∅ := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨-, h⟩ rfl; exact hP h
    rw [e2, Finset.card_empty] at hc
    simp only [hP, Bool.false_eq_true, ↓reduceIte]
    omega

theorem PP.count' {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    (i : Fin k) (P : View → Bool) (S : Finset (Fin k))
    (hS : ∀ j, j ∈ S ↔ R.pos u j = R.pos u i ∧ P (viewOf (R.lt u j)) = true) :
    ((viewOf (R.lt u i) :: PP.os R u i).filter P).length = S.card := by
  rw [PP.count]
  exact congrArg Finset.card (Finset.ext fun j => by rw [Finset.mem_filter, hS]; simp)

theorem PP.isMem_iff {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    (j : Fin k) : isMem (viewOf (R.lt u j)) = true ↔ IsMember R u j := by
  simp [isMem, viewOf, IsMember]

/-- The probe-phase invariant at round `u` of the phase started at the barrier `t`. -/
def PP.Ph {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n)
    (G h u : ℕ) : Prop :=
  (∀ j, (R.lt u j).mem.data.val = (R.lt t j).mem.data.val) ∧
  (∀ j, ¬ IsMember R t j → R.pos u j = R.pos t j) ∧
  (∀ i, IsMember R t i → PP.StR R.G x G h (decode (R.lt u i).reg) (R.pos u i)) ∧
  ((∃ i, IsMember R t i ∧ (decode (R.lt u i).reg).stage = 0) →
    ∀ i, IsMember R t i → (decode (R.lt u i).reg).stage ≤ 1)

/-- Every member is back at the head in stage `RET`. -/
def PP.AllDn {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (x : Fin n)
    (u : ℕ) : Prop :=
  ∀ i, IsMember R t i → R.pos u i = x ∧ (decode (R.lt u i).reg).stage = 3

theorem PP.toAct_some {D : ℕ} {q : ℕ} (h : q < D) : toAct D (some q) = .leave ⟨q, h⟩ := by
  simp [toAct, h]

open Classical in
theorem PP.step_A {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (_hnd : ¬ PP.AllDn R t x u) {i : Fin k} (hi : IsMember R t i)
    (ha : i ∈ R.act u)
    (hg : (decode (R.lt u i).reg).gsz = G) (hhd : (decode (R.lt u i).reg).head = h)
    (hm : (decode (R.lt u i).reg).mode = 0) (hv : R.pos u i = x)
    (h0 : (decode (R.lt u i).reg).stage = 0) :
    PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
    PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
    (0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
        ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
      PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) ∧
    ((decode (R.lt (u + 1) i).reg).stage = 0 → (decode (R.lt u i).reg).stage = 0) ∧
    ((∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
      (decode (R.lt (u + 1) i).reg).stage ≤ 1) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hph
  have hGk : G ≤ k := by
    rw [← hGc]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hmemU : ∀ j, IsMember R u j ↔ IsMember R t j := by
    intro j; unfold IsMember; rw [hP1 j]
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := (hmemU i).2 hi
  have hr0 : (R.lt u i).mem.data.val ≠ 0 := by omega
  have hstep : PP.out R u i = stepMember (R.G.degree (R.pos u i)) (PP.revN R u i)
      (viewOf (R.lt u i)) (PP.os R u i) := PP.step_member _ _ _ _ hrole
  -- the common conclusion from the step's output
  have post : (PP.out R u i).role = (R.lt u i).mem.data.val →
      PP.StR R.G x G h (PP.out R u i).reg
        (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) →
      PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
      (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
      PP.mu (decode (R.lt (u + 1) i).reg) = PP.mu (PP.out R u i).reg ∧
      (decode (R.lt (u + 1) i).reg).stage = (PP.out R u i).reg.stage := by
    intro hor hS
    have hlt : (PP.out R u i).role < rootedDs := by rw [hor]; show _ < 4; omega
    obtain ⟨e1, e2, e3⟩ := PP.act_eq R ha hr0 hlt
    rw [e2, e3, (hb i).1, e1, hor]
    obtain ⟨f1, f2, f3⟩ := PP.StR_finish R.G x G h _ _ hGk hh hS
    exact ⟨f1, rfl, f2, f3⟩
  set r := decode (R.lt u i).reg with hr
  have hme : (viewOf (R.lt u i)).r = r := rfl
  have hmrole : (viewOf (R.lt u i)).role = (R.lt u i).mem.data.val := rfl
  have hdx := R.G.degree_le x
  -- ARR
  have hall := hP4 ⟨i, hi, h0⟩
  have hown' : ∃ v ∈ viewOf (R.lt u i) :: PP.os R u i,
      v.lab = (viewOf (R.lt u i)).r.head ∧ (v.role = 1 ∨ isMem v = true) := by
    obtain ⟨o, hlo, ho⟩ := hown
    have hpo : R.pos u o = x ∧ ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o) := by
      rcases ho with ⟨h1, h2⟩ | h1
      · have hnm : ¬ IsMember R t o := by unfold IsMember; omega
        exact ⟨(hP2 o hnm).trans h2, Or.inl ((hP1 o).trans h1)⟩
      · exact ⟨(PP.StR_low (hP3 o h1) (hall o h1)).1, Or.inr ((hmemU o).2 h1)⟩
    refine ⟨viewOf (R.lt u o), ?_, ?_, ?_⟩
    · by_cases hoi : o = i
      · subst hoi; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (PP.os_of R hoi (hpo.1.trans hv.symm))
    · rw [PP.viewOf_eq, hme, hhd, ← hlo]
    · rcases hpo.2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ((PP.isMem_iff R u o).2 h2)
  have hcnt : (((viewOf (R.lt u i) :: PP.os R u i).filter isMem).filter
      (fun v => [0, 1].contains v.r.stage)).length = (viewOf (R.lt u i)).r.gsz := by
    rw [List.filter_filter, PP.count' R u i _ (Finset.univ.filter (fun j => IsMember R t j)),
      hGc, hme, hg]
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    constructor
    · intro hj
      obtain ⟨hpj, hsj⟩ := PP.StR_low (hP3 j hj) (hall j hj)
      refine ⟨hpj.trans hv.symm, ?_, (PP.isMem_iff R u j).2 ((hmemU j).2 hj)⟩
      show [0, 1].contains (decode (R.lt u j).reg).stage = true
      rcases hsj with hsj | hsj <;> rw [hsj] <;> rfl
    · rintro ⟨-, -, hj⟩; exact (hmemU j).1 ((PP.isMem_iff R u j).1 hj)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ :=
    PP.stepMember_A (R.G.degree (R.pos u i)) (PP.revN R u i) _ _ (by rw [hme]; exact h0)
      (by rw [hme]; exact hm) hown' hcnt
  rw [← hstep] at o1 o2 o3 o4 o5 o6 o7 o8 o9
  have hS : PP.StR R.G x G h (PP.out R u i).reg
      (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
    rw [o2]
    refine ⟨o6.trans hg, o7.trans hhd, o8, Or.inr (Or.inl ⟨hv, o3, o4, o5, fun hj' => ?_⟩)⟩
    have := o9 hj'; rwa [hv] at this
  obtain ⟨q1, q2, q3, q4⟩ := post (o1.trans hmrole) hS
  refine ⟨q1, q2, ?_, fun _ _ => ?_, fun _ => h0, fun _ => by omega⟩
  · rw [q3]; simp [PP.mu, o3, h0]
  · rw [q3]; simp [PP.mu, o3, h0]

open Classical in
theorem PP.step_B {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (_hnd : ¬ PP.AllDn R t x u) {i : Fin k} (hi : IsMember R t i)
    (ha : i ∈ R.act u)
    (hg : (decode (R.lt u i).reg).gsz = G) (hhd : (decode (R.lt u i).reg).head = h)
    (hm : (decode (R.lt u i).reg).mode = 0) (hv : R.pos u i = x)
    (h0 : (decode (R.lt u i).reg).stage = 1) (hsl : (decode (R.lt u i).reg).slen = 0)
    (hfs : (decode (R.lt u i).reg).fs = 0)
    (hj : 0 < (decode (R.lt u i).reg).job → (decode (R.lt u i).reg).jport < R.G.degree x) :
    PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
    PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
    (0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
        ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
      PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) ∧
    ((decode (R.lt (u + 1) i).reg).stage = 0 → (decode (R.lt u i).reg).stage = 0) ∧
    ((∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
      (decode (R.lt (u + 1) i).reg).stage ≤ 1) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hph
  have hGk : G ≤ k := by
    rw [← hGc]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hmemU : ∀ j, IsMember R u j ↔ IsMember R t j := by
    intro j; unfold IsMember; rw [hP1 j]
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := (hmemU i).2 hi
  have hr0 : (R.lt u i).mem.data.val ≠ 0 := by omega
  have hstep : PP.out R u i = stepMember (R.G.degree (R.pos u i)) (PP.revN R u i)
      (viewOf (R.lt u i)) (PP.os R u i) := PP.step_member _ _ _ _ hrole
  -- the common conclusion from the step's output
  have post : (PP.out R u i).role = (R.lt u i).mem.data.val →
      PP.StR R.G x G h (PP.out R u i).reg
        (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) →
      PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
      (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
      PP.mu (decode (R.lt (u + 1) i).reg) = PP.mu (PP.out R u i).reg ∧
      (decode (R.lt (u + 1) i).reg).stage = (PP.out R u i).reg.stage := by
    intro hor hS
    have hlt : (PP.out R u i).role < rootedDs := by rw [hor]; show _ < 4; omega
    obtain ⟨e1, e2, e3⟩ := PP.act_eq R ha hr0 hlt
    rw [e2, e3, (hb i).1, e1, hor]
    obtain ⟨f1, f2, f3⟩ := PP.StR_finish R.G x G h _ _ hGk hh hS
    exact ⟨f1, rfl, f2, f3⟩
  generalize hr : decode (R.lt u i).reg = r at *
  have hme : (viewOf (R.lt u i)).r = r := hr
  have hmrole : (viewOf (R.lt u i)).role = (R.lt u i).mem.data.val := rfl
  have hdx := R.G.degree_le x
  -- RDY
  by_cases hA : ∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0
  · obtain ⟨j, hjm, hj0⟩ := hA
    have hpj := (PP.StR_low (hP3 j hjm) (by omega)).1
    have hji : j ≠ i := by
      rintro rfl; rw [hr] at hj0; omega
    have hmem := PP.os_of R hji (hpj.trans hv.symm)
    have hwt := PP.stepMember_B_wait (R.G.degree (R.pos u i)) (PP.revN R u i)
      (viewOf (R.lt u i)) (PP.os R u i) (by rw [hme]; exact h0) (by rw [hme]; exact hm)
      ⟨_, hmem, (PP.isMem_iff R u j).2 ((hmemU j).2 hjm), hj0⟩
    rw [← hstep, hme] at hwt
    have hS : PP.StR R.G x G h (PP.out R u i).reg
        (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
      rw [hwt]
      exact ⟨hg, hhd, hm, Or.inr (Or.inl ⟨hv, h0, hsl, hfs, hj⟩)⟩
    obtain ⟨q1, q2, q3, q4⟩ := post (by rw [hwt]; rfl) hS
    refine ⟨q1, q2, by rw [q3, hwt], fun _ hno => absurd hj0 (hno h0 j hjm), fun h' => ?_,
      fun _ => ?_⟩
    · rw [q4, hwt] at h'; simp only at h'; omega
    · rw [q4, hwt]; simp only; omega
  · have hno : ∀ v ∈ PP.os R u i, isMem v = true → v.r.stage ≠ 0 := by
      intro v hv' hmv
      obtain ⟨j, -, -, rfl⟩ := PP.mem_os' R hv'
      have hjm := (hmemU j).1 ((PP.isMem_iff R u j).1 hmv)
      exact fun h0' => hA ⟨j, hjm, h0'⟩
    rcases PP.stepMember_B_go (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i))
        (PP.os R u i) (by rw [hme]; exact h0) (by rw [hme]; exact hm) hno with
      ⟨hjp, hgo⟩ | ⟨hj0, hgo⟩
    · rw [← hstep, hme] at hgo
      rw [hme] at hjp
      have hjd : r.jport < R.G.degree x := hj hjp
      have hjD : r.jport < D := lt_of_lt_of_le hjd hdx
      have hq : PP.revN R u i r.jport = (R.G.rev (R.pos u i) ⟨r.jport, hjD⟩).val := by
        simp [PP.revN, hjD]
      obtain ⟨p1, p2, p3, p4, p5⟩ := PP.push_f r (PP.revN R u i r.jport)
      have p6 := PP.push0 r (PP.revN R u i r.jport) hsl
      have hS : PP.StR R.G x G h (PP.out R u i).reg
          (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
        rw [hgo]
        simp only
        rw [PP.toAct_some hjD]
        unfold PP.StR PP.WalkOk PP.stk
        simp only
        rw [p1, p2, p3, p4, p5, p6, hsl, hfs, hg, hhd, hm]
        refine ⟨by simp, by simp, by simp, Or.inr (Or.inr (Or.inl ⟨⟨by simp, by simp, by simp,
          Or.inl ⟨by simp, by simp, by simp⟩⟩, ?_⟩))⟩
        simp only [zero_add, List.take_succ_cons, List.take_zero, List.reverse_cons,
          List.reverse_nil, List.nil_append]
        rw [hq]
        simp only [stepTo]
        rw [PP.back_push R.G (R.pos u i) ⟨r.jport, hjD⟩ (by rw [hv]; exact hjd) []]
        simp [PP.back, hv]
      obtain ⟨q1, q2, q3, q4⟩ := post (by rw [hgo]; rfl) hS
      have hmu : PP.mu (PP.out R u i).reg = 9 := by
        rw [hgo]; unfold PP.mu PP.wmu; simp only; rw [p5, hsl]; simp
      have hmu0 : PP.mu r = 10 := by simp [PP.mu, h0]
      refine ⟨q1, q2, by omega, fun _ _ => by omega, fun h' => ?_, fun hA' => absurd hA' hA⟩
      rw [q4, hgo] at h'; simp only at h'; omega
    · rw [← hstep, hme] at hgo
      have hS : PP.StR R.G x G h (PP.out R u i).reg
          (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
        rw [hgo]
        simp only [stepTo, toAct]
        exact ⟨hg, hhd, hm, Or.inr (Or.inr (Or.inr ⟨hv, rfl⟩))⟩
      obtain ⟨q1, q2, q3, q4⟩ := post (by rw [hgo]; rfl) hS
      have hmu : PP.mu (PP.out R u i).reg = 0 := by rw [hgo]; simp [PP.mu]
      have hmu0 : PP.mu r = 10 := by simp [PP.mu, h0]
      refine ⟨q1, q2, by omega, fun _ _ => by omega, fun h' => ?_, fun hA' => absurd hA' hA⟩
      rw [q4, hgo] at h'; simp at h'

open Classical in
theorem PP.step_C {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (_hnd : ¬ PP.AllDn R t x u) {i : Fin k} (hi : IsMember R t i)
    (ha : i ∈ R.act u)
    (hg : (decode (R.lt u i).reg).gsz = G) (hhd : (decode (R.lt u i).reg).head = h)
    (hm : (decode (R.lt u i).reg).mode = 0) (hw : PP.WalkOk (decode (R.lt u i).reg))
    (hbk : PP.back R.G ((PP.stk (decode (R.lt u i).reg)).take
      (decode (R.lt u i).reg).slen).reverse (R.pos u i) = some x) :
    PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
    PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
    (0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
        ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
      PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) ∧
    ((decode (R.lt (u + 1) i).reg).stage = 0 → (decode (R.lt u i).reg).stage = 0) ∧
    ((∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
      (decode (R.lt (u + 1) i).reg).stage ≤ 1) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hph
  have hGk : G ≤ k := by
    rw [← hGc]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hmemU : ∀ j, IsMember R u j ↔ IsMember R t j := by
    intro j; unfold IsMember; rw [hP1 j]
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := (hmemU i).2 hi
  have hr0 : (R.lt u i).mem.data.val ≠ 0 := by omega
  have hstep : PP.out R u i = stepMember (R.G.degree (R.pos u i)) (PP.revN R u i)
      (viewOf (R.lt u i)) (PP.os R u i) := PP.step_member _ _ _ _ hrole
  -- the common conclusion from the step's output
  have post : (PP.out R u i).role = (R.lt u i).mem.data.val →
      PP.StR R.G x G h (PP.out R u i).reg
        (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) →
      PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
      (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
      PP.mu (decode (R.lt (u + 1) i).reg) = PP.mu (PP.out R u i).reg ∧
      (decode (R.lt (u + 1) i).reg).stage = (PP.out R u i).reg.stage := by
    intro hor hS
    have hlt : (PP.out R u i).role < rootedDs := by rw [hor]; show _ < 4; omega
    obtain ⟨e1, e2, e3⟩ := PP.act_eq R ha hr0 hlt
    rw [e2, e3, (hb i).1, e1, hor]
    obtain ⟨f1, f2, f3⟩ := PP.StR_finish R.G x G h _ _ hGk hh hS
    exact ⟨f1, rfl, f2, f3⟩
  generalize hr : decode (R.lt u i).reg = r at *
  have hme : (viewOf (R.lt u i)).r = r := hr
  have hmrole : (viewOf (R.lt u i)).role = (R.lt u i).mem.data.val := rfl
  have hdx := R.G.degree_le x
  -- walking
  have hst2 : r.stage = 2 := hw.1
  have hwk := PP.stepMember_C (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i))
    (PP.os R u i) (by rw [hme]; exact hst2)
  rw [← hstep] at hwk
  have hres := PP.walk_spec (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i))
    (PP.os R u i) (by rw [hme]; exact hw)
  rw [← hwk, hme] at hres
  have hor : (PP.out R u i).role = (R.lt u i).mem.data.val := by
    rw [hwk]; exact walk_role _ _ _ _
  have hdv := R.G.degree_le (R.pos u i)
  have hm1 : PP.mu r = PP.wmu r := by simp [PP.mu, hst2]
  have hlast : (∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
      (decode (R.lt (u + 1) i).reg).stage ≤ 1 := by
    intro hA'; have := hP4 hA' i hi; rw [hr] at this; omega
  obtain ⟨w1, w2, w3, ⟨q, hq, hmv, hsl', htk, hwok, hlt⟩ | ⟨hmv, hsl', hstk', hend⟩⟩ := hres
  · have hqD : q < D := lt_of_lt_of_le hq hdv
    have hS : PP.StR R.G x G h (PP.out R u i).reg
        (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
      rw [hmv, PP.toAct_some hqD]
      refine ⟨w1.trans hg, w2.trans hhd, w3.trans hm, Or.inr (Or.inr (Or.inl ⟨hwok, ?_⟩))⟩
      rw [hsl', htk, List.reverse_append]
      rw [show PP.revN R u i q = (R.G.rev (R.pos u i) ⟨q, hqD⟩).val by simp [PP.revN, hqD]]
      show PP.back R.G ((R.G.rev (R.pos u i) ⟨q, hqD⟩).val ::
        ((PP.stk r).take r.slen).reverse) (R.G.nbr (R.pos u i) ⟨q, hqD⟩) = some x
      rw [PP.back_push R.G _ _ hq]
      exact hbk
    obtain ⟨q1, q2, q3, q4⟩ := post hor hS
    have hm2 : PP.mu (PP.out R u i).reg = PP.wmu (PP.out R u i).reg := by
      simp [PP.mu, hwok.1]
    refine ⟨q1, q2, by rw [q3, hm2, hm1]; omega, fun _ _ => by rw [q3, hm2, hm1]; omega,
      fun h' => ?_, hlast⟩
    rw [q4, hwok.1] at h'; omega
  · have hs1 := hw.2.1
    have hs5 := hw.2.2.1
    rw [PP.take_stk r r.slen hs1 hs5] at hbk
    obtain ⟨hp, hbk'⟩ := PP.back_pop R.G hbk
    have hpD : getS r r.slen < D := lt_of_lt_of_le hp hdv
    have hwpos : 0 < PP.wmu r := by
      unfold PP.wmu; split_ifs <;> omega
    rcases hend with ⟨h0', h3'⟩ | ⟨hwok, hlt⟩
    · have hs0 : r.slen - 1 = 0 := by omega
      rw [hs0] at hbk'
      simp only [List.take_zero, List.reverse_nil, PP.back, Option.some.injEq] at hbk'
      have hS : PP.StR R.G x G h (PP.out R u i).reg
          (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
        rw [hmv, PP.toAct_some hpD]
        exact ⟨w1.trans hg, w2.trans hhd, w3.trans hm, Or.inr (Or.inr (Or.inr ⟨hbk', h3'⟩))⟩
      obtain ⟨q1, q2, q3, q4⟩ := post hor hS
      have hm2 : PP.mu (PP.out R u i).reg = 0 := by simp [PP.mu, h3']
      refine ⟨q1, q2, by omega, fun _ _ => by omega, fun h' => ?_, hlast⟩
      rw [q4, h3'] at h'; omega
    · have hS : PP.StR R.G x G h (PP.out R u i).reg
          (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
        rw [hmv, PP.toAct_some hpD]
        refine ⟨w1.trans hg, w2.trans hhd, w3.trans hm, Or.inr (Or.inr (Or.inl ⟨hwok, ?_⟩))⟩
        rw [hstk', hsl']
        exact hbk'
      obtain ⟨q1, q2, q3, q4⟩ := post hor hS
      have hm2 : PP.mu (PP.out R u i).reg = PP.wmu (PP.out R u i).reg := by
        simp [PP.mu, hwok.1]
      refine ⟨q1, q2, by rw [q3, hm2, hm1]; omega, fun _ _ => by rw [q3, hm2, hm1]; omega,
        fun h' => ?_, hlast⟩
      rw [q4, hwok.1] at h'; omega

open Classical in
theorem PP.step_D {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (hnd : ¬ PP.AllDn R t x u) {i : Fin k} (hi : IsMember R t i)
    (ha : i ∈ R.act u)
    (hg : (decode (R.lt u i).reg).gsz = G) (hhd : (decode (R.lt u i).reg).head = h)
    (hm : (decode (R.lt u i).reg).mode = 0) (hv : R.pos u i = x)
    (h0 : (decode (R.lt u i).reg).stage = 3) :
    PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
    PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
    (0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
        ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
      PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) ∧
    ((decode (R.lt (u + 1) i).reg).stage = 0 → (decode (R.lt u i).reg).stage = 0) ∧
    ((∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
      (decode (R.lt (u + 1) i).reg).stage ≤ 1) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hph
  have hGk : G ≤ k := by
    rw [← hGc]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hmemU : ∀ j, IsMember R u j ↔ IsMember R t j := by
    intro j; unfold IsMember; rw [hP1 j]
  have hrole : (R.lt u i).mem.data.val = 2 ∨ (R.lt u i).mem.data.val = 3 := (hmemU i).2 hi
  have hr0 : (R.lt u i).mem.data.val ≠ 0 := by omega
  have hstep : PP.out R u i = stepMember (R.G.degree (R.pos u i)) (PP.revN R u i)
      (viewOf (R.lt u i)) (PP.os R u i) := PP.step_member _ _ _ _ hrole
  -- the common conclusion from the step's output
  have post : (PP.out R u i).role = (R.lt u i).mem.data.val →
      PP.StR R.G x G h (PP.out R u i).reg
        (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) →
      PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
      (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
      PP.mu (decode (R.lt (u + 1) i).reg) = PP.mu (PP.out R u i).reg ∧
      (decode (R.lt (u + 1) i).reg).stage = (PP.out R u i).reg.stage := by
    intro hor hS
    have hlt : (PP.out R u i).role < rootedDs := by rw [hor]; show _ < 4; omega
    obtain ⟨e1, e2, e3⟩ := PP.act_eq R ha hr0 hlt
    rw [e2, e3, (hb i).1, e1, hor]
    obtain ⟨f1, f2, f3⟩ := PP.StR_finish R.G x G h _ _ hGk hh hS
    exact ⟨f1, rfl, f2, f3⟩
  generalize hr : decode (R.lt u i).reg = r at *
  have hme : (viewOf (R.lt u i)).r = r := hr
  have hmrole : (viewOf (R.lt u i)).role = (R.lt u i).mem.data.val := rfl
  have hdx := R.G.degree_le x
  -- RET: waits for the others
  have hnot : ∃ a, IsMember R t a ∧ ¬ (R.pos u a = x ∧ (decode (R.lt u a).reg).stage = 3) := by
    by_contra hc
    exact hnd (fun a ha => by by_contra h'; exact hc ⟨a, ha, h'⟩)
  obtain ⟨a, ham, han⟩ := hnot
  have hcnt : (((viewOf (R.lt u i) :: PP.os R u i).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length ≠ (viewOf (R.lt u i)).r.gsz := by
    rw [List.filter_filter, PP.count' R u i _ (Finset.univ.filter (fun j => R.pos u j = x ∧
      IsMember R t j ∧ (decode (R.lt u j).reg).stage = 3)), hme, hg]
    · intro he
      have hsub : Finset.univ.filter (fun j => R.pos u j = x ∧
          IsMember R t j ∧ (decode (R.lt u j).reg).stage = 3) ⊂
          Finset.univ.filter (fun j => IsMember R t j) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, by simp [ham], ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h' => han ⟨h'.1, h'.2.2⟩
        · intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h' => h'.2.1
      have := Finset.card_lt_card hsub
      omega
    · intro j
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      show _ ↔ _ ∧ ([3, 4].contains (viewOf (R.lt u j)).r.stage &&
        isMem (viewOf (R.lt u j))) = true
      rw [Bool.and_eq_true, PP.isMem_iff]
      show _ ↔ _ ∧ [3, 4].contains (decode (R.lt u j).reg).stage = true ∧ IsMember R u j
      constructor
      · rintro ⟨hpj, hjm, hsj⟩
        exact ⟨hpj.trans hv.symm, by rw [hsj]; rfl, (hmemU j).2 hjm⟩
      · rintro ⟨hpj, hsj, hmj⟩
        have hjm := (hmemU j).1 hmj
        have h3 := PP.StR_stage (hP3 j hjm)
        refine ⟨hpj.trans hv, hjm, ?_⟩
        have : (decode (R.lt u j).reg).stage = 3 ∨ (decode (R.lt u j).reg).stage = 4 := by
          simpa using hsj
        omega
  have hwt := PP.stepMember_D (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i))
    (PP.os R u i) (by rw [hme]; exact h0) (by rw [hme]; exact hm) hcnt
  rw [← hstep, hme] at hwt
  have hS : PP.StR R.G x G h (PP.out R u i).reg
      (stepTo R.G (R.pos u i) (toAct D (PP.out R u i).move)) := by
    rw [hwt]
    exact ⟨hg, hhd, hm, Or.inr (Or.inr (Or.inr ⟨hv, h0⟩))⟩
  obtain ⟨q1, q2, q3, q4⟩ := post (by rw [hwt]; rfl) hS
  have hmu0 : PP.mu r = 0 := by simp [PP.mu, h0]
  refine ⟨q1, q2, by rw [q3, hwt], fun h' => by omega, fun h' => ?_, fun hA' => ?_⟩
  · rw [q4, hwt] at h'; simp only at h'; omega
  · have := hP4 hA' i hi; rw [hr] at this; omega

open Classical in
theorem PP.member_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (hnd : ¬ PP.AllDn R t x u) {i : Fin k} (hi : IsMember R t i)
    (ha : i ∈ R.act u) :
    PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
    PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
    (0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
        ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
      PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) ∧
    ((decode (R.lt (u + 1) i).reg).stage = 0 → (decode (R.lt u i).reg).stage = 0) ∧
    ((∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
      (decode (R.lt (u + 1) i).reg).stage ≤ 1) := by
  obtain ⟨hg, hhd, hm, hcase⟩ := hph.2.2.1 i hi
  rcases hcase with ⟨hv, h0⟩ | ⟨hv, h0, hsl, hfs, hj⟩ | ⟨hw, hbk⟩ | ⟨hv, h0⟩
  · exact PP.step_A R hb hGc hh hown hph hnd hi ha hg hhd hm hv h0
  · exact PP.step_B R hb hGc hh hown hph hnd hi ha hg hhd hm hv h0 hsl hfs hj
  · exact PP.step_C R hb hGc hh hown hph hnd hi ha hg hhd hm hw hbk
  · exact PP.step_D R hb hGc hh hown hph hnd hi ha hg hhd hm hv h0

open Classical in
theorem PP.other_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hph : PP.Ph R t x G h u) {j : Fin k} (hj : ¬ IsMember R t j) (ha : j ∈ R.act u) :
    (R.lt (u + 1) j).mem.data.val = (R.lt u j).mem.data.val ∧ R.pos (u + 1) j = R.pos u j := by
  obtain ⟨hP1, -, hP3, -⟩ := hph
  have hmemU : ∀ a, IsMember R u a ↔ IsMember R t a := fun a => by unfold IsMember; rw [hP1 a]
  have hr1 : (R.lt u j).mem.data.val = 1 := by
    have := hb j
    have hn : ¬ IsMember R u j := fun h' => hj ((hmemU j).1 h')
    unfold IsMember at hn; omega
  have hno : ∀ v ∈ PP.os R u j, isMem v = true → v.r.stage ≠ 4 := by
    intro v hv hmv
    obtain ⟨a, -, -, rfl⟩ := PP.mem_os' R hv
    have ham := (hmemU a).1 ((PP.isMem_iff R u a).1 hmv)
    have := PP.StR_stage (hP3 a ham)
    show (decode (R.lt u a).reg).stage ≠ 4
    omega
  have hout : PP.out R u j = ⟨1, (viewOf (R.lt u j)).r, none⟩ := by
    unfold PP.out
    rw [PP.step_settled _ _ _ _ hr1, PP.stepSettled_idle _ _ _ _ hno]
  have hlt : (PP.out R u j).role < rootedDs := by rw [hout]; show 1 < 4; omega
  obtain ⟨e1, -, e3⟩ := PP.act_eq R ha (by omega) hlt
  rw [hout] at e1 e3
  exact ⟨e1.trans hr1.symm, e3⟩

open Classical in
theorem PP.ph_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (hnd : ¬ PP.AllDn R t x u) :
    PP.Ph R t x G h (u + 1) ∧ ∀ i, IsMember R t i →
      PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
      (i ∈ R.act u → 0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
          ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
        PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := id hph
  have hrole : ∀ j, (R.lt (u + 1) j).mem.data.val = (R.lt u j).mem.data.val := by
    intro j
    by_cases ha : j ∈ R.act u
    · by_cases hj : IsMember R t j
      · exact (PP.member_step R hb hGc hh hown hph hnd hj ha).2.1
      · exact (PP.other_step R hb hph hj ha).1
    · rw [(R.hidle u j ha).2]
  have hS : ∀ i, IsMember R t i →
      PP.StR R.G x G h (decode (R.lt (u + 1) i).reg) (R.pos (u + 1) i) ∧
      ((decode (R.lt (u + 1) i).reg).stage = 0 → (decode (R.lt u i).reg).stage = 0) ∧
      ((∃ j, IsMember R t j ∧ (decode (R.lt u j).reg).stage = 0) →
        (decode (R.lt (u + 1) i).reg).stage ≤ 1) ∧
      PP.mu (decode (R.lt (u + 1) i).reg) ≤ PP.mu (decode (R.lt u i).reg) ∧
      (i ∈ R.act u → 0 < PP.mu (decode (R.lt u i).reg) → ((decode (R.lt u i).reg).stage = 1 →
          ∀ j, IsMember R t j → (decode (R.lt u j).reg).stage ≠ 0) →
        PP.mu (decode (R.lt (u + 1) i).reg) < PP.mu (decode (R.lt u i).reg)) := by
    intro i hi
    by_cases ha : i ∈ R.act u
    · obtain ⟨a1, -, a3, a4, a5, a6⟩ := PP.member_step R hb hGc hh hown hph hnd hi ha
      exact ⟨a1, a5, a6, a3, fun _ => a4⟩
    · obtain ⟨e1, e2⟩ := R.hidle u i ha
      rw [e1, e2]
      exact ⟨hP3 i hi, id, fun hA => hP4 hA i hi, le_rfl, fun h' => absurd h' ha⟩
  refine ⟨⟨fun j => (hrole j).trans (hP1 j), fun j hj => ?_, fun i hi => (hS i hi).1,
    fun ⟨a, ham, ha0⟩ i hi => (hS i hi).2.2.1 ⟨a, ham, (hS a ham).2.1 ha0⟩⟩,
    fun i hi => ⟨(hS i hi).2.2.2.1, (hS i hi).2.2.2.2⟩⟩
  by_cases ha : j ∈ R.act u
  · exact (PP.other_step R hb hph hj ha).2.trans (hP2 j hj)
  · exact (R.hidle u j ha).1.trans (hP2 j hj)

open Classical in
theorem PP.ph_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ u, t ≤ u → ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (h0 : PP.Ph R t x G h t) :
    ∀ m, (∀ u, t ≤ u → u < t + m → ¬ PP.AllDn R t x u) → PP.Ph R t x G h (t + m) := by
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hnd
    exact (PP.ph_step R (hb (t + m) (by omega)) hGc hh hown
      (ih (fun u h1 h2 => hnd u h1 (by omega))) (hnd (t + m) (by omega) (by omega))).1

open Classical in
theorem PP.mu_mono {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ u, t ≤ u → ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (h0 : PP.Ph R t x G h t) (a b : ℕ) (hab : a ≤ b)
    (hnd : ∀ u, t ≤ u → u < t + b → ¬ PP.AllDn R t x u) :
    ∀ i, IsMember R t i →
      PP.mu (decode (R.lt (t + b) i).reg) ≤ PP.mu (decode (R.lt (t + a) i).reg) := by
  induction b, hab using Nat.le_induction with
  | base => intro i _; exact le_rfl
  | succ b hab ih =>
    intro i hi
    have hPh := PP.ph_run R hb hGc hh hown h0 b (fun u h1 h2 => hnd u h1 (by omega))
    have hst := PP.ph_step R (hb (t + b) (by omega)) hGc hh hown hPh (hnd (t + b) (by omega)
      (by omega))
    exact ((hst.2 i hi).1).trans (ih (fun u h1 h2 => hnd u h1 (by omega)) i hi)

open Classical in
theorem PP.epochs {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {x : Fin n} {G h : ℕ}
    (hb : ∀ u, t ≤ u → ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hh : h < k)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (h0 : PP.Ph R t x G h t) :
    ∀ j, j ≤ 11 → ∀ s, EpochsBy (fun u => R.act (t + u)) j s →
      (∀ u, t ≤ u → u < t + s → ¬ PP.AllDn R t x u) →
      ∀ i, IsMember R t i → PP.mu (decode (R.lt (t + s) i).reg) ≤ 11 - j := by
  intro j
  induction j with
  | zero =>
    intro _ s _ hnd i hi
    have hPh := PP.ph_run R hb hGc hh hown h0 s hnd
    exact PP.mu_le (hPh.2.2.1 i hi)
  | succ j ih =>
    intro hj s' hE hnd i hi
    obtain ⟨s, hs, hEj, hall⟩ := hE
    have hnd' : ∀ u, t ≤ u → u < t + s → ¬ PP.AllDn R t x u := fun u h1 h2 => hnd u h1 (by omega)
    have hIH := ih (by omega) s hEj hnd'
    obtain ⟨u, hu1, hu2, hua⟩ := hall i
    have hmono := PP.mu_mono R hb hGc hh hown h0
    have hA : PP.mu (decode (R.lt (t + u) i).reg) ≤ 11 - j :=
      (hmono s u hu1 (fun v h1 h2 => hnd v h1 (by omega)) i hi).trans (hIH i hi)
    have hB : PP.mu (decode (R.lt (t + s') i).reg) ≤ PP.mu (decode (R.lt (t + (u + 1)) i).reg) :=
      hmono (u + 1) s' (by omega) hnd i hi
    have hPh := PP.ph_run R hb hGc hh hown h0 u (fun v h1 h2 => hnd v h1 (by omega))
    have hst := (PP.ph_step R (hb (t + u) (by omega)) hGc hh hown hPh
      (hnd (t + u) (by omega) (by omega))).2 i hi
    rw [show t + (u + 1) = t + u + 1 by omega] at hB
    rcases Nat.lt_or_ge (PP.mu (decode (R.lt (t + u) i).reg)) (11 - j) with hlt | hge
    · have := hst.1; omega
    · have hpos : 0 < PP.mu (decode (R.lt (t + u) i).reg) := by omega
      have hstr := hst.2 hua hpos (fun h1 a ham ha0 => by
        have hmi : PP.mu (decode (R.lt (t + u) i).reg) = 10 := by simp [PP.mu, h1]
        have hma : PP.mu (decode (R.lt (t + u) a).reg) = 11 := by simp [PP.mu, ha0]
        have := (hmono s u hu1 (fun v h1 h2 => hnd v h1 (by omega)) a ham).trans (hIH a ham)
        omega)
      omega

open Classical in
theorem PP.returned {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t u : ℕ}
    {x : Fin n} {G h : ℕ}
    (hGc : (Finset.univ.filter (fun j => IsMember R t j)).card = G) (hG0 : 0 < G)
    (hown : ∃ o, R.lab o = h ∧ (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o))
    (hph : PP.Ph R t x G h u) (hall : PP.AllDn R t x u) : Returned R u := by
  obtain ⟨hP1, hP2, hP3, -⟩ := hph
  have hmemU : ∀ a, IsMember R u a ↔ IsMember R t a := fun a => by unfold IsMember; rw [hP1 a]
  refine ⟨G, h, ?_, hG0, fun i j hi hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← hGc]
    exact congrArg Finset.card (Finset.filter_congr (fun a _ => hmemU a))
  · rw [(hall i ((hmemU i).1 hi)).1, (hall j ((hmemU j).1 hj)).1]
  · have hi' := (hmemU i).1 hi
    obtain ⟨g1, g2, g3, -⟩ := hP3 i hi'
    exact ⟨(hall i hi').2, g1, g2, g3⟩
  · obtain ⟨o, hlo, ho⟩ := hown
    refine ⟨o, hlo, ?_, ?_⟩
    · rw [(hall i ((hmemU i).1 hi)).1]
      rcases ho with ⟨h1, h2⟩ | h1
      · have hnm : ¬ IsMember R t o := by unfold IsMember; omega
        exact (hP2 o hnm).trans h2
      · exact (hall o h1).1
    · rcases ho with ⟨h1, -⟩ | h1
      · exact Or.inl ((hP1 o).trans h1)
      · exact Or.inr ((hmemU o).2 h1)

/-- **Probe phase**: from a DFS barrier, within `E` epochs every scout is back at the head in
stage `RET`. -/
theorem rootedRule_probePhase : ∃ E : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → (∀ u, t0 ≤ u → MacroInv R u) →
    ∀ t, t0 ≤ t → Barrier R t → (∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0) →
    ∀ r, EpochsBy (fun u => R.act (t + u)) E r → ∃ t1, t < t1 ∧ t1 ≤ t + r ∧ Returned R t1 := by
  classical
  refine ⟨11, fun n D k R _ t0 hinit hinv t ht hbar hmode0 r hr => ?_⟩
  have hbar' := hbar
  obtain ⟨⟨i0, hi0⟩, hbar2⟩ := hbar'
  obtain ⟨x, hx⟩ : ∃ x, R.pos t i0 = x := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h, (decode (R.lt t i0).reg).head = h := ⟨_, rfl⟩
  obtain ⟨G, m, hGc, -, hctx⟩ := (hinv t ht).2.2.1 hbar
  have hm0 : m = 0 := by rw [← (hctx i0 i0 hi0 hi0).2.1]; exact hmode0 i0 hi0
  obtain ⟨o, hlo, hpo, hro⟩ := (hinv t ht).2.2.2.1 hbar i0 hi0 (hmode0 i0 hi0)
  have hh : h < k := by rw [← hhdef, ← hlo]; exact R.hlabk o
  have hown : ∃ o, R.lab o = h ∧
      (((R.lt t o).mem.data.val = 1 ∧ R.pos t o = x) ∨ IsMember R t o) := by
    refine ⟨o, hlo.trans hhdef, ?_⟩
    rcases hro with h1 | h1
    · exact Or.inl ⟨h1, hpo.trans hx⟩
    · exact Or.inr h1
  have hG0 : 0 < G := by
    rw [← hGc]; exact Finset.card_pos.mpr ⟨i0, by simp [hi0]⟩
  have hb : ∀ u, t ≤ u → ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3 := fun u hu => basic_run R hinit u (le_trans ht hu)
  have hPh0 : PP.Ph R t x G h t := by
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun i hi => ?_, fun _ i hi => ?_⟩
    · obtain ⟨g1, g2, g3, -⟩ := hctx i i0 hi hi0
      exact ⟨g1, (g3 hm0).trans hhdef, g2.trans hm0,
        Or.inl ⟨(hbar2 i i0 hi hi0).1.trans hx, (hbar2 i i0 hi hi0).2⟩⟩
    · rw [(hbar2 i i0 hi hi0).2]; omega
  by_contra hcon
  have hnd : ∀ m, m ≤ r + 1 → ∀ u, t ≤ u → u < t + m → ¬ PP.AllDn R t x u := by
    intro m
    induction m with
    | zero => intro _ u h1 h2; omega
    | succ m ih =>
      intro hm u h1 h2 hall
      rcases Nat.lt_or_ge u (t + m) with hu | hu
      · exact ih (by omega) u h1 hu hall
      · have hu' : u = t + m := by omega
        subst hu'
        rcases Nat.eq_zero_or_pos m with hz | hpos
        · subst hz
          have := (hall i0 hi0).2
          rw [Nat.add_zero, (hbar2 i0 i0 hi0 hi0).2] at this
          omega
        · have hPh := PP.ph_run R hb hGc hh hown hPh0 m (ih (by omega))
          exact hcon ⟨t + m, by omega, by omega, PP.returned R hGc hG0 hown hPh hall⟩
  have hPh := PP.ph_run R hb hGc hh hown hPh0 r (hnd r (by omega))
  have hmu := PP.epochs R hb hGc hh hown hPh0 11 le_rfl r hr (hnd r (by omega))
  exact hnd (r + 1) le_rfl (t + r) (by omega) (by omega) (fun i hi =>
    PP.mu_zero (hPh.2.2.1 i hi) (by have := hmu i hi; omega))

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
