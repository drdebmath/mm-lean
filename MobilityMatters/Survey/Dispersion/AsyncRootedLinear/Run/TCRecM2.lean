module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCMsOk

@[expose] public section

/-!
# Runs of `rootedRule`: `RecOk` M2 after one round (#3842 piece)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `RecOk` M2 holds at round `t + 1` | `TC.rec_m2_core` | PROVED (used by `TC.rec_m2` in `Run/TCTreeAck.lean`) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

def TC.rmO (r : Reg) : Reg :=
  { loop0 := r.loop0, ptr := r.ptr, tick := r.tick, par := r.par, pPort := r.pPort, pAt := r.pAt,
    fLab := r.fLab, aPort := r.aPort, dep := r.dep }

def TC.if3 (role x : ℕ) : ℕ := if role = 3 then x else 0

def TC.rmV (v : View) : View where
  lab := v.lab
  role := v.role
  r := { job := v.r.job, rk := v.r.rk, rLab := v.r.rLab, rQA := v.r.rQA, rQM := v.r.rQM,
         fLab := TC.if3 v.role v.r.fLab, aPort := TC.if3 v.role v.r.aPort,
         opn := TC.if3 v.role v.r.opn }

def TC.rmOV (v : View) : View := ⟨v.lab, 0, TC.rmO v.r⟩

def TC.dpj (d : Dec) : List ℕ := [d.kind, d.port, d.new, d.oreg.tick, d.g', d.head', d.mode', d.carry']

theorem TC.rm_filter3 (ms : List View) :
    (ms.map TC.rmV).filter (fun h => h.role == 3) = (ms.filter (fun h => h.role == 3)).map TC.rmV := by
  rw [List.filter_map]; rfl

theorem TC.rm_filter2 (ms : List View) :
    (ms.map TC.rmV).filter (fun h => h.role == 2) = (ms.filter (fun h => h.role == 2)).map TC.rmV := by
  rw [List.filter_map]; rfl

theorem TC.rm_find (hs : List View) (hr : ∀ h ∈ hs, h.role = 3) (p : View → Bool)
    (hp : ∀ h ∈ hs, p (TC.rmV h) = p h) :
    (hs.map TC.rmV).find? p = (hs.find? p).map TC.rmV := by
  induction hs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons]
    rw [hp a List.mem_cons_self]
    cases p a
    · simp only
      exact ih (fun h hh => hr h (List.mem_cons_of_mem _ hh)) (fun h hh => hp h (List.mem_cons_of_mem _ hh))
    · rfl

theorem TC.rm_r3 (h : View) (hr : h.role = 3) :
    (TC.rmV h).r.fLab = h.r.fLab ∧ (TC.rmV h).r.aPort = h.r.aPort ∧ (TC.rmV h).r.opn = h.r.opn := by
  simp [TC.rmV, TC.if3, hr]

theorem TC.rm_findRec (hs : List View) (hr : ∀ h ∈ hs, h.role = 3) (a q : ℕ) :
    findRec (hs.map TC.rmV) a q = findRec hs a q := by
  unfold findRec
  rw [TC.rm_find hs hr _ (fun h hh => by rw [(TC.rm_r3 h (hr h hh)).1, (TC.rm_r3 h (hr h hh)).2.1])]
  rw [Option.map_map]; rfl

theorem TC.rm_resolve (ms : List View) (v : View) :
    resolve (ms.map TC.rmV) (TC.rmV v) = resolve ms v := by
  have hr : ∀ h ∈ ms.filter (fun h => h.role == 3), h.role = 3 := by
    intro h hh; simpa using (List.mem_filter.mp hh).2
  unfold resolve
  simp only [TC.rm_filter3, TC.rm_findRec _ hr]
  rfl

theorem TC.rm_depthL (hs : List View) (hr : ∀ h ∈ hs, h.role = 3) :
    ∀ f ℓ, depthL (hs.map TC.rmV) f ℓ = depthL hs f ℓ
  | 0, _ => rfl
  | f + 1, ℓ => by
    simp only [depthL]
    rw [TC.rm_find hs hr _ (fun h _ => rfl)]
    rcases hf : hs.find? (fun h => h.lab == ℓ) with _ | h
    · rw [hf]; rfl
    · have hm := hr h (List.mem_of_find?_eq_some hf)
      rw [hf]
      simp only [Option.map_some, (TC.rm_r3 h hm).1, TC.rm_depthL hs hr f]

theorem TC.foldl_congr' {α β : Type*} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self a]
    exact TC.foldl_congr' f g l _ (fun y hy b => h y (List.mem_cons_of_mem _ hy) b)

theorem TC.rm_ehL (hs : List View) (hr : ∀ h ∈ hs, h.role = 3) :
    ∀ f ℓ op, ehL (hs.map TC.rmV) f ℓ op = ehL hs f ℓ op
  | 0, _, _ => rfl
  | f + 1, ℓ, op => by
    simp only [ehL]
    rw [List.filter_map, List.foldl_map]
    have hfe : List.filter ((fun h : View => h.r.fLab == ℓ + 2) ∘ TC.rmV) hs =
        List.filter (fun h : View => h.r.fLab == ℓ + 2) hs := by
      apply List.filter_congr
      intro h hh
      simp only [Function.comp_apply, (TC.rm_r3 h (hr h hh)).1]
    rw [hfe]
    apply TC.foldl_congr'
    intro x hx b
    have hx3 := hr x (List.mem_filter.mp hx).1
    simp only [(TC.rm_r3 x hx3).2.2, TC.rm_ehL hs hr f]
    rfl

theorem TC.rm_vacOK (hs : List View) (hr : ∀ h ∈ hs, h.role = 3) (ℓ fl : ℕ) (opn : Bool) :
    vacOK (hs.map TC.rmV) ℓ fl opn = vacOK hs ℓ fl opn := by
  unfold vacOK
  rw [TC.rm_depthL hs hr, TC.rm_ehL hs hr]


theorem TC.rm_decideM (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    decideDfs deg revN o (ms.map TC.rmV) G = decideDfs deg revN o ms G := by
  have hr : ∀ h ∈ ms.filter (fun h => h.role == 3), h.role = 3 := by
    intro h hh; simpa using (List.mem_filter.mp hh).2
  have hP : (ms.map TC.rmV).filterMap (fun m => if 0 < m.r.job then
      some (m.r.job - 1, resolve (ms.map TC.rmV) m) else none) =
      ms.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none) := by
    rw [List.filterMap_map]
    congr 1
    funext m
    simp only [Function.comp_apply, TC.rm_resolve]
    rfl
  have hU : ((ms.map TC.rmV).filter (fun m => m.role == 2)).map (·.lab) =
      (ms.filter (fun m => m.role == 2)).map (·.lab) := by
    rw [TC.rm_filter2, List.map_map]; rfl
  have hUh : (((ms.map TC.rmV).filter (fun m => m.role == 2)).headD ⟨0, 0, {}⟩).lab =
      ((ms.filter (fun m => m.role == 2)).headD ⟨0, 0, {}⟩).lab := by
    rw [TC.rm_filter2]
    cases ms.filter (fun m => m.role == 2) <;> rfl
  have hUl : ((ms.map TC.rmV).filter (fun m => m.role == 2)).length =
      (ms.filter (fun m => m.role == 2)).length := by
    rw [TC.rm_filter2, List.length_map]
  unfold decideDfs
  simp only [hP, TC.rm_filter3, TC.rm_vacOK _ hr, hU, hUh, hUl]

theorem TC.rm_tick (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.tick = 1 - o.r.tick := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.rm_oreg_hg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.head = o.r.head ∧ (decideDfs deg revN o ms G).oreg.gsz = o.r.gsz := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem TC.rm_decideO (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    TC.dpj (decideDfs deg revN o ms G) = TC.dpj (decideDfs deg revN (TC.rmOV o) ms G) := by
  have hpo : probeOrder deg revN (TC.rmOV o).r = probeOrder deg revN o.r := rfl
  unfold TC.dpj
  rw [TC.rm_tick, TC.rm_tick]
  unfold decideDfs
  simp only [hpo]
  simp only [TC.rmOV, TC.rmO]
  generalize probeOrder deg revN o.r = order
  generalize List.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none) ms = P
  generalize List.filter (fun h => h.role == 3) ms = H
  generalize List.map (fun x => x.1) (List.filter (fun e => e.2.isNone) P) = U
  by_cases h1 : (o.r.loop0 == 0 && P.any fun e => order.getD e.1 0 == 0 && e.2 == some o.lab) = true
  · simp only [h1, ↓reduceIte]
  · rw [Bool.not_eq_true] at h1
    simp only [h1, ↓reduceIte, Bool.false_eq_true]
    cases U with
    | nil =>
      dsimp only
      by_cases h2 : order.length ≤ o.r.ptr + G
      · by_cases h3 : decide (0 < o.r.par) = true
        · have h3' : 0 < o.r.par := by simpa using h3
          simp only [h2, h3', decide_true, ↓reduceIte]
          rfl
        · have h3' : ¬ 0 < o.r.par := by simpa using h3
          simp only [h2, h3', decide_false, ↓reduceIte, Bool.false_eq_true]
          try rfl
      · simp only [h2, ↓reduceIte]
    | cons i0 is => rfl

/-! ## One step, on views -/

theorem TC.rm_setS_tick (r : Reg) (i q : ℕ) : (setS r i q).tick = r.tick := by
  unfold setS; split <;> rfl

theorem TC.rm_setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl

theorem TC.rm_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    (walk deg revN me os).reg.tick = me.r.tick ∧ (walk deg revN me os).reg.stage ≠ 4 := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst]
  all_goals (split <;> simp [hst])

theorem TC.rm_exec_tick (me : View) : (execute me).reg.tick = me.r.tick := by
  unfold execute
  dsimp only
  split_ifs <;> rfl

/-- The `DEC` record a member writes, with its scout fields and group context kept. -/
def TC.DecOf (r' r : Reg) (d : Dec) : Prop :=
  r'.stage = 4 ∧ r'.dkind = d.kind ∧ r'.dport = d.port ∧ r'.dnew = d.new ∧ r'.dtgt = d.oreg.tick ∧
    r'.dG = d.g' ∧ r'.dhead = d.head' ∧ r'.dmode = d.mode' ∧ r'.dcarry = d.carry' ∧
    r'.job = r.job ∧ r'.rk = r.rk ∧ r'.rLab = r.rLab ∧ r'.rQA = r.rQA ∧ r'.rQM = r.rQM ∧
    r'.gsz = r.gsz ∧ r'.head = r.head ∧ r'.mode = r.mode

/-- **The tick of a member** changes only for a designee (which resets it) or by the
acknowledgement of a helper owner (which flips it, against its own record). -/
theorem TC.rm_member_tick (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).reg.tick = me.r.tick ∨
    (me.r.stage = 3 ∧ ∃ o, (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
      me.lab + 1 = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new) ∨
    (me.r.stage = 4 ∧ me.r.tick ≠ me.r.dtgt ∧
      (stepMember deg revN me os).reg.tick = 1 - me.r.tick) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inl (TC.rm_walk deg revN me os h2).1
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
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | exact Or.inl rfl
        | exact Or.inl (TC.rm_exec_tick _)
        | exact Or.inl (TC.rm_setS_tick _ _ _)
        | (refine Or.inr (Or.inl ⟨by simp, ?_⟩)
           have hc := ‹(_ && _) = true›
           simp only [Bool.and_eq_true, beq_iff_eq] at hc
           exact ⟨_, hc⟩)
        | (refine Or.inr (Or.inr ⟨by simp, ?_, TC.rm_tick _ _ _ _ _⟩); simp_all)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl rfl
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl rfl
        | exact Or.inl (TC.rm_exec_tick _)

/-- **A settled agent** keeps its light, or acknowledges a decision of its group, which flips its
tick (as a settled agent or a vacating helper). -/
theorem TC.rm_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ ∨
    ((stepSettled deg revN me os).move = none ∧
      (stepSettled deg revN me os).reg.tick = 1 - me.r.tick ∧
      ((stepSettled deg revN me os).role = 1 ∨ ((stepSettled deg revN me os).role = 3 ∧
        (stepSettled deg revN me os).reg.dtgt = 1 - me.r.tick ∧
        (stepSettled deg revN me os).reg.head = me.lab)) ∧
      ∃ g0 ∈ os, isMem g0 = true ∧ g0.r.mode = 0 ∧ g0.r.head = me.lab ∧ g0.r.stage = 4 ∧
        me.r.tick ≠ g0.r.dtgt) := by
  unfold stepSettled
  simp only []
  split
  · exact Or.inl rfl
  · rename_i g0 hg0
    have hm := List.mem_of_mem_head? hg0
    rw [List.mem_filter] at hm
    have hq := hm.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    split_ifs with hc hv
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      refine Or.inr ⟨rfl, TC.rm_tick _ _ _ _ _, Or.inr ⟨rfl, TC.rm_tick _ _ _ _ _, rfl⟩,
        g0, hm.1, hq.1.1, hq.1.2, hq.2, hc.2, hc.1.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨rfl, TC.rm_tick _ _ _ _ _, Or.inl rfl,
        g0, hm.1, hq.1.1, hq.1.2, hq.2, hc.2, hc.1.2⟩
    · exact Or.inl rfl

theorem TC.rm_withDec_decOf (r : Reg) (d : Dec) : TC.DecOf (withDec r d) r d := by
  simp [TC.DecOf, withDec]

/-- A member that holds stage `DEC` in DFS mode after its step was in stage `3` or `4` in DFS mode. -/
theorem TC.rm_from4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : (stepMember deg revN me os).reg.stage = 4) (h0 : (stepMember deg revN me os).reg.mode = 0)
    (h1 : (stepMember deg revN me os).role ≠ 1) :
    (me.r.stage = 3 ∨ me.r.stage = 4) ∧ me.r.mode = 0 := by
  by_cases hs2 : me.r.stage = 2
  · exfalso
    simp only [stepMember, hs2, beq_self_eq_true, ite_true] at h4
    exact (TC.rm_walk deg revN me os hs2).2 h4
  by_cases hm : me.r.mode = 0
  · refine ⟨?_, hm⟩
    by_contra hS
    have hS' : me.r.stage ≠ 3 ∧ me.r.stage ≠ 4 := by omega
    revert h4
    rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS
    · simp only [stepMember, hS, hm, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
      split <;> (try split_ifs) <;> first | (exfalso; omega) | simp [hS]
    · simp only [stepMember, hS, hm, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
      split <;> (try split_ifs) <;> first | (exfalso; omega) | simp [TC.rm_setS_stage, hS]
    · simp only [stepMember, hm, beq_iff_eq, hs2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | simp [hS.2.2.2.2]
  · exfalso
    revert h4 h0 h1
    simp only [stepMember, hs2, hm, ite_false, beq_iff_eq]
    split
    · simp [hm]
    · split
      all_goals (try split_ifs)
      all_goals first
        | (simp [withDec, hm]; done)
        | (rcases sh_execute_cases me with he | he | he <;> simp [he, hm]; done)
        | (simp [hm]; done)

theorem TC.rm_cls3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : me.r.stage = 3) (hm : me.r.mode = 0) (o : View)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    ((((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      ¬ ((decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
        me.lab + 1 = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new) ∧
      stepMember deg revN me os =
        ⟨me.role, withDec me.r (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz), none⟩) ∨
    ((((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
      me.lab + 1 = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new ∧
      (stepMember deg revN me os).role = me.role ∧ (stepMember deg revN me os).move = none ∧
      TC.DecOf (stepMember deg revN me os).reg me.r
        (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz)) := by
  simp only [stepMember, h3, hm, hf, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]
  split_ifs with hc hd hp
  all_goals first
    | exact Or.inl rfl
    | (simp only [beq_iff_eq] at hc
       simp only [Bool.and_eq_true, beq_iff_eq] at hd
       exact Or.inr (Or.inl ⟨hc, hd, rfl⟩))
    | (simp only [beq_iff_eq] at hc
       simp only [Bool.and_eq_true, beq_iff_eq] at hd
       refine Or.inr (Or.inr ⟨hc, hd.1, hd.2, rfl, rfl, ?_⟩)
       simp [TC.DecOf, withDec])

theorem TC.rm_cls4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : me.r.stage = 4) (hm : me.r.mode = 0) (o : View)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.lab = me.r.head ∧ me.role = 3 ∧ me.r.tick ≠ me.r.dtgt ∧
      stepMember deg revN me os =
        ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩) ∨
    o.r.tick = me.r.dtgt := by
  simp only [stepMember, h4, hm, hf, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]
  split_ifs with ha hb
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ha
    exact Or.inr (Or.inl ⟨ha.1.1.1, ha.1.1.2, ha.2, rfl⟩)
  · simp only [beq_iff_eq] at hb
    exact Or.inr (Or.inr hb)
  · exact Or.inl rfl

/-- A member in stage `3`/`4` in DFS mode that holds stage `DEC` in DFS mode after its step keeps its
head and group size. -/
theorem TC.rm_hg (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hS : me.r.stage = 3 ∨ me.r.stage = 4) (hm : me.r.mode = 0)
    (h4 : (stepMember deg revN me os).reg.stage = 4) (h1 : (stepMember deg revN me os).role ≠ 1) :
    (stepMember deg revN me os).reg.head = me.r.head ∧
      (stepMember deg revN me os).reg.gsz = me.r.gsz := by
  have hs2 : me.r.stage ≠ 2 := by omega
  revert h4 h1
  rcases hS with h3 | h3
  all_goals simp only [stepMember, h3, hm, beq_self_eq_true, ite_true, Nat.reduceBEq,
    Bool.false_eq_true, ite_false]
  all_goals split
  all_goals (try split_ifs)
  all_goals first
    | (exfalso; omega)
    | (intros; exact ⟨rfl, rfl⟩)
    | (intros; exact TC.rm_oreg_hg _ _ _ _ _)
    | (rcases sh_execute_cases me with he | he | he <;> simp [he]; done)

/-! ## Fields after `finish` -/

theorem TC.rm_fin (D kk : ℕ) (r : Reg) :
    (finish D kk r).stage = min r.stage (kk + D + 8) ∧ (finish D kk r).mode = min r.mode (kk + D + 8) ∧
    (finish D kk r).head = min r.head (kk + D + 8) ∧ (finish D kk r).gsz = min r.gsz (kk + D + 8) ∧
    (finish D kk r).tick = min r.tick (kk + D + 8) ∧ (finish D kk r).job = min r.job (kk + D + 8) ∧
    (finish D kk r).rk = min r.rk (kk + D + 8) ∧ (finish D kk r).rLab = min r.rLab (kk + D + 8) ∧
    (finish D kk r).rQA = min r.rQA (kk + D + 8) ∧ (finish D kk r).rQM = min r.rQM (kk + D + 8) ∧
    (finish D kk r).fLab = min r.fLab (kk + D + 8) ∧ (finish D kk r).aPort = min r.aPort (kk + D + 8) ∧
    (finish D kk r).opn = min r.opn (kk + D + 8) ∧ (finish D kk r).loop0 = min r.loop0 (kk + D + 8) ∧
    (finish D kk r).ptr = min r.ptr (kk + D + 8) ∧ (finish D kk r).par = min r.par (kk + D + 8) ∧
    (finish D kk r).pPort = min r.pPort (kk + D + 8) ∧ (finish D kk r).pAt = min r.pAt (kk + D + 8) ∧
    (finish D kk r).dep = min r.dep (kk + D + 8) ∧
    decRec (finish D kk r) = (decRec r).map (fun x => min x (kk + D + 8)) := by
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList, decRec]

/-- `decRec r` and `withDec`: a register is its own record of `d` iff it is in stage `DEC` with the
fields of `d`. -/
theorem TC.rm_withDec_iff (r : Reg) (d : Dec) :
    r = withDec r d ↔ r.stage = 4 ∧ decRec r = TC.dpj d := by
  constructor
  · intro e
    rw [e]
    simp [withDec, decRec, TC.dpj]
  · rintro ⟨hs, hd⟩
    simp only [decRec, TC.dpj, List.cons.injEq, and_true] at hd
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hd
    cases r
    simp only [withDec] at *
    subst_vars
    rfl

theorem TC.rm_rmV_eq (v w : View) (hl : v.lab = w.lab) (hr : v.role = w.role) (hj : v.r.job = w.r.job)
    (hk : v.r.rk = w.r.rk) (hL : v.r.rLab = w.r.rLab) (hA : v.r.rQA = w.r.rQA)
    (hM : v.r.rQM = w.r.rQM)
    (h3 : v.role = 3 → v.r.fLab = w.r.fLab ∧ v.r.aPort = w.r.aPort ∧ v.r.opn = w.r.opn) :
    TC.rmV v = TC.rmV w := by
  unfold TC.rmV TC.if3
  by_cases hv : v.role = 3
  · obtain ⟨a, b, c⟩ := h3 hv
    simp [hl, hr, hj, hk, hL, hA, hM, a, b, c]
  · have hw : ¬ w.role = 3 := hr ▸ hv
    simp [hl, hr, hj, hk, hL, hA, hM, hv, hw]

theorem TC.rm_rmOV_eq (v w : View) (hl : v.lab = w.lab) (h1 : v.r.loop0 = w.r.loop0)
    (h2 : v.r.ptr = w.r.ptr) (h3 : v.r.tick = w.r.tick) (h4 : v.r.par = w.r.par)
    (h5 : v.r.pPort = w.r.pPort) (h6 : v.r.pAt = w.r.pAt) (h7 : v.r.fLab = w.r.fLab)
    (h8 : v.r.aPort = w.r.aPort) (h9 : v.r.dep = w.r.dep) : TC.rmOV v = TC.rmOV w := by
  simp [TC.rmOV, TC.rmO, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ## The run -/

theorem TC.rm_bd {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hb : TC.BasicOk R t) (c : Fin k) : ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
  have := sh_run_selfOk R t c
  rwa [hb.1 c] at this

/-- One round of an agent: idle (light and node kept) or one step of the rule. -/
theorem TC.rm_act {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hb : TC.BasicOk R t) (c : Fin k) :
    ∃ out : Out, (out = ⟨(R.lt t c).mem.data.val, decode (R.lt t c).reg, none⟩ ∨
        out = step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
          (sh_osOf (coLights (R.pos t) (R.lt t) c))) ∧
      decode (R.lt (t + 1) c).reg = finish D k out.reg ∧ (R.lt (t + 1) c).mem.data.val = out.role ∧
      R.pos (t + 1) c = stepTo R.G (R.pos t c) (toAct D out.move) := by
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, h1, h2, h3, h4⟩ := TC.tk_bridge R t c ha (hb.1 c) (hb.2.1 c)
    exact ⟨out, Or.inr h1.symm, h2, h3, h4⟩
  · obtain ⟨hp, hl⟩ := R.hidle t c ha
    refine ⟨_, Or.inl rfl, ?_, by rw [hl], by rw [hp]; rfl⟩
    rw [hl, TC.tk_fin_self (hb.1 c) (TC.rm_bd R hb c)]

theorem TC.rm_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    (viewOf (R.lt t c)).lab = R.lab c := by
  simp [viewOf, ARun.label_eq R t c]

/-- The views at the node of `i` that pass `q`, as agents (applied by `TC.ta_local_coe` in
`Run/TCTreeAck.lean`). -/
theorem TC.rm_local_coe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (q : View → Bool) (hq : q (viewOf (R.lt t i)) = true) :
    ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter q : List View)) :
      Multiset View) =
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ q (viewOf (R.lt t j)) = true)).val.map
        (fun j => viewOf (R.lt t j)) := by
  rw [List.filter_cons_of_pos hq, ← Multiset.cons_coe, TC.coe_filter, TC.osOf_coe,
    TC.coLights_filter]
  have hins : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ q (viewOf (R.lt t j)) = true) =
      insert i (Finset.univ.filter
        (fun a => a ≠ i ∧ R.pos t a = R.pos t i ∧ q (viewOf (R.lt t a)) = true)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hq]
    · simp [hj]
  rw [hins, Finset.insert_val_of_notMem (by simp), Multiset.map_cons]

theorem TC.rm_member_at {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (v : View) (hv : v ∈ TC.msAt R t w) :
    ∃ j, IsMember R t j ∧ R.pos t j = R.pos t w ∧ v = viewOf (R.lt t j) := by
  unfold TC.msAt at hv
  obtain ⟨hv, hm⟩ := List.mem_filter.mp hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨w, (TC.isMem_viewOf _).mp hm, rfl, rfl⟩
  · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t w v hv
    exact ⟨a, (TC.isMem_viewOf _).mp hm, hpa, rfl⟩

/-- The agent `o` at the node of `w` is seen by `w`. -/
theorem TC.rm_mem_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w o : Fin k) (hpos : R.pos t o = R.pos t w) :
    viewOf (R.lt t o) ∈ viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w) := by
  by_cases hw : o = w
  · subst hw; exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    have : viewOf (R.lt t o) ∈ ((sh_osOf (coLights (R.pos t) (R.lt t) w) : List View) :
        Multiset View) := by
      rw [TC.osOf_coe]
      unfold coLights
      rw [Multiset.map_map]
      exact Multiset.mem_map.mpr ⟨o, by simp [hw, hpos], rfl⟩
    exact Multiset.mem_coe.mp this

/-- **The owner a member finds**: the agent of label `H` at its node. -/
theorem TC.rm_find_owner {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w o : Fin k) (H : ℕ) (hpos : R.pos t o = R.pos t w)
    (hro : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o) (hlab : R.lab o = H) :
    (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).find?
      (fun v => v.lab == H && (v.role == 1 || isMem v)) = some (viewOf (R.lt t o)) := by
  have hp : (fun v : View => v.lab == H && (v.role == 1 || isMem v)) (viewOf (R.lt t o)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
    refine ⟨by rw [TC.rm_lab, hlab], ?_⟩
    rcases hro with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((TC.isMem_viewOf _).mpr h1)
  have huniq : ∀ v ∈ viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w),
      (fun v : View => v.lab == H && (v.role == 1 || isMem v)) v = true → v = viewOf (R.lt t o) := by
    intro v hv hpv
    simp only [Bool.and_eq_true, beq_iff_eq] at hpv
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [TC.rm_lab] at hpv
      rw [R.hlab (hpv.1.trans hlab.symm)]
    · obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t w v hv
      rw [TC.rm_lab] at hpv
      rw [R.hlab (hpv.1.trans hlab.symm)]
  cases hf : (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).find?
      (fun v => v.lab == H && (v.role == 1 || isMem v)) with
  | none =>
    exact absurd hp (by simpa using List.find?_eq_none.mp hf _ (TC.rm_mem_view R t w o hpos))
  | some v =>
    have hv1 := List.find?_some hf
    rw [huniq v (List.mem_of_find?_eq_some hf) hv1]

/-- A designee is unsettled (role `2`): its label is the least label of a role-`2` member. -/
theorem TC.rm_desig_role {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hroot : TC.RootOk R t) (j : Fin k) (hj : IsMember R t j) (deg : ℕ) (revN : ℕ → ℕ) (o : View)
    (G : ℕ) (hk : (decideDfs deg revN o (TC.msAt R t j) G).kind = 2)
    (hn : R.lab j + 1 = (decideDfs deg revN o (TC.msAt R t j) G).new) :
    (R.lt t j).mem.data.val = 2 := by
  obtain ⟨y, hy, hy'⟩ := TC.ds_decideDfs_new deg revN o (TC.msAt R t j) G hk
  rcases hy' with hy0 | ⟨v, hv, hv2, hvl⟩
  · exfalso
    have := (hroot j (by omega)).1
    rcases hj with h | h <;> omega
  · obtain ⟨a, -, -, rfl⟩ := TC.rm_member_at R t j v hv
    rw [TC.rm_lab] at hvl
    have : a = j := R.hlab (by omega)
    subst this
    exact hv2

theorem TC.rm_stay {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n) :
    stepTo G v (toAct D none) = v := rfl

theorem TC.rm_step_mem (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 2 ∨ me.role = 3) : step deg revN me os = stepMember deg revN me os := by
  rcases h with h | h <;> simp [step, h]

theorem TC.rm_step_set (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : me.role = 1) : step deg revN me os = stepSettled deg revN me os := by
  simp [step, h]

/-- The facts of the frame: every member is at node `x` in stage `3`/`4`, in DFS mode with head `H`;
the owner `o` (label `H`, at `x`, settled or a helper) has not acknowledged any member and keeps its
tick for the round. -/
structure TC.Frame {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (x : Fin n) (H : ℕ) (o : Fin k) : Prop where
  g1 : ∀ j, IsMember R t j → R.pos t j = x ∧
    ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4) ∧
    (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = H
  g2 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 →
    (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt
  lo : R.lab o = H
  po : R.pos t o = x
  ro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3
  ot : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick

theorem TC.rm_tick_flip {D k : ℕ} (r' r : Reg) (T : ℕ) (hreg : r' = finish D k r)
    (hr : r.tick = 1 - T) (hot : r'.tick = T) : False := by
  have := (TC.rm_fin D k r).2.2.2.2.1
  rw [← hreg, hot, hr] at this
  omega

theorem TC.rm_le (r : Reg) (B : ℕ) (h : ∀ x ∈ r.toList, x ≤ B) :
    r.job ≤ B ∧ r.rk ≤ B ∧ r.rLab ≤ B ∧ r.rQA ≤ B ∧ r.rQM ≤ B ∧ r.fLab ≤ B ∧ r.aPort ≤ B ∧
    r.opn ≤ B ∧ r.loop0 ≤ B ∧ r.ptr ≤ B ∧ r.tick ≤ B ∧ r.par ≤ B ∧ r.pPort ≤ B ∧ r.pAt ≤ B ∧
    r.dep ≤ B ∧ r.gsz ≤ B ∧ r.head ≤ B ∧ r.stage ≤ B ∧ r.mode ≤ B := by
  refine ⟨h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_,
    h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;> simp [Reg.toList]

/-- The fields `decideDfs` reads of a member are kept by a kept register, a recorded decision, and a
designee's register (whose anchor fields `rmV` ignores, as it is unsettled). -/
theorem TC.rm_rmV_out (l ρ kk D : ℕ) (r0 r : Reg) (hb : ∀ x ∈ r0.toList, x ≤ kk + D + 8)
    (hc : r = r0 ∨ (∃ d, r = withDec r0 d) ∨ (ρ = 2 ∧ ∃ d, TC.DecOf r r0 d)) :
    TC.rmV ⟨l, ρ, finish D kk r⟩ = TC.rmV ⟨l, ρ, r0⟩ := by
  obtain ⟨bj, bk, bL, bA, bM, bF, bP, bO, -⟩ := TC.rm_le r0 _ hb
  obtain ⟨-, -, -, -, -, fj, fk, fL, fA, fM, fF, fP, fO, -⟩ := TC.rm_fin D kk r
  apply TC.rm_rmV_eq ⟨l, ρ, finish D kk r⟩ ⟨l, ρ, r0⟩ rfl rfl
  all_goals simp only []
  all_goals rcases hc with rfl | ⟨d, rfl⟩ | ⟨h2, d, hd⟩
  all_goals first
    | (intro h3; omega)
    | skip
  all_goals first
    | omega
    | (simp only [withDec] at *; omega)
    | (simp only [TC.DecOf] at hd; omega)
    | (intro _; simp only [withDec] at *; omega)
    | (intro _; omega)

/-- The owner fields are kept by a kept register and a recorded decision. -/
theorem TC.rm_rmOV_out (l ρ ρ' kk D : ℕ) (r0 r : Reg) (hb : ∀ x ∈ r0.toList, x ≤ kk + D + 8)
    (hc : r = r0 ∨ (∃ d, r = withDec r0 d)) :
    TC.rmOV ⟨l, ρ, finish D kk r⟩ = TC.rmOV ⟨l, ρ', r0⟩ := by
  obtain ⟨-, -, -, -, -, bF, bP, -, b0, bp, bt, bpar, bpP, bpA, bd, -⟩ := TC.rm_le r0 _ hb
  obtain ⟨-, -, -, -, ft, -, -, -, -, -, fF, fP, -, f0, fp, fpar, fpP, fpA, fd, -⟩ := TC.rm_fin D kk r
  apply TC.rm_rmOV_eq ⟨l, ρ, finish D kk r⟩ ⟨l, ρ', r0⟩ rfl
  all_goals simp only []
  all_goals rcases hc with rfl | ⟨d, rfl⟩
  all_goals first
    | omega
    | (simp only [withDec] at *; omega)

/-- **One step of a member under the frame**: it stays at its node with its role, and keeps its
register, or records a decision from stage `3` (as a designee only if unsettled). -/
theorem TC.rm_mstep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.Frame R t x H o) (j : Fin k) (hj : IsMember R t j) :
    ∃ out : Out, decode (R.lt (t + 1) j).reg = finish D k out.reg ∧
      (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧ R.pos (t + 1) j = R.pos t j ∧
      (out.reg = decode (R.lt t j).reg ∨
        ((decode (R.lt t j).reg).stage = 3 ∧ ∃ d, out.reg = withDec (decode (R.lt t j).reg) d) ∨
        ((decode (R.lt t j).reg).stage = 3 ∧ (R.lt t j).mem.data.val = 2 ∧
          ∃ d, TC.DecOf out.reg (decode (R.lt t j).reg) d)) := by
  obtain ⟨hpj, hsj, hmj, hhj⟩ := F.g1 j hj
  obtain ⟨out, hout, hreg, hrole, hpos⟩ := TC.rm_act R h.basic j
  rcases hout with rfl | rfl
  · exact ⟨_, hreg, hrole, hpos, Or.inl rfl⟩
  have hro' : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases F.ro with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  have hfind := TC.rm_find_owner R t j o H (F.po.trans hpj.symm) hro' F.lo
  rw [← hhj] at hfind
  have hjm : (viewOf (R.lt t j)).role = 2 ∨ (viewOf (R.lt t j)).role = 3 := hj
  rw [TC.rm_step_mem _ _ _ _ hjm] at hreg hrole hpos
  rcases hsj with h3 | h4
  · rcases TC.rm_cls3 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
      (sh_osOf (coLights (R.pos t) (R.lt t) j)) h3 hmj _ hfind with e | ⟨-, -, e⟩ | ⟨-, hk, hn, er, em, hd⟩
    · rw [e] at hreg hrole hpos
      exact ⟨_, hreg, hrole, hpos, Or.inl rfl⟩
    · rw [e] at hreg hrole hpos
      exact ⟨_, hreg, hrole, hpos, Or.inr (Or.inl ⟨h3, _, rfl⟩)⟩
    · rw [em] at hpos
      rw [TC.rm_lab] at hn
      exact ⟨_, hreg, hrole.trans er, hpos, Or.inr (Or.inr ⟨h3,
        TC.rm_desig_role R h.root j hj _ _ _ _ hk hn, _, hd⟩)⟩
  · rcases TC.rm_cls4 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
      (sh_osOf (coLights (R.pos t) (R.lt t) j)) h4 hmj _ hfind with e | ⟨hl, -, -, e⟩ | e
    · rw [e] at hreg hrole hpos
      exact ⟨_, hreg, hrole, hpos, Or.inl rfl⟩
    · exfalso
      rw [TC.rm_lab] at hl
      have hjo : j = o := R.hlab (hl.trans (hhj.trans F.lo.symm))
      subst hjo
      rw [e] at hreg
      dsimp only at hreg
      have hr : (decideDfs (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
          (List.filter isMem (viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)))
          (viewOf (R.lt t j)).r.gsz).oreg.tick = 1 - (decode (R.lt t j).reg).tick :=
        TC.rm_tick _ _ _ _ _
      exact TC.rm_tick_flip (decode (R.lt (t + 1) j).reg) _ (decode (R.lt t j).reg).tick hreg hr F.ot
    · exact absurd e (F.g2 j hj h4)

theorem TC.rm_view_eq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t t' : ℕ)
    (c : Fin k) (hr : (R.lt t' c).mem.data.val = (R.lt t c).mem.data.val)
    (hd : decode (R.lt t' c).reg = decode (R.lt t c).reg) : viewOf (R.lt t' c) = viewOf (R.lt t c) := by
  simp only [viewOf, ARun.label_eq, hr, hd]

/-- **The frame over one round**: the members stay members at their nodes with the fields
`decideDfs` reads; no agent becomes a member; the owner keeps its node and owner fields. -/
theorem TC.rm_frame {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.Frame R t x H o) :
    (∀ j, IsMember R t j → IsMember R (t + 1) j ∧ R.pos (t + 1) j = R.pos t j ∧
      TC.rmV (viewOf (R.lt (t + 1) j)) = TC.rmV (viewOf (R.lt t j)) ∧
      ((decode (R.lt t j).reg).stage = 4 → decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg)) ∧
    (∀ j, IsMember R (t + 1) j → IsMember R t j) ∧
    (R.pos (t + 1) o = R.pos t o ∧ TC.rmOV (viewOf (R.lt (t + 1) o)) = TC.rmOV (viewOf (R.lt t o))) := by
  have hB : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨out, hreg, hrole, hpos, hc⟩ := TC.rm_mstep R h F j hj
    have hb := hB j
    refine ⟨by unfold IsMember; rw [hrole]; exact hj, hpos, ?_, ?_⟩
    · show TC.rmV ⟨(R.lt (t + 1) j).label.getD 0, (R.lt (t + 1) j).mem.data.val,
          decode (R.lt (t + 1) j).reg⟩ =
        TC.rmV ⟨(R.lt t j).label.getD 0, (R.lt t j).mem.data.val, decode (R.lt t j).reg⟩
      rw [ARun.label_eq, ARun.label_eq, hrole, hreg]
      apply TC.rm_rmV_out _ _ _ _ _ _ hb
      rcases hc with e | ⟨-, d, e⟩ | ⟨-, h2, d, hd⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨d, e⟩)
      · exact Or.inr (Or.inr ⟨h2, d, hd⟩)
    · intro h4
      rcases hc with e | ⟨h3, -⟩ | ⟨h3, -⟩
      · rw [hreg, e, TC.tk_fin_self (h.basic.1 j) hb]
      · omega
      · omega
  · intro j hj1
    by_contra hjt
    obtain ⟨out, hout, hreg, hrole, hpos⟩ := TC.rm_act R h.basic j
    rcases hout with rfl | rfl
    · unfold IsMember at hj1 hjt
      rw [hrole] at hj1
      exact hjt hj1
    · have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
      have hne := h.basic.2.1 j
      have h1 : (R.lt t j).mem.data.val = 1 := by unfold IsMember at hjt; omega
      rw [TC.rm_step_set _ _ _ _ h1] at hreg hrole
      rcases TC.rm_settled (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
          (sh_osOf (coLights (R.pos t) (R.lt t) j)) with e | ⟨-, htk, -, g0, hg0, hgm, -, hgh, -, -⟩
      · rw [e] at hrole
        unfold IsMember at hj1
        rw [hrole] at hj1
        simp at hj1
      · obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t j g0 hg0
        have haM : IsMember R t a := (TC.isMem_viewOf _).mp hgm
        have hha := (F.g1 a haM).2.2.2
        rw [TC.rm_lab] at hgh
        have hjo : j = o := R.hlab (hgh.symm.trans (hha.trans F.lo.symm))
        subst hjo
        have htk' : (stepSettled (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
            (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j))).reg.tick =
            1 - (decode (R.lt t j).reg).tick := htk
        exact TC.rm_tick_flip (decode (R.lt (t + 1) j).reg) _ (decode (R.lt t j).reg).tick hreg htk' F.ot
  · rcases F.ro with h1 | h3
    · obtain ⟨out, hout, hreg, hrole, hpos⟩ := TC.rm_act R h.basic o
      have keep : out.reg = decode (R.lt t o).reg → out.role = (R.lt t o).mem.data.val →
          out.move = none →
          R.pos (t + 1) o = R.pos t o ∧
            TC.rmOV (viewOf (R.lt (t + 1) o)) = TC.rmOV (viewOf (R.lt t o)) := by
        intro e1 e2 e3
        rw [e3] at hpos
        refine ⟨hpos, ?_⟩
        rw [TC.rm_view_eq R t (t + 1) o (hrole.trans e2)
          (by rw [hreg, e1, TC.tk_fin_self (h.basic.1 o) (hB o)])]
      rcases hout with rfl | rfl
      · exact keep rfl rfl rfl
      · rw [TC.rm_step_set _ _ _ _ h1] at hreg hrole hpos keep
        rcases TC.rm_settled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
            (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) with e | ⟨-, htk, -⟩
        · rw [e] at keep
          exact keep rfl h1.symm rfl
        · exfalso
          have htk' : (stepSettled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
              (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o))).reg.tick =
              1 - (decode (R.lt t o).reg).tick := htk
          exact TC.rm_tick_flip (decode (R.lt (t + 1) o).reg) _ (decode (R.lt t o).reg).tick hreg htk'
            F.ot
    · have hoM : IsMember R t o := Or.inr h3
      obtain ⟨out, hreg, hrole, hpos, hc⟩ := TC.rm_mstep R h F o hoM
      refine ⟨hpos, ?_⟩
      show TC.rmOV ⟨(R.lt (t + 1) o).label.getD 0, (R.lt (t + 1) o).mem.data.val,
          decode (R.lt (t + 1) o).reg⟩ =
        TC.rmOV ⟨(R.lt t o).label.getD 0, (R.lt t o).mem.data.val, decode (R.lt t o).reg⟩
      rw [ARun.label_eq, ARun.label_eq, hreg]
      apply TC.rm_rmOV_out _ _ _ _ _ _ _ (hB o)
      rcases hc with e | ⟨-, d, e⟩ | ⟨-, h2, -⟩
      · exact Or.inl e
      · exact Or.inr ⟨d, e⟩
      · omega

open Classical in
/-- **The members read at the node, one round later**: the same agents, equal up to `rmV`. -/
theorem TC.rm_perm {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.Frame R t x H o) (i : Fin k) (hi : IsMember R t i) :
    ((TC.msAt R (t + 1) i).map TC.rmV).Perm ((TC.msAt R t i).map TC.rmV) := by
  obtain ⟨hA, hB', -⟩ := TC.rm_frame R h F
  obtain ⟨hi1, hpi, -, -⟩ := hA i hi
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.map_coe, ← Multiset.map_coe]
  unfold TC.msAt
  rw [TC.rm_local_coe R (t + 1) i isMem ((TC.isMem_viewOf _).mpr hi1),
    TC.rm_local_coe R t i isMem ((TC.isMem_viewOf _).mpr hi)]
  have hS1 : Finset.univ.filter (fun j => R.pos (t + 1) j = R.pos (t + 1) i ∧
      isMem (viewOf (R.lt (t + 1) j)) = true) = Finset.univ.filter (fun j => IsMember R t j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hm⟩
      exact hB' j ((TC.isMem_viewOf _).mp hm)
    · intro hj
      obtain ⟨hj1, hpj, -, -⟩ := hA j hj
      refine ⟨?_, (TC.isMem_viewOf _).mpr hj1⟩
      rw [hpj, hpi, (F.g1 j hj).1, (F.g1 i hi).1]
  have hS0 : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      isMem (viewOf (R.lt t j)) = true) = Finset.univ.filter (fun j => IsMember R t j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hm⟩
      exact (TC.isMem_viewOf _).mp hm
    · intro hj
      exact ⟨by rw [(F.g1 j hj).1, (F.g1 i hi).1], (TC.isMem_viewOf _).mpr hj⟩
  rw [hS1, hS0, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j hj
  simp only [Function.comp_apply]
  exact (hA j (by simpa using hj)).2.2.1

/-- Helper anchors among the members `w` reads are unique (applied by `TC.ta_anch` in
`Run/TCTreeAck.lean`). -/
theorem TC.rm_anch {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k) :
    ∀ u ∈ TC.msAt R t w, ∀ v ∈ TC.msAt R t w,
      u.role = 3 → v.role = 3 → 2 ≤ u.r.fLab → u.r.fLab = v.r.fLab → u.r.aPort = v.r.aPort →
      u = v := by
  have back (x : Fin n) (q : ℕ) (hq : q < R.G.degree x) :
      TC.mvP R.G (TC.mvP R.G x q) (sh_revOf (R.G.rev x) q) = x := by
    have hd := lt_of_lt_of_le hq (R.G.degree_le x)
    let p : Fin D := ⟨q, hd⟩
    simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
    rw [dite_eq_left (R.G.rev x p).isLt]
    exact R.G.rev_spec x p hq
  have anchor (j : Fin k) (hj : (R.lt t j).mem.data.val = 3)
      (hf : 2 ≤ (decode (R.lt t j).reg).fLab) :
      ∃ b, R.lab b + 2 = (decode (R.lt t j).reg).fLab ∧
        TC.mvP R.G (home b) (decode (R.lt t j).reg).aPort = home j := by
    obtain ⟨hq, hr, b, _, hl, hb⟩ := (h.anchors j (Or.inr hj)).1 hf
    exact ⟨b, hl, by rw [hb, hr]; exact back _ _ hq⟩
  intro u hu v hv ru rv hf he hp
  obtain ⟨j1, -, -, rfl⟩ := TC.rm_member_at R t w u hu
  obtain ⟨j2, -, -, rfl⟩ := TC.rm_member_at R t w v hv
  obtain ⟨x, hx, hxi⟩ := anchor j1 ru hf
  obtain ⟨y, hy, hyj⟩ := anchor j2 rv (he ▸ hf)
  change (decode (R.lt t j1).reg).fLab = (decode (R.lt t j2).reg).fLab at he
  change (decode (R.lt t j1).reg).aPort = (decode (R.lt t j2).reg).aPort at hp
  obtain rfl : x = y := R.hlab (by omega)
  rw [hp] at hxi
  rw [h.homes.1 j1 j2 (Or.inr (Or.inl ru)) (Or.inr (Or.inl rv)) (hxi.symm.trans hyj)]

/-- **The members `i` reads are order-free** under the frame. -/
theorem TC.rm_msOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin n} {H : ℕ}
    {o : Fin k} (F : TC.Frame R t x H o) (i : Fin k) (hhome : home o = R.pos t i) :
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

theorem TC.rm_msOk_map (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View)
    (h : TC.MsOk deg revN o ms) : TC.MsOk deg revN (TC.rmOV o) (ms.map TC.rmV) := by
  obtain ⟨hl, ha, hj, hr⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha' b hb hab
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    rw [hl a0 ha0 b0 hb0 hab]
  · intro a ha' b hb ra rb hf he hp
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    have ra' : a0.role = 3 := ra
    have rb' : b0.role = 3 := rb
    obtain ⟨fa, pa, -⟩ := TC.rm_r3 a0 ra'
    obtain ⟨fb, pb, -⟩ := TC.rm_r3 b0 rb'
    rw [fa] at hf he
    rw [fb] at he
    rw [pa, pb] at hp
    rw [ha a0 ha0 b0 hb0 ra' rb' hf he hp]
  · intro a ha' b hb hjj he
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    rw [hj a0 ha0 b0 hb0 hjj he]
  · intro a ha'
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha'
    exact hr a0 ha0

/-- **The chain**: the decision is the same for owner views equal up to `rmOV` and member lists
equal up to `rmV` and order. -/
theorem TC.rm_chain (deg : ℕ) (revN : ℕ → ℕ) (o0 o1 : View) (M0 M1 : List View) (G : ℕ)
    (ho : TC.rmOV o1 = TC.rmOV o0) (hp : (M1.map TC.rmV).Perm (M0.map TC.rmV))
    (hok : TC.MsOk deg revN o0 M0) :
    TC.dpj (decideDfs deg revN o1 M1 G) = TC.dpj (decideDfs deg revN o0 M0 G) := by
  rw [TC.rm_decideO, ← TC.rm_decideM deg revN (TC.rmOV o1) M1, ho,
    ← TC.decideDfs_perm deg revN (TC.rmOV o0) G hp.symm (TC.rm_msOk_map deg revN o0 M0 hok),
    TC.rm_decideM, ← TC.rm_decideO]

/-! ## Small facts on records -/

theorem TC.rm_fin_dec (D kk : ℕ) (r : Reg) :
    decRec (finish D kk r) = (decRec r).map (fun x => min x (kk + D + 8)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := TC.rm_fin D kk r
  exact h

theorem TC.rm_fin_dtgt (D kk : ℕ) (r : Reg) : (finish D kk r).dtgt = min r.dtgt (kk + D + 8) := by
  have h := TC.rm_fin_dec D kk r
  simp only [decRec, List.map_cons, List.map_nil, List.cons.injEq] at h
  exact h.2.2.2.1

theorem TC.rm_dtgt_of (r : Reg) (d : Dec) (h : decRec r = TC.dpj d) : r.dtgt = d.oreg.tick := by
  simp only [decRec, TC.dpj, List.cons.injEq] at h
  exact h.2.2.2.1

theorem TC.rm_agree_dtgt (r s : Reg) (h : decRec r = decRec s) : r.dtgt = s.dtgt := by
  simp only [decRec, List.cons.injEq] at h
  exact h.2.2.2.1

theorem TC.rm_map_min (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.map (fun x => min x B) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, Nat.min_eq_left h.1, ih h.2]

/-- **Bounds of a DFS decision**: its record entries fit the clamp bound. -/
theorem TC.rm_dec_le (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G B : ℕ)
    (hP : ∀ i, (probeOrder deg revN o.r).getD i 0 ≤ B) (hpp : o.r.pPort ≤ B) (hl : o.lab ≤ B)
    (hpar : o.r.par ≤ B) (hG : G + 1 ≤ B) (h6 : 6 ≤ B)
    (hN : ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab + 1 ≤ B) :
    ∀ x ∈ TC.dpj (decideDfs deg revN o ms G), x ≤ B := by
  unfold TC.dpj
  rw [TC.rm_tick]
  have hT : 1 - o.r.tick ≤ B := by omega
  unfold decideDfs
  dsimp only
  generalize ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
    ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab = NO at hN ⊢
  generalize probeOrder deg revN o.r = order at hP ⊢
  generalize List.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none) ms = P
  generalize List.map (fun x => x.1) (List.filter (fun e => e.2.isNone) P) = U
  by_cases h1 : (o.r.loop0 == 0 && P.any fun e => order.getD e.1 0 == 0 && e.2 == some o.lab) = true
  · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    omega
  · rw [Bool.not_eq_true] at h1
    simp only [h1, ↓reduceIte, Bool.false_eq_true]
    cases U with
    | nil =>
      by_cases h2 : order.length ≤ o.r.ptr + G
      · by_cases h3 : 0 < o.r.par
        · simp only [h2, h3, decide_true, ↓reduceIte, b2n, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq]
          split_ifs <;> omega
        · simp only [h2, h3, decide_false, ↓reduceIte, Bool.false_eq_true, List.mem_cons,
            List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          omega
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]
        omega
    | cons i0 is =>
      have := hP (List.foldl min i0 is)
      simp only [b2n, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      split_ifs <;> omega

theorem TC.rm_cls3n (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : me.r.stage = 3) (hm : me.r.mode = 0)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = none) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  simp only [stepMember, h3, hm, hf, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]

theorem TC.rm_find_some {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w o : Fin k) (H : ℕ) (hlab : R.lab o = H) (v : View)
    (hf : (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).find?
      (fun v => v.lab == H && (v.role == 1 || isMem v)) = some v) :
    v = viewOf (R.lt t o) ∧ R.pos t o = R.pos t w := by
  have hv1 := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hv1
  rcases List.mem_cons.mp (List.mem_of_find?_eq_some hf) with rfl | hv
  · rw [TC.rm_lab] at hv1
    obtain rfl : w = o := R.hlab (hv1.1.trans hlab.symm)
    exact ⟨rfl, rfl⟩
  · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t w v hv
    rw [TC.rm_lab] at hv1
    obtain rfl : a = o := R.hlab (hv1.1.trans hlab.symm)
    exact ⟨rfl, hpa⟩

/-! ## The owner's tick -/

/-- **The owner's tick** changes only by an acknowledgement of a member in `DEC` whose target it
differs from. -/
theorem TC.rm_otick {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o : Fin k)
    (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) :
    (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick ∨
    ((decode (R.lt (t + 1) o).reg).tick = 1 - (decode (R.lt t o).reg).tick ∧
      ∃ j, IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧
        (decode (R.lt t o).reg).tick ≠ (decode (R.lt t j).reg).dtgt) := by
  obtain ⟨out, hc, hreg, -, -⟩ := TC.rm_act R h.basic o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbt, -⟩ := TC.rm_le _ _ (TC.rm_bd R h.basic o)
  have hft := (TC.rm_fin D k out.reg).2.2.2.2.1
  rw [hreg, hft]
  rcases hc with rfl | rfl
  · left; exact Nat.min_eq_left hbt
  rcases hro with h1 | h3
  · rw [TC.rm_step_set _ _ (viewOf (R.lt t o)) _ h1]
    rcases TC.rm_settled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) with
      he | ⟨-, ht, -, g0, hg0, hm0, -, -, hs4, hne⟩
    · left; rw [he]; exact Nat.min_eq_left hbt
    · right
      refine ⟨by rw [ht]; exact Nat.min_eq_left (by omega), ?_⟩
      obtain ⟨j, hj, -, rfl⟩ := TC.rm_member_at R t o g0
        (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hg0, hm0⟩)
      exact ⟨j, hj, hs4, hne⟩
  · rw [TC.rm_step_mem _ _ (viewOf (R.lt t o)) _ (Or.inr h3)]
    rcases TC.rm_member_tick (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) with
      he | ⟨-, o', hk, hn⟩ | ⟨hs4, hne, ht⟩
    · left; rw [he]; exact Nat.min_eq_left hbt
    · exfalso
      have := TC.rm_desig_role R h.root o (Or.inr h3) _ _ o' _ hk
        (by rw [← TC.rm_lab R t o]; exact hn)
      omega
    · right
      exact ⟨by rw [ht]; exact Nat.min_eq_left (by omega), o, Or.inr h3, hs4, hne⟩

/-! ## The group -/

theorem TC.rm_pos_home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o : Fin k) (H : ℕ)
    (hlo : R.lab o = H) (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3)
    (hG : ∀ j, IsMember R t j → ((decode (R.lt t j).reg).stage = 3 ∨
      (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = H) :
    (∀ j, IsMember R t j → R.pos t j = home o) ∧ R.pos t o = home o := by
  have hm : ∀ j, IsMember R t j → R.pos t j = home o := by
    intro j hj
    obtain ⟨hs, hmj, hhj⟩ := hG j hj
    obtain ⟨o', hl', -, hh'⟩ := h.mode.1 j hj hmj
    have ho : o' = o := R.hlab (hl'.trans (hhj.trans hlo.symm))
    rw [← ho, hh']
    unfold TC.baseOf
    rw [if_neg (by omega)]
  refine ⟨hm, ?_⟩
  rcases hro with h1 | h3
  · exact h.tree.1 o h1
  · exact hm o (Or.inr h3)

theorem TC.rm_g1P1 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hi : IsMember R t i) (h4 : (decode (R.lt t i).reg).stage = 4)
    (hm : (decode (R.lt t i).reg).mode = 0) (hlo : R.lab o = (decode (R.lt t i).reg).head)
    (hne : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t i).reg).dtgt) :
    ∀ j, IsMember R t j → ((decode (R.lt t j).reg).stage = 3 ∨
      (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head := by
  intro j hj
  have k123 : ((decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3) → ((decode (R.lt t j).reg).stage = 3 ∨
      (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head := by
    intro hk
    have hS : (decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4 := by
      by_contra hS
      exact hne (h.sync.2 i o hi h4 hm hk ⟨j, hj, by omega, by omega⟩ hlo)
    rcases hS with h3' | h4'
    · rcases h.group.2.2.1 i j hi hj h4 (by omega) (by omega) with ⟨-, hm', hh', -⟩ | ⟨h0, -⟩
      · exact ⟨Or.inl h3', hm'.trans hm, hh'⟩
      · omega
    · obtain ⟨-, hm', hh', -⟩ := h.group.2.1 i j hi hj h4 h4'
      exact ⟨Or.inr h4', hm'.symm.trans hm, hh'.symm⟩
  rcases (h.deck i hi h4).1 hm with hk | hk | hk | hk
  · exact k123 (by omega)
  · exact k123 (by omega)
  · exact k123 (by omega)
  · obtain ⟨hs, hm', hh', -⟩ := h.stop i hi h4 hm hk j hj
    exact ⟨hs, hm', hh'⟩

open Classical in
theorem TC.rm_g1P23 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage = 3)
    (hm : (decode (R.lt t i).reg).mode = 0) :
    (∀ j, IsMember R t j → (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head) ∧
    ((∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 3 ∨
      (decode (R.lt t j).reg).stage = 4) ∨
      (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t i).reg).gsz) := by
  by_cases hA : ∃ j, IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4
  · obtain ⟨j, hj, hj4⟩ := hA
    by_cases hmj : (decode (R.lt t j).reg).mode = 0
    · have hall : ∀ j', IsMember R t j' → ((decode (R.lt t j').reg).stage = 3 ∨
          (decode (R.lt t j').reg).stage = 4) ∧ (decode (R.lt t j').reg).mode = 0 ∧
          (decode (R.lt t j').reg).head = (decode (R.lt t j).reg).head := by
        have k123 : ((decode (R.lt t j).reg).dkind = 1 ∨ (decode (R.lt t j).reg).dkind = 2 ∨
            (decode (R.lt t j).reg).dkind = 3) → ∀ j', IsMember R t j' →
            ((decode (R.lt t j').reg).stage = 3 ∨ (decode (R.lt t j').reg).stage = 4) ∧
            (decode (R.lt t j').reg).mode = 0 ∧
            (decode (R.lt t j').reg).head = (decode (R.lt t j).reg).head := by
          intro hk j' hj'
          have hS : ∀ j'', IsMember R t j'' → (decode (R.lt t j'').reg).stage = 3 ∨
              (decode (R.lt t j'').reg).stage = 4 := by
            intro j'' hj''
            by_contra hS
            have hAck : TC.Acked R t j := fun o' _ hl' _ =>
              h.sync.2 j o' hj hj4 hmj hk ⟨j'', hj'', by omega, by omega⟩ hl'
            have := (h.dsync.2 j ⟨hj, hj4, hmj, hk⟩ hAck i hi (by omega)).1
            omega
          rcases hS j' hj' with h3' | h4'
          · rcases h.group.2.2.1 j j' hj hj' hj4 (by omega) (by omega) with
              ⟨-, hm', hh', -⟩ | ⟨h0, -⟩
            · exact ⟨Or.inl h3', hm'.trans hmj, hh'⟩
            · omega
          · obtain ⟨-, hm', hh', -⟩ := h.group.2.1 j j' hj hj' hj4 h4'
            exact ⟨Or.inr h4', hm'.symm.trans hmj, hh'.symm⟩
        rcases (h.deck j hj hj4).1 hmj with hk | hk | hk | hk
        · exact k123 (by omega)
        · exact k123 (by omega)
        · exact k123 (by omega)
        · intro j' hj'
          obtain ⟨hs, hm', hh', -⟩ := h.stop j hj hj4 hmj hk j' hj'
          exact ⟨hs, hm', hh'⟩
      have hhi := (hall i hi).2.2
      exact ⟨fun j' hj' => ⟨(hall j' hj').2.1, (hall j' hj').2.2.trans hhi.symm⟩,
        Or.inl fun j' hj' => (hall j' hj').1⟩
    · exfalso
      have hk := (h.deck j hj hj4).2.1 hmj
      rcases (h.retg j hj hj4 hmj hk).2.1 i hi (by omega) with ⟨h0, -⟩ | ⟨h0, -⟩ <;> omega
  · push_neg at hA
    refine ⟨fun j hj => ?_, Or.inr (h.group.2.2.2 (fun j hj => hA j hj) i hi)⟩
    obtain ⟨-, hmj, hhj, -⟩ := h.group.1 i j hi hj (by omega) (hA j hj)
    exact ⟨hmj.symm.trans hm, (hhj hm).symm⟩

theorem TC.rm_notAcked {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage = 3) (hj : IsMember R t j)
    (hj4 : (decode (R.lt t j).reg).stage = 4) (hmj : (decode (R.lt t j).reg).mode = 0) :
    ¬ TC.Acked R t j := by
  intro hAck
  rcases (h.deck j hj hj4).1 hmj with hk | hk | hk | hk
  all_goals first
    | (have := (h.dsync.2 j ⟨hj, hj4, hmj, by omega⟩ hAck i hi (by omega)).1; omega)
    | (have := (h.stop j hj hj4 hmj hk i hi).2.2.2 hAck; omega)

open Classical in
theorem TC.rm_count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (hs : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4)
    (hi : IsMember R t i) :
    ((TC.msAt R t i).filter (fun v => [3, 4].contains v.r.stage)).length =
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
        ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))).card := by
  have hq : (fun v : View => isMem v && [3, 4].contains v.r.stage) (viewOf (R.lt t i)) = true := by
    show (isMem (viewOf (R.lt t i)) && [3, 4].contains (decode (R.lt t i).reg).stage) = true
    rw [Bool.and_eq_true, TC.isMem_viewOf]
    refine ⟨hi, ?_⟩
    rcases hs with h | h <;> simp [h]
  have e := TC.rm_local_coe R t i (fun v : View => isMem v && [3, 4].contains v.r.stage) hq
  have hl : (TC.msAt R t i).filter (fun v => [3, 4].contains v.r.stage) =
      (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
        (fun v => isMem v && [3, 4].contains v.r.stage) := by
    unfold TC.msAt
    rw [List.filter_filter]
    try (congr 1; funext v; exact Bool.and_comm _ _)
  rw [hl, ← Multiset.coe_card, e, Multiset.card_map, Finset.card_val]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  simp [IsMember, viewOf, isMem]

open Classical in
theorem TC.rm_allDec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (hs : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4)
    (hi : IsMember R t i)
    (hc : ((TC.msAt R t i).filter (fun v => [3, 4].contains v.r.stage)).length =
      (Finset.univ.filter (fun j => IsMember R t j)).card) :
    ∀ j, IsMember R t j → R.pos t j = R.pos t i ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4) := by
  rw [TC.rm_count R t i hs hi] at hc
  have hsub : (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))) ⊆
      Finset.univ.filter (fun j => IsMember R t j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2.1
  have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
  intro j hj
  have hjm : j ∈ Finset.univ.filter (fun j => IsMember R t j) := by simp [hj]
  rw [← heq] at hjm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjm
  exact ⟨hjm.1, hjm.2.2⟩

theorem TC.rm_viewr {D : ℕ} (m : AMem rootedDs D) : (viewOf m).r = decode m.reg := rfl

theorem TC.rm_decRec_withDec (r : Reg) (d : Dec) : decRec (withDec r d) = TC.dpj d := rfl

/-- **Before the step**: a member in `DEC` in DFS mode after the step was a member in stage `3`/`4`
in DFS mode with the same head and group size (a settled agent vacating is excluded by the tick). -/
theorem TC.rm_key {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k) (oi : Out)
    (hci : oi = ⟨(R.lt t i).mem.data.val, decode (R.lt t i).reg, none⟩ ∨
      oi = step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)))
    (hregi : decode (R.lt (t + 1) i).reg = finish D k oi.reg)
    (hrolei : (R.lt (t + 1) i).mem.data.val = oi.role)
    (hi1 : IsMember R (t + 1) i) (hs4 : oi.reg.stage = 4) (hm0 : oi.reg.mode = 0)
    (o : Fin k) (hlab' : R.lab o = (decode (R.lt (t + 1) i).reg).head)
    (hne' : (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) i).reg).dtgt) :
    IsMember R t i ∧ ((decode (R.lt t i).reg).stage = 3 ∨
      (decode (R.lt t i).reg).stage = 4) ∧ (decode (R.lt t i).reg).mode = 0 ∧
      oi.reg.head = (decode (R.lt t i).reg).head ∧ oi.reg.gsz = (decode (R.lt t i).reg).gsz ∧
      ((decode (R.lt t i).reg).stage = 3 → oi = stepMember (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))) := by
  rcases hci with rfl | rfl
  · dsimp only at hs4 hm0 hrolei
    have hmi : IsMember R t i := by
      unfold IsMember at hi1 ⊢; rw [hrolei] at hi1; exact hi1
    exact ⟨hmi, Or.inr hs4, hm0, rfl, rfl, fun h3 => by omega⟩
  · have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    have h0 := h.basic.2.1 i
    by_cases h1 : (R.lt t i).mem.data.val = 1
    · exfalso
      have e1 := TC.rm_step_set (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) h1
      rw [e1] at hrolei hregi
      rcases TC.rm_settled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) with he | ⟨-, ht, hr3, -⟩
      · rw [he] at hrolei
        unfold IsMember at hi1
        dsimp only at hrolei
        omega
      · rcases hr3 with hr1 | ⟨-, hdt, hhd⟩
        · unfold IsMember at hi1; omega
        · have hh : (decode (R.lt (t + 1) i).reg).head = R.lab i := by
            rw [hregi, (TC.rm_fin D k _).2.2.1, hhd, TC.rm_lab]
            have := R.hlabk i
            omega
          have hoi : o = i := R.hlab (hlab'.trans hh)
          subst hoi
          apply hne'
          rw [hregi, (TC.rm_fin D k _).2.2.2.2.1, TC.rm_fin_dtgt, ht, hdt]
    · have hmi : IsMember R t i := by unfold IsMember; omega
      have e1 := TC.rm_step_mem (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hmi
      rw [e1] at hs4 hm0 hrolei ⊢
      have hr1 : (stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role ≠ 1 := by
        unfold IsMember at hi1; omega
      obtain ⟨hS, hM⟩ := TC.rm_from4 _ _ _ _ hs4 hm0 hr1
      obtain ⟨hH, hG⟩ := TC.rm_hg _ _ _ _ hS hM hs4 hr1
      rw [TC.rm_viewr] at hS hM hH hG
      exact ⟨hmi, hS, hM, hH, hG, fun _ => rfl⟩

/-- **The decision is taken in this round** (stage `3` before the step). -/
theorem TC.rm_P23 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k) (oi : Out)
    (hregi : decode (R.lt (t + 1) i).reg = finish D k oi.reg)
    (h4' : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hne' : (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) i).reg).dtgt)
    (hmi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage = 3)
    (hMi : (decode (R.lt t i).reg).mode = 0)
    (hGi' : (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz)
    (hlo : R.lab o = (decode (R.lt t i).reg).head)
    (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3)
    (hst : oi = stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)))
    (hs4 : oi.reg.stage = 4) :
    decode (R.lt (t + 1) i).reg = withDec (decode (R.lt (t + 1) i).reg)
      (decideDfs (R.G.degree (R.pos (t + 1) i)) (sh_revOf (R.G.rev (R.pos (t + 1) i)))
        (viewOf (R.lt (t + 1) o)) (TC.msAt R (t + 1) i) (decode (R.lt (t + 1) i).reg).gsz) := by
  obtain ⟨hG1a, hG1b⟩ := TC.rm_g1P23 R h i hmi h3 hMi
  have h3v : (viewOf (R.lt t i)).r.stage = 3 := by rw [TC.rm_viewr]; exact h3
  have hMv : (viewOf (R.lt t i)).r.mode = 0 := by rw [TC.rm_viewr]; exact hMi
  have hlov : R.lab o = (viewOf (R.lt t i)).r.head := by rw [TC.rm_viewr]; exact hlo
  have hmsv : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem =
      TC.msAt R t i := rfl
  cases hf : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).find?
      (fun v => v.lab == (viewOf (R.lt t i)).r.head && (v.role == 1 || isMem v)) with
  | none =>
    exfalso
    rw [hst, TC.rm_cls3n _ _ _ _ h3v hMv hf] at hs4
    dsimp only at hs4
    rw [TC.rm_viewr] at hs4
    omega
  | some v =>
    obtain ⟨rfl, hpo⟩ := TC.rm_find_some R t i o _ hlov v hf
    have hcls := TC.rm_cls3 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) h3v hMv (viewOf (R.lt t o)) hf
    rw [← hst, hmsv] at hcls
    simp only [TC.rm_viewr] at hcls
    obtain ⟨hlen, hdr⟩ : ((TC.msAt R t i).filter (fun v => [3, 4].contains v.r.stage)).length =
        (decode (R.lt t i).reg).gsz ∧
        decRec oi.reg = TC.dpj (decideDfs (R.G.degree (R.pos t i))
          (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t o)) (TC.msAt R t i)
          (decode (R.lt t i).reg).gsz) := by
      rcases hcls with he | ⟨hl, -, he⟩ | ⟨hl, -, -, -, -, hd⟩
      · exfalso; rw [he] at hs4; dsimp only at hs4; omega
      · exact ⟨hl, by rw [he]; exact TC.rm_decRec_withDec _ _⟩
      · refine ⟨hl, ?_⟩
        obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, -⟩ := hd
        show [oi.reg.dkind, oi.reg.dport, oi.reg.dnew, oi.reg.dtgt, oi.reg.dG, oi.reg.dhead,
          oi.reg.dmode, oi.reg.dcarry] = _
        rw [d1, d2, d3, d4, d5, d6, d7, d8]
        try rfl
    have hdtgt : (decode (R.lt (t + 1) i).reg).dtgt = 1 - (decode (R.lt t o).reg).tick := by
      rw [hregi, TC.rm_fin_dtgt, TC.rm_dtgt_of _ _ hdr, TC.rm_tick, TC.rm_viewr]
      omega
    have hot : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick := by
      rcases TC.rm_otick R h o hro with hk | ⟨hk, -⟩
      · exact hk
      · exact absurd (hk.trans hdtgt.symm) hne'
    have hG1 : ∀ j, IsMember R t j → ((decode (R.lt t j).reg).stage = 3 ∨
        (decode (R.lt t j).reg).stage = 4) ∧ (decode (R.lt t j).reg).mode = 0 ∧
        (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head := by
      intro j hj
      refine ⟨?_, (hG1a j hj).1, (hG1a j hj).2⟩
      rcases hG1b with hall | hcard
      · exact hall j hj
      · exact (TC.rm_allDec R t i (Or.inl h3) hmi (hlen.trans hcard.symm) j hj).2
    obtain ⟨hpj, hpo'⟩ := TC.rm_pos_home R h o _ hlo hro hG1
    have hgk : (decode (R.lt t i).reg).gsz ≤ k := by
      rw [← hlen, TC.rm_count R t i (Or.inl h3) hmi]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have F : TC.Frame R t (home o) (decode (R.lt t i).reg).head o :=
      { g1 := fun j hj => ⟨hpj j hj, hG1 j hj⟩
        g2 := fun j hj hj4 heq => TC.rm_notAcked R h i j hmi h3 hj hj4 (hG1 j hj).2.1
          (fun o' _ hl' _ => by
            have ho : o' = o := R.hlab (hl'.trans ((hG1 j hj).2.2.trans hlo.symm))
            rw [ho]
            exact heq)
        lo := hlo
        po := hpo'
        ro := hro
        ot := hot }
    obtain ⟨hA, -, -, hrmo⟩ := TC.rm_frame R h F
    have hpi1 := (hA i hmi).2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbpar, hbpp, -⟩ :=
      TC.rm_le _ _ (TC.rm_bd R h.basic o)
    have hN : (((TC.msAt R t i).filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        (((TC.msAt R t i).filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab + 1 ≤
        k + D + 8 := by
      rcases TC.ds_newOwner (TC.msAt R t i) with h0 | ⟨w, hw, -, hwl⟩
      · omega
      · obtain ⟨j, -, -, rfl⟩ := TC.rm_member_at R t i w hw
        rw [← hwl, TC.rm_lab]
        have := R.hlabk j
        omega
    have hle := TC.rm_dec_le (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz (k + D + 8)
      (fun i' => by
        have := R.G.degree_le (R.pos t i)
        rcases TC.tk_getD (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t o)).r i' with h' | h' <;> omega)
      (by rw [TC.rm_viewr]; exact hbpp) (by rw [TC.rm_lab]; have := R.hlabk o; omega)
      (by rw [TC.rm_viewr]; exact hbpar) (by omega) (by omega) hN
    rw [TC.rm_withDec_iff]
    refine ⟨h4', ?_⟩
    rw [hGi', hpi1, hregi, TC.rm_fin_dec, hdr, TC.rm_map_min _ _ hle]
    exact (TC.rm_chain _ _ (viewOf (R.lt t o)) _ (TC.msAt R t i) _ _ hrmo
      (TC.rm_perm R h F i hmi) (TC.rm_msOk R h F i (hpo'.symm.trans hpo))).symm

/-- **The decision was taken before** (stage `4` before the step). -/
theorem TC.rm_P1 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hi1 : IsMember R (t + 1) i) (h4' : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hne' : (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) i).reg).dtgt)
    (hmi : IsMember R t i) (h4 : (decode (R.lt t i).reg).stage = 4)
    (hMi : (decode (R.lt t i).reg).mode = 0)
    (hlo : R.lab o = (decode (R.lt t i).reg).head)
    (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3)
    (hro2 : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o) :
    decode (R.lt (t + 1) i).reg = withDec (decode (R.lt (t + 1) i).reg)
      (decideDfs (R.G.degree (R.pos (t + 1) i)) (sh_revOf (R.G.rev (R.pos (t + 1) i)))
        (viewOf (R.lt (t + 1) o)) (TC.msAt R (t + 1) i) (decode (R.lt (t + 1) i).reg).gsz) := by
  have hdt : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt :=
    TC.rm_agree_dtgt _ _ (agree_persist R hroot t i ⟨hmi, h4⟩ ⟨hi1, h4'⟩)
  have hot0 : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t i).reg).dtgt := by
    intro heq
    rcases TC.rm_otick R h o hro with hk | ⟨-, j, hj, hj4, hjne⟩
    · exact hne' (hk.trans (heq.trans hdt.symm))
    · exact hjne (heq.trans (TC.rm_agree_dtgt _ _ (h.sync.1 i j hmi h4 hj hj4)))
  have hG1 := TC.rm_g1P1 R h i o hmi h4 hMi hlo hot0
  obtain ⟨hpj, hpo'⟩ := TC.rm_pos_home R h o _ hlo hro hG1
  have hpo : R.pos t o = R.pos t i := hpo'.trans (hpj i hmi).symm
  have hM2 := h.recd.2 i o hmi h4 hMi hpo hlo hro2 hot0
  have hdti : (decode (R.lt t i).reg).dtgt = 1 - (decode (R.lt t o).reg).tick := by
    have e := (TC.rm_dtgt_of _ _ ((TC.rm_withDec_iff _ _).mp hM2).2).trans
      (TC.rm_tick _ _ _ _ _)
    rw [TC.rm_viewr] at e
    exact e
  have hot : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick := by
    rcases TC.rm_otick R h o hro with hk | ⟨hk, -⟩
    · exact hk
    · exact absurd (hk.trans (hdti.symm.trans hdt.symm)) hne'
  have F : TC.Frame R t (home o) (decode (R.lt t i).reg).head o :=
    { g1 := fun j hj => ⟨hpj j hj, hG1 j hj⟩
      g2 := fun j hj hj4 => by
        rw [← TC.rm_agree_dtgt _ _ (h.sync.1 i j hmi h4 hj hj4)]
        exact hot0
      lo := hlo
      po := hpo'
      ro := hro
      ot := hot }
  obtain ⟨hA, -, -, hrmo⟩ := TC.rm_frame R h F
  obtain ⟨-, hpi1, -, hkeep⟩ := hA i hmi
  rw [TC.rm_withDec_iff]
  refine ⟨h4', ?_⟩
  rw [hkeep h4, hpi1, TC.rm_chain _ _ (viewOf (R.lt t o)) _ (TC.msAt R t i) _ _ hrmo
    (TC.rm_perm R h F i hmi) (TC.rm_msOk R h F i (hpo'.symm.trans hpo))]
  exact ((TC.rm_withDec_iff _ _).mp hM2).2

/-- **M2 after one round**: before the acknowledgement, the record of a member in stage `DEC` is the
decision the owner of its head computes from the members at its node. -/
theorem TC.rec_m2_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ i o, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 4 →
      (decode (R.lt (t + 1) i).reg).mode = 0 → R.pos (t + 1) o = R.pos (t + 1) i →
      R.lab o = (decode (R.lt (t + 1) i).reg).head →
      ((R.lt (t + 1) o).mem.data.val = 1 ∨ IsMember R (t + 1) o) →
      (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) i).reg).dtgt →
      decode (R.lt (t + 1) i).reg = withDec (decode (R.lt (t + 1) i).reg)
        (decideDfs (R.G.degree (R.pos (t + 1) i)) (sh_revOf (R.G.rev (R.pos (t + 1) i)))
          (viewOf (R.lt (t + 1) o)) (TC.msAt R (t + 1) i) (decode (R.lt (t + 1) i).reg).gsz) := by
  intro i o hi1 h4' hm' _ hlab' _ hne'
  obtain ⟨oi, hci, hregi, hrolei, -⟩ := TC.rm_act R h.basic i
  obtain ⟨fs, fm, fh, fg, -⟩ := TC.rm_fin D k oi.reg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbig, hbih, -, -⟩ :=
    TC.rm_le _ _ (TC.rm_bd R h.basic i)
  have hs4 : oi.reg.stage = 4 := by have := h4'; rw [hregi, fs] at this; omega
  have hm0 : oi.reg.mode = 0 := by have := hm'; rw [hregi, fm] at this; omega
  obtain ⟨hmi, hSi, hMi, hHi, hGi, hstep⟩ :=
    TC.rm_key R h i oi hci hregi hrolei hi1 hs4 hm0 o hlab' hne'
  have hHi' : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
    rw [hregi, fh, hHi]; omega
  have hGi' : (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz := by
    rw [hregi, fg, hGi]; omega
  have hlo : R.lab o = (decode (R.lt t i).reg).head := hlab'.trans hHi'
  have hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3 :=
    h.mode.2.1 i hmi hMi (by omega) o hlo
  have hro2 : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    rcases hro with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  rcases hSi with h3 | h4
  · exact TC.rm_P23 R h i o oi hregi h4' hne' hmi h3 hMi hGi' hlo hro (hstep h3) hs4
  · exact TC.rm_P1 R hroot h i o hi1 h4' hne' hmi h4 hMi hlo hro hro2


end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
