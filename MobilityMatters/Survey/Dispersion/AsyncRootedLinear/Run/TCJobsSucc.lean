module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clauses `JobsOk`, `JobsExact` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: distinct jobs in range, and exact jobs ptr + rank + 1.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 32 clauses
after the fifth extension ruling of 15 Dec 05:45 on #3722 (clauses 29-31 `TgtOk`, `RetStopOk`, `RetDesOk`:
a Retrace stop record has `dnew = 0`, `dG = gsz`, which blocks the `CexRetStop` step; clauses 21-28 added 14 Dec 23:43; earlier: 16 clauses after
the restub ruling of 14 Dec); the hypothesis `h` now carries all of them).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `JobsOk` holds at round `t + 1` | `TC.jobs_succ` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `JobsExact` holds at round `t + 1` | `TC.jobx_succ` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `ShapeOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.shape_succ` | PROVED |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule


/-- The scout fields of a register are cleared. -/
def TC.Clr (r : Reg) : Prop :=
  r.job = 0 ∧ r.jport = 0 ∧ r.wph = 0 ∧ r.fs = 0 ∧ r.lc = 0 ∧ r.slen = 0 ∧ r.s1 = 0 ∧ r.s2 = 0 ∧
    r.s3 = 0 ∧ r.s4 = 0 ∧ r.s5 = 0 ∧ r.rk = 0 ∧ r.rLab = 0 ∧ r.rQA = 0 ∧ r.rQM = 0

theorem TC.js_clr_iff (r : Reg) : clearScout r = r ↔ TC.Clr r := by
  cases r
  simp only [clearScout, TC.Clr, Reg.mk.injEq]
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3,
      h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm,
      h10.symm, h11.symm, h12.symm, h13.symm, h14.symm, h15.symm⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    subst_vars
    simp

theorem TC.js_clr_cs (r : Reg) : TC.Clr (clearScout r) := by
  simp [TC.Clr, clearScout]

/-- Register shape of a member (the per-agent parts of `ShapeOk`). -/
def TC.SPm (r : Reg) : Prop :=
  (r.stage = 0 → TC.Clr r) ∧ (r.mode = 0 → r.carry = 0) ∧
  (r.stage = 4 → r.dkind = 1 → r.dnew = 0 ∧ r.dG = r.gsz ∧ r.dmode = r.mode ∧ r.dhead = r.head ∧
    r.dcarry = r.carry) ∧
  (r.stage = 4 → r.mode = 0 → r.dcarry = 0 ∧ r.dmode ≤ 1 ∧ (r.dkind ≠ 2 → r.dmode = 0)) ∧
  (r.mode ≠ 0 → r.stage = 0 ∨ r.stage = 4) ∧
  (r.mode ≤ 2 ∧ (r.stage = 4 → r.dmode ≤ 2))

/-- Register shape of an agent of role `ρ`. -/
def TC.SP (ρ : ℕ) (r : Reg) : Prop := (ρ = 1 → r.carry = 0) ∧ ((ρ = 2 ∨ ρ = 3) → TC.SPm r)

/-- The record kinds an agent in `DEC` may hold (from `DecKindOk`). -/
def TC.HK (r : Reg) : Prop :=
  r.stage = 4 → (r.mode ≠ 0 → r.dkind = 4 ∨ r.dkind = 5 ∨ r.dkind = 6) ∧
    ((r.dkind = 4 ∨ r.dkind = 5) → r.dmode ≠ 0)

set_option maxHeartbeats 2000000 in
theorem TC.js_dd (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).carry' = 0 ∧ (decideDfs deg revN o ms G).mode' ≤ 1 ∧
    ((decideDfs deg revN o ms G).kind ≠ 2 → (decideDfs deg revN o ms G).mode' = 0) ∧
    ((decideDfs deg revN o ms G).kind = 1 → (decideDfs deg revN o ms G).new = 0 ∧
      (decideDfs deg revN o ms G).g' = G ∧ (decideDfs deg revN o ms G).head' = o.lab) := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

theorem TC.js_dr (o : View) (ms : List View) (mode carry G : ℕ) :
    ((decideRet o ms mode carry G).kind = 4 ∨ (decideRet o ms mode carry G).kind = 5 ∨
      (decideRet o ms mode carry G).kind = 6) ∧ (decideRet o ms mode carry G).mode' ≤ 2 := by
  unfold decideRet
  dsimp only
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
theorem TC.js_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage ∧ (decideDfs deg revN o ms G).oreg.mode = o.r.mode ∧
    (decideDfs deg revN o ms G).oreg.head = o.r.head ∧ (decideDfs deg revN o ms G).oreg.gsz = o.r.gsz ∧
    (decideDfs deg revN o ms G).oreg.carry = o.r.carry ∧ (decideDfs deg revN o ms G).oreg.job = o.r.job ∧
    (decideDfs deg revN o ms G).oreg.dkind = o.r.dkind ∧ (decideDfs deg revN o ms G).oreg.dnew = o.r.dnew ∧
    (decideDfs deg revN o ms G).oreg.dG = o.r.dG ∧ (decideDfs deg revN o ms G).oreg.dmode = o.r.dmode ∧
    (decideDfs deg revN o ms G).oreg.dhead = o.r.dhead ∧
    (decideDfs deg revN o ms G).oreg.dcarry = o.r.dcarry ∧
    (decideDfs deg revN o ms G).oreg.dtgt = o.r.dtgt ∧ (decideDfs deg revN o ms G).oreg.dport = o.r.dport := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TC.js_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    (walk deg revN me os).role = me.role ∧
    ((walk deg revN me os).reg.stage = 2 ∨ (walk deg revN me os).reg.stage = 3) ∧
    (walk deg revN me os).reg.mode = me.r.mode ∧ (walk deg revN me os).reg.head = me.r.head ∧
    (walk deg revN me os).reg.gsz = me.r.gsz ∧ (walk deg revN me os).reg.carry = me.r.carry ∧
    (walk deg revN me os).reg.job = me.r.job ∧ (walk deg revN me os).reg.ptr = me.r.ptr ∧
    (walk deg revN me os).reg.loop0 = me.r.loop0 ∧ (walk deg revN me os).reg.par = me.r.par ∧
    (walk deg revN me os).reg.pPort = me.r.pPort ∧ (walk deg revN me os).reg.tick = me.r.tick ∧
    decRec (walk deg revN me os).reg = decRec me.r := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst, decRec]
  all_goals (split <;> simp [hst])

theorem TC.js_spm_congr {r s : Reg} (h : TC.SPm r) (e1 : s.stage = r.stage) (e2 : s.mode = r.mode)
    (e3 : s.carry = r.carry) (e4 : s.dkind = r.dkind) (e5 : s.dnew = r.dnew) (e6 : s.dG = r.dG)
    (e7 : s.gsz = r.gsz) (e8 : s.dmode = r.dmode) (e9 : s.dhead = r.dhead) (e10 : s.head = r.head)
    (e11 : s.dcarry = r.dcarry) (hc : TC.Clr r → TC.Clr s) : TC.SPm s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun hs => hc (h1 (e1 ▸ hs)), ?_, ?_, ?_, ?_, ?_⟩
  · intro hm; rw [e3]; exact h2 (e2 ▸ hm)
  · intro hs hk; rw [e5, e6, e8, e9, e11, e7, e2, e10, e3]; exact h3 (e1 ▸ hs) (e4 ▸ hk)
  · intro hs hm; rw [e11, e8, e4]; exact h4 (e1 ▸ hs) (e2 ▸ hm)
  · intro hm; rw [e1]; exact h5 (e2 ▸ hm)
  · rw [e2, e1, e8]; exact h6

theorem TC.js_sp_exec (me : View) (hs : TC.SPm me.r) (hk : TC.HK me.r) (h4 : me.r.stage = 4) :
    ((execute me).role = 1 ∧ (execute me).reg.carry = 0) ∨
      ((execute me).role = me.role ∧ TC.SPm (execute me).reg) := by
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hs
  obtain ⟨hk1, hk2⟩ := hk h4
  unfold execute
  dsimp only
  split_ifs with e1 e6 ed
  · simp only [beq_iff_eq] at e1
    refine Or.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; simp [TC.Clr, clearScout]
    · exact h2
    · intro hs; simp at hs
    · intro hs; simp at hs
    · intro _; left; rfl
    · exact ⟨h7.1, fun hs => by simp at hs⟩
  · exact Or.inr ⟨rfl, h1, h2, h3, h5, h6, h7⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · simp only [beq_iff_eq] at e1 e6
    refine Or.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; simp [TC.Clr, clearDec, clearScout]
    · intro hm
      simp only [clearDec, clearScout] at hm ⊢
      by_cases hm0 : me.r.mode = 0
      · exact (h5 h4 hm0).1
      · rcases hk1 hm0 with h | h | h
        · exact absurd hm (hk2 (Or.inl h))
        · exact absurd hm (hk2 (Or.inr h))
        · exact absurd h e6
    · intro hs; simp [clearDec, clearScout] at hs
    · intro hs; simp [clearDec, clearScout] at hs
    · intro _; left; rfl
    · exact ⟨by simp only [clearDec, clearScout]; exact h7.2 h4, fun hs => by simp [clearDec, clearScout] at hs⟩

theorem TC.js_sp_dec (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) (o : View) (ms : List View)
    (hs : TC.SPm r) (hm : r.mode = 0) (hl : o.lab = r.head) :
    TC.SPm (withDec r (decideDfs deg revN o ms r.gsz)) := by
  obtain ⟨d1, d2, d3, d4⟩ := TC.js_dd deg revN o ms r.gsz
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hs
  refine ⟨fun hs => by simp [withDec] at hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2
  · intro _ hk
    simp only [withDec] at hk ⊢
    obtain ⟨a, b, c⟩ := d4 hk
    exact ⟨a, b, by rw [d3 (by omega), hm], by rw [c, hl], by rw [d1, h2 hm]⟩
  · intro _ _
    simp only [withDec]
    exact ⟨d1, d2, d3⟩
  · intro h; exact absurd hm h
  · simp only [withDec]
    exact ⟨h7.1, fun _ => by omega⟩

theorem TC.js_sp_ret (r : Reg) (o : View) (ms : List View) (mode carry G : ℕ)
    (hs : TC.SPm r) (hm : r.mode ≠ 0) :
    TC.SPm (withDec r (decideRet o ms mode carry G)) := by
  obtain ⟨d1, d2⟩ := TC.js_dr o ms mode carry G
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hs
  refine ⟨fun hs => by simp [withDec] at hs, fun h => absurd h hm, ?_, fun _ h => absurd h hm,
    fun _ => Or.inr rfl, ?_⟩
  · intro _ hk
    simp only [withDec] at hk
    omega
  · simp only [withDec]
    exact ⟨h7.1, fun _ => d2⟩

theorem TC.js_pushf (r : Reg) (q : ℕ) : (push r q).mode = r.mode ∧ (push r q).carry = r.carry ∧
    (push r q).job = r.job ∧ (push r q).head = r.head ∧ (push r q).gsz = r.gsz ∧
    (push r q).ptr = r.ptr ∧ (push r q).loop0 = r.loop0 ∧ (push r q).par = r.par ∧
    (push r q).pPort = r.pPort ∧ (push r q).tick = r.tick ∧ decRec (push r q) = decRec r := by
  unfold push setS; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TC.js_sp_mid (r s : Reg) (hs : TC.SPm r) (hm : r.mode = 0)
    (hst : s.stage = 1 ∨ s.stage = 2 ∨ s.stage = 3) (e1 : s.mode = r.mode) (e2 : s.carry = r.carry) :
    TC.SPm s := by
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hs
  refine ⟨fun h => by omega, fun _ => by rw [e2]; exact h2 hm, fun h => by omega, fun h => by omega,
    fun h => by omega, ⟨by omega, fun h => by omega⟩⟩

set_option maxHeartbeats 2000000 in
theorem TC.js_sp_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hs : TC.SPm o.r) : TC.SPm (decideDfs deg revN o ms G).oreg := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -, -⟩ := TC.js_oreg deg revN o ms G
  refine TC.js_spm_congr hs e1 e2 e5 e7 e8 e9 e4 e10 e11 e3 e12 ?_
  intro hc
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact hc

set_option maxHeartbeats 4000000 in
theorem TC.js_sp_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : TC.SPm me.r) (hk : TC.HK me.r) :
    ((stepMember deg revN me os).role = 1 ∧ (stepMember deg revN me os).reg.carry = 0) ∨
      ((stepMember deg revN me os).role = me.role ∧ TC.SPm (stepMember deg revN me os).reg) := by
  have hs' := hs
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hs'
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first
    | exact Or.inr ⟨rfl, hs⟩
    | exact TC.js_sp_exec me hs hk (by simp_all)
    | (have hst : me.r.stage = 2 := by simpa using ‹(me.r.stage == 2) = true›
       obtain ⟨a, b, c, d, e, f, -⟩ := TC.js_walk deg revN me os hst
       refine Or.inr ⟨a, ?_⟩
       have hm0 : me.r.mode = 0 := by
         by_contra hc; rcases h6 hc with h | h <;> omega
       refine ⟨fun h => by omega, fun _ => by rw [f]; exact h2 hm0, fun h => by omega,
         fun h => by omega, fun _ => by rcases b with b | b <;> omega, by rw [c]; omega⟩)
    | (refine Or.inr ⟨rfl, TC.js_sp_dec deg revN me.r _ _ hs (by simp_all) ?_⟩
       have := List.find?_some ‹_ = some _›
       simp only [Bool.and_eq_true, beq_iff_eq] at this
       exact this.1)
    | (refine Or.inr ⟨rfl, TC.js_sp_ret me.r _ _ _ _ _ hs (by simp_all)⟩)
    | exact Or.inr ⟨rfl, TC.js_sp_oreg _ _ _ _ _ hs⟩
    | (refine Or.inr ⟨rfl, TC.js_sp_mid _ _ hs (by simp_all) (by simp) (TC.js_pushf _ _).1
         (TC.js_pushf _ _).2.1⟩)
    | (refine Or.inr ⟨rfl, TC.js_sp_mid _ _ hs (by simp_all) (by simp) (by simp [clearScout])
         (by simp [clearScout])⟩)

set_option maxHeartbeats 2000000 in
theorem TC.js_sp_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hc : me.r.carry = 0) :
    ((stepSettled deg revN me os).role = 1 ∧ (stepSettled deg revN me os).reg.carry = 0) ∨
      ((stepSettled deg revN me os).role = 3 ∧ TC.SPm (stepSettled deg revN me os).reg) := by
  unfold stepSettled
  simp only []
  split
  · exact Or.inl ⟨rfl, hc⟩
  · split_ifs
    · refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨d1, d2, d3, d4⟩ := TC.js_dd deg revN me
        ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)))
        ((‹View›).r.gsz)
      have hoc := (TC.js_oreg deg revN me
        ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab))) ((‹View›).r.gsz)).2.2.2.2.1
      refine ⟨fun h => by simp [withDec] at h, fun _ => ?_, fun _ hk => ?_, fun _ _ => ?_,
        fun h => by simp [withDec] at h, ?_⟩
      · simp only [withDec, clearScout]; rw [hoc, hc]
      · simp only [withDec] at hk ⊢
        obtain ⟨a, b, c⟩ := d4 hk
        exact ⟨a, b, d3 (by omega), c, by simp only [clearScout]; rw [d1, hoc, hc]⟩
      · simp only [withDec]; exact ⟨d1, d2, d3⟩
      · simp only [withDec]; exact ⟨by omega, fun _ => by omega⟩
    · exact Or.inl ⟨rfl, by rw [(TC.js_oreg _ _ _ _ _).2.2.2.2.1]; exact hc⟩
    · exact Or.inl ⟨rfl, hc⟩

theorem TC.js_sp_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) (hs : TC.SP me.role me.r)
    (hk : (me.role = 2 ∨ me.role = 3) → TC.HK me.r) :
    TC.SP (step deg revN me os).role (step deg revN me os).reg := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · rw [TC.rm_step_set _ _ me _ h]
    rcases TC.js_sp_settled deg revN me os (hs.1 h) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨fun _ => b, fun h' => by omega⟩
    · exact ⟨fun h' => by omega, fun _ => b⟩
  all_goals
    rw [TC.rm_step_mem _ _ me _ (by omega)]
    rcases TC.js_sp_member deg revN me os (hs.2 (by omega)) (hk (by omega)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨fun _ => b, fun h' => by omega⟩
    · exact ⟨fun h' => by omega, fun _ => b⟩

theorem TC.js_fin (D kk : ℕ) (r : Reg) :
    (finish D kk r).stage = min r.stage (kk + D + 8) ∧ (finish D kk r).mode = min r.mode (kk + D + 8) ∧
    (finish D kk r).carry = min r.carry (kk + D + 8) ∧ (finish D kk r).gsz = min r.gsz (kk + D + 8) ∧
    (finish D kk r).head = min r.head (kk + D + 8) ∧ (finish D kk r).dkind = min r.dkind (kk + D + 8) ∧
    (finish D kk r).dnew = min r.dnew (kk + D + 8) ∧ (finish D kk r).dG = min r.dG (kk + D + 8) ∧
    (finish D kk r).dmode = min r.dmode (kk + D + 8) ∧ (finish D kk r).dhead = min r.dhead (kk + D + 8) ∧
    (finish D kk r).dcarry = min r.dcarry (kk + D + 8) ∧ (finish D kk r).job = min r.job (kk + D + 8) ∧
    (finish D kk r).jport = min r.jport (kk + D + 8) ∧ (finish D kk r).wph = min r.wph (kk + D + 8) ∧
    (finish D kk r).fs = min r.fs (kk + D + 8) ∧ (finish D kk r).lc = min r.lc (kk + D + 8) ∧
    (finish D kk r).slen = min r.slen (kk + D + 8) ∧ (finish D kk r).s1 = min r.s1 (kk + D + 8) ∧
    (finish D kk r).s2 = min r.s2 (kk + D + 8) ∧ (finish D kk r).s3 = min r.s3 (kk + D + 8) ∧
    (finish D kk r).s4 = min r.s4 (kk + D + 8) ∧ (finish D kk r).s5 = min r.s5 (kk + D + 8) ∧
    (finish D kk r).rk = min r.rk (kk + D + 8) ∧ (finish D kk r).rLab = min r.rLab (kk + D + 8) ∧
    (finish D kk r).rQA = min r.rQA (kk + D + 8) ∧ (finish D kk r).rQM = min r.rQM (kk + D + 8) ∧
    (finish D kk r).dtgt = min r.dtgt (kk + D + 8) ∧ (finish D kk r).tick = min r.tick (kk + D + 8) ∧
    (finish D kk r).ptr = min r.ptr (kk + D + 8) ∧ (finish D kk r).loop0 = min r.loop0 (kk + D + 8) ∧
    (finish D kk r).par = min r.par (kk + D + 8) ∧ (finish D kk r).pPort = min r.pPort (kk + D + 8) ∧
    (finish D kk r).dport = min r.dport (kk + D + 8) := by
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.js_mn {x B c : ℕ} (hB : 8 ≤ B) (hc : c ≤ 4) : min x B = c ↔ x = c := by omega

theorem TC.js_sp_fin (D kk : ℕ) (ρ : ℕ) (r : Reg) (hs : TC.SP ρ r) : TC.SP ρ (finish D kk r) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20,
    e21, e22, e23, e24, e25, e26, -⟩ := TC.js_fin D kk r
  have hB : 8 ≤ kk + D + 8 := by omega
  generalize kk + D + 8 = B at *
  generalize finish D kk r = s at *
  refine ⟨fun h => by rw [e3, hs.1 h]; simp, fun hρ => ?_⟩
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := hs.2 hρ
  refine ⟨fun h => ?_, fun h => ?_, fun h hk => ?_, fun h hm => ?_, fun h => ?_, ?_⟩
  · rw [e1, TC.js_mn hB (by norm_num)] at h
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := h1 h
    simp only [TC.Clr, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, Nat.zero_min, and_self]
  · rw [e2, TC.js_mn hB (by norm_num)] at h
    rw [e3, h2 h]; simp
  · rw [e1, TC.js_mn hB (by norm_num)] at h
    rw [e6, TC.js_mn hB (by norm_num)] at hk
    obtain ⟨a, b, c, d, e⟩ := h3 h hk
    rw [e7, e8, e4, e9, e2, e10, e5, e11, e3, a, b, c, d, e]
    simp
  · rw [e1, TC.js_mn hB (by norm_num)] at h
    rw [e2, TC.js_mn hB (by norm_num)] at hm
    obtain ⟨a, b, c⟩ := h5 h hm
    refine ⟨by rw [e11, a]; simp, by rw [e9]; exact le_trans (Nat.min_le_left _ _) b, fun hk => ?_⟩
    rw [e6] at hk
    have hk' : r.dkind ≠ 2 := fun h' => hk (by rw [h']; exact (TC.js_mn hB (by norm_num)).mpr rfl)
    rw [e9, c hk']; simp
  · have hm : r.mode ≠ 0 := fun h' => h (by rw [e2, h']; simp)
    rcases h6 hm with h' | h'
    · left; rw [e1, h']; simp
    · right; rw [e1, h']; exact (TC.js_mn hB (by norm_num)).mpr rfl
  · refine ⟨by rw [e2]; exact le_trans (Nat.min_le_left _ _) h7.1, fun h => ?_⟩
    rw [e1, TC.js_mn hB (by norm_num)] at h
    rw [e9]; exact le_trans (Nat.min_le_left _ _) (h7.2 h)

/-! ## Non-`DEC` members after one step -/

theorem TC.js_exec_nd (me : View) (h1 : (execute me).role ≠ 1) (h4 : (execute me).reg.stage ≠ 4)
    (hs : me.r.stage = 4) :
    (me.r.dkind = 1 ∧ (execute me).reg.head = me.r.head ∧ (execute me).reg.mode = me.r.mode) ∨
    (me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 ≠ me.r.dnew ∧
      (execute me).reg.head = me.r.dhead ∧ (execute me).reg.mode = me.r.dmode) := by
  revert h1 h4
  unfold execute
  dsimp only
  split_ifs with e1 e6 ed
  · simp only [beq_iff_eq] at e1
    intro _ _; exact Or.inl ⟨e1, rfl, rfl⟩
  · intro _ h; exact absurd hs h
  · intro h; exact absurd rfl h
  · simp only [beq_iff_eq] at e1 e6 ed
    intro _ _; exact Or.inr ⟨e1, e6, ed, rfl, rfl⟩

theorem TC.js_settled_role3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : (stepSettled deg revN me os).role ≠ 1) : (stepSettled deg revN me os).reg.stage = 4 := by
  revert h
  unfold stepSettled
  simp only []
  split
  · intro h; exact absurd rfl h
  · split_ifs
    · intro _; rfl
    · intro h; exact absurd rfl h
    · intro h; exact absurd rfl h

/-- The licence of an executing member: in DFS mode the owner found has acknowledged (or there is
none); in Retrace mode no member at the node is in stage `0`. -/
def TC.LicV (me : View) (os : List View) : Prop :=
  (me.r.mode = 0 → (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = none ∨
    ∃ o, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o ∧
      o.r.tick = me.r.dtgt) ∧
  (me.r.mode ≠ 0 → ∀ v ∈ (me :: os).filter isMem, v.r.stage ≠ 0)

set_option maxHeartbeats 4000000 in
theorem TC.js_nd_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : (stepMember deg revN me os).role ≠ 1) (h4 : (stepMember deg revN me os).reg.stage ≠ 4) :
    (me.r.stage ≠ 4 ∧ (stepMember deg revN me os).reg.head = me.r.head ∧
      (stepMember deg revN me os).reg.mode = me.r.mode) ∨
    (me.r.stage = 4 ∧ stepMember deg revN me os = execute me ∧ TC.LicV me os) := by
  revert h1 h4
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    obtain ⟨-, -, a, b, -⟩ := TC.js_walk deg revN me os h2
    intro _ _; exact Or.inl ⟨by omega, b, a⟩
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | (intro _ _; refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp [h0] <;> omega)
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | (intro _ h; exfalso; exact h rfl)
        | (intro _ h; exfalso; exact h ((TC.js_oreg _ _ _ _ _).1.trans hS))
        | (intro _ _; refine Or.inl ⟨?_, ?_, ?_⟩ <;>
            (first | omega | (simp [clearScout, h0, TC.js_pushf]; done)))
        | (intro _ h; exfalso; exact h hS)
        | (intro hq1 hq2
           rename_i hf _ ht
           refine Or.inr ⟨?_, rfl, fun _ => Or.inr ⟨_, hf, ?_⟩, fun h => absurd h0 h⟩
           · first | trivial | exact hS
           · simpa using ht)
        | (intro _ _
           refine Or.inr ⟨?_, rfl, fun _ => ?_, fun h => absurd h0 h⟩
           · first | trivial | exact hS
           first
             | exact Or.inl ‹_ = none›
             | (refine Or.inr ⟨_, ‹_ = some _›, ?_⟩
                simpa using ‹(_ == _) = true›))
        | skip
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · intro _ _; exact Or.inl ⟨by omega, rfl, rfl⟩
    · split
      all_goals (try split_ifs)
      all_goals first
        | (intro _ h; exfalso; exact h rfl)
        | (intro _ _; refine Or.inl ⟨?_, ?_, ?_⟩ <;> (first | omega | (simp; done)))
        | (intro _ _
           refine Or.inr ⟨by omega, rfl, fun h => absurd h h0, fun _ v hv => ?_⟩
           have := List.isEmpty_iff.mp ‹_›
           intro hv0
           have : v ∈ ((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage) :=
             List.mem_filter.mpr ⟨hv, by simp [hv0]⟩
           simp_all)
        | skip

/-! ## Along the run -/

theorem TC.js_bd (r : Reg) (B : ℕ) (h : ∀ x ∈ r.toList, x ≤ B) :
    r.head ≤ B ∧ r.mode ≤ B ∧ r.stage ≤ B ∧ r.dhead ≤ B ∧ r.dmode ≤ B ∧ r.job ≤ B ∧ r.gsz ≤ B ∧
    r.dkind ≤ B ∧ r.dnew ≤ B ∧ r.dtgt ≤ B ∧ r.tick ≤ B ∧ r.ptr ≤ B ∧ r.loop0 ≤ B ∧ r.par ≤ B ∧
    r.pPort ≤ B := by
  refine ⟨h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_,
    h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;> simp [Reg.toList]

theorem TC.js_sp_t {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    TC.SP (R.lt t c).mem.data.val (decode (R.lt t c).reg) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, -, s8⟩ := h.shape
  exact ⟨fun h1 => s2 c h1, fun hm => ⟨fun h0 => (TC.js_clr_iff _).mp (s1 c hm h0), s3 c hm,
    s4 c hm, s5 c hm, s6 c hm, s8 c hm⟩⟩

theorem TC.js_hk_t {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hm : IsMember R t c) : TC.HK (decode (R.lt t c).reg) := fun hs =>
  ⟨fun hmode => (h.deck c hm hs).2.1 hmode, fun hk => (h.deck c hm hs).2.2 hk⟩

theorem TC.js_role {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hb : TC.BasicOk R t) (c : Fin k) :
    1 ≤ (viewOf (R.lt t c)).role ∧ (viewOf (R.lt t c)).role ≤ 3 := by
  have hne := hb.2.1 c
  have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
  exact ⟨by show 1 ≤ (R.lt t c).mem.data.val; omega, by show (R.lt t c).mem.data.val ≤ 3; omega⟩

theorem TC.js_sp_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    TC.SP (R.lt (t + 1) c).mem.data.val (decode (R.lt (t + 1) c).reg) := by
  obtain ⟨out, hc, hreg, hrole, -⟩ := TC.rm_act R h.basic c
  rw [hreg, hrole]
  apply TC.js_sp_fin
  rcases hc with rfl | rfl
  · exact TC.js_sp_t R h c
  · exact TC.js_sp_step _ _ _ _ (TC.js_role R h.basic c).1 (TC.js_role R h.basic c).2
      (TC.js_sp_t R h c) (fun hm => TC.js_hk_t R h c hm)

/-- The licence of an executing member, on agents. -/
def TC.Lic {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) : Prop :=
  ((decode (R.lt t c).reg).mode = 0 → TC.Acked R t c) ∧
  ((decode (R.lt t c).reg).mode ≠ 0 → ∀ j, IsMember R t j → R.pos t j = R.pos t c →
    (decode (R.lt t j).reg).stage ≠ 0)

theorem TC.js_lic {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k)
    (hl : TC.LicV (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))) : TC.Lic R t c := by
  refine ⟨fun hm o hpo hlo hro => ?_, fun hm j hj hpj => ?_⟩
  · have hf := TC.rm_find_owner R t c o _ hpo hro hlo
    rcases hl.1 hm with hn | ⟨v, hv, ht⟩
    · exact absurd (hf.symm.trans hn) (by simp)
    · have e := hf.symm.trans hv
      cases e
      exact ht
  · have hv1 := TC.rm_mem_view R t c j hpj
    have hv2 := (TC.isMem_viewOf (R.lt t j)).mpr hj
    have hm' : (viewOf (R.lt t c)).r.mode ≠ 0 := by rw [TC.rm_viewr]; exact hm
    have := hl.2 hm' _ (List.mem_filter.mpr ⟨hv1, hv2⟩)
    rw [TC.rm_viewr] at this
    exact this

theorem TC.js_min_self {x B : ℕ} (h : x ≤ B) : min x B = x := Nat.min_eq_left h

/-- **A member outside `DEC` after the round** was a member before: kept outside `DEC` with its head
and mode, or it executed its record (kind `1` keeps head and mode; otherwise it takes `dhead`/`dmode`
and is not the designee), with the licence of an execution. -/
theorem TC.js_nd {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hm' : IsMember R (t + 1) c) (hs' : (decode (R.lt (t + 1) c).reg).stage ≠ 4) :
    IsMember R t c ∧
    (((decode (R.lt t c).reg).stage ≠ 4 ∧
        (decode (R.lt (t + 1) c).reg).head = (decode (R.lt t c).reg).head ∧
        (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode) ∨
      ((decode (R.lt t c).reg).stage = 4 ∧ TC.Lic R t c ∧
        (((decode (R.lt t c).reg).dkind = 1 ∧
            (decode (R.lt (t + 1) c).reg).head = (decode (R.lt t c).reg).head ∧
            (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).mode) ∨
          ((decode (R.lt t c).reg).dkind ≠ 1 ∧ (decode (R.lt t c).reg).dkind ≠ 6 ∧
            R.lab c + 1 ≠ (decode (R.lt t c).reg).dnew ∧
            (decode (R.lt (t + 1) c).reg).head = (decode (R.lt t c).reg).dhead ∧
            (decode (R.lt (t + 1) c).reg).mode = (decode (R.lt t c).reg).dmode)))) := by
  obtain ⟨out, hc, hreg, hrole, -⟩ := TC.rm_act R h.basic c
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := TC.js_bd _ _ (TC.rm_bd R h.basic c)
  obtain ⟨f1, f2, -, -, f5, -⟩ := TC.js_fin D k out.reg
  unfold IsMember at hm'
  rw [hrole] at hm'
  rw [hreg] at hs' ⊢
  rw [f1] at hs'
  have hs4 : out.reg.stage ≠ 4 := fun e => hs' (by rw [e]; omega)
  rw [f2, f5]
  rcases hc with rfl | rfl
  · refine ⟨hm', Or.inl ⟨fun e => hs4 e, TC.js_min_self b1, TC.js_min_self b2⟩⟩
  · have hr := TC.js_role R h.basic c
    obtain h1 | h23 : (viewOf (R.lt t c)).role = 1 ∨
        ((viewOf (R.lt t c)).role = 2 ∨ (viewOf (R.lt t c)).role = 3) := by omega
    · exfalso
      rw [TC.rm_step_set _ _ _ _ h1] at hs4 hm'
      exact hs4 (TC.js_settled_role3 _ _ _ _ (by omega))
    · have hmt : IsMember R t c := h23
      refine ⟨hmt, ?_⟩
      rw [TC.rm_step_mem _ _ _ _ h23] at hs4 hm' ⊢
      rcases TC.js_nd_member _ _ _ _ (by omega) hs4 with ⟨a, b, e⟩ | ⟨a, b, e⟩
      · exact Or.inl ⟨a, by rw [b]; exact TC.js_min_self b1, by rw [e]; exact TC.js_min_self b2⟩
      · refine Or.inr ⟨a, TC.js_lic R t c e, ?_⟩
        rw [b] at hs4 hm' ⊢
        rcases TC.js_exec_nd _ (by omega) hs4 a with ⟨x, y, z⟩ | ⟨x, y, z, u, v⟩
        · exact Or.inl ⟨x, by rw [y]; exact TC.js_min_self b1, by rw [z]; exact TC.js_min_self b2⟩
        · refine Or.inr ⟨x, y, by rw [← TC.rm_lab R t c]; exact z, by rw [u]; exact TC.js_min_self b4,
            by rw [v]; exact TC.js_min_self b5⟩

theorem TC.js_agree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R t i) (hsi : (decode (R.lt t i).reg).stage = 4) (hj : IsMember R t j)
    (hsj : (decode (R.lt t j).reg).stage = 4) :
    (decode (R.lt t i).reg).dkind = (decode (R.lt t j).reg).dkind ∧
    (decode (R.lt t i).reg).dhead = (decode (R.lt t j).reg).dhead ∧
    (decode (R.lt t i).reg).dtgt = (decode (R.lt t j).reg).dtgt ∧
    (decode (R.lt t i).reg).dnew = (decode (R.lt t j).reg).dnew := by
  have e := h.sync.1 i j hi hsi hj hsj
  simp only [decRec, List.cons.injEq] at e
  exact ⟨e.1, e.2.2.2.2.2.1, e.2.2.2.1, e.2.2.1⟩

/-- Clause 7 of `ShapeOk` at `t + 1`: a Retrace-mode member outside `DEC` shares its head with every
member outside `DEC`. -/
theorem TC.js_shape7 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R (t + 1) i) (hj : IsMember R (t + 1) j)
    (hmi : (decode (R.lt (t + 1) i).reg).mode ≠ 0) (hsi : (decode (R.lt (t + 1) i).reg).stage ≠ 4)
    (hsj : (decode (R.lt (t + 1) j).reg).stage ≠ 4) :
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt (t + 1) j).reg).head := by
  obtain ⟨hit, ci⟩ := TC.js_nd R h i hi hsi
  obtain ⟨hjt, cj⟩ := TC.js_nd R h j hj hsj
  have s4 := h.shape.2.2.2.1
  have s7 := h.shape.2.2.2.2.2.2.1
  rcases ci with ⟨ai, bi, ei⟩ | ⟨ai, li, ⟨k1, bi, ei⟩ | ⟨k1, k6, kn, bi, ei⟩⟩
  · rw [ei] at hmi
    rw [bi]
    rcases cj with ⟨aj, bj, ej⟩ | ⟨aj, lj, ⟨x1, bj, ej⟩ | ⟨x1, x6, xn, bj, ej⟩⟩
    · rw [bj]; exact s7 i j hit hjt hmi ai aj
    · exfalso
      have hmj : (decode (R.lt t j).reg).mode ≠ 0 := by
        rcases h.group.2.2.1 j i hjt hit aj ai (by omega) with ⟨-, hm, -⟩ | ⟨-, -, hm, -⟩
        · rw [← hm]; exact hmi
        · rw [← (s4 j hjt aj x1).2.2.1, ← hm]; exact hmi
      rcases (h.deck j hjt aj).2.1 hmj with x | x | x <;> omega
    · rw [bj]
      by_cases hmj : (decode (R.lt t j).reg).mode = 0
      · have hk : (decode (R.lt t j).reg).dkind = 2 ∨ (decode (R.lt t j).reg).dkind = 3 := by
          rcases (h.deck j hjt aj).1 hmj with x | x | x | x <;> omega
        have hdr : TC.DfsRec R t j := ⟨hjt, aj, hmj, by omega⟩
        exact ((h.dpos j hdr).2 (lj.1 hmj) i hit ai).2
      · have hk := (h.deck j hjt aj).2.1 hmj
        rcases (h.retg j hjt aj hmj (by omega)).2.1 i hit ai with
          ⟨-, -, -, -, hh, -⟩ | ⟨h0, -, -, -, -, hp⟩
        · exact hh
        · exact absurd h0 (lj.2 hmj i hit hp)
  · exfalso
    rw [ei] at hmi
    rcases (h.deck i hit ai).2.1 hmi with x | x | x <;> omega
  · rw [bi]
    rw [ei] at hmi
    rcases cj with ⟨aj, bj, ej⟩ | ⟨aj, lj, ⟨x1, bj, ej⟩ | ⟨x1, x6, xn, bj, ej⟩⟩
    · rw [bj]
      by_cases hm : (decode (R.lt t i).reg).mode = 0
      · have hk : (decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3 := by
          rcases (h.deck i hit ai).1 hm with x | x | x | x <;> omega
        have hdr : TC.DfsRec R t i := ⟨hit, ai, hm, by omega⟩
        exact (((h.dpos i hdr).2 (li.1 hm) j hjt aj).2).symm
      · have hk := (h.deck i hit ai).2.1 hm
        rcases (h.retg i hit ai hm (by omega)).2.1 j hjt aj with
          ⟨-, -, -, -, hh, -⟩ | ⟨h0, -, -, -, -, hp⟩
        · exact hh.symm
        · exact absurd h0 (li.2 hm j hjt hp)
    · exfalso
      have := (TC.js_agree R h i j hit ai hjt aj).1
      omega
    · rw [bj]
      exact (TC.js_agree R h i j hit ai hjt aj).2.1

/-- `ShapeOk` after one round, from the certificate at round `t`. -/
theorem TC.js_shape {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.ShapeOk R (t + 1) := by
  have SP := TC.js_sp_succ R h
  refine ⟨fun i hm h0 => (TC.js_clr_iff _).mpr (((SP i).2 hm).1 h0), fun i h1 => (SP i).1 h1,
    fun i hm => ((SP i).2 hm).2.1, fun i hm => ((SP i).2 hm).2.2.1,
    fun i hm => ((SP i).2 hm).2.2.2.1, fun i hm => ((SP i).2 hm).2.2.2.2.1,
    fun i j hi hj hmi hsi hsj => TC.js_shape7 R h i j hi hj hmi hsi hsj,
    fun i hm => ((SP i).2 hm).2.2.2.2.2⟩

/-! ## Jobs: one step of a member -/

/-- The job a member in stage `0` computes from the owner view `o` and the members `ms` at its node. -/
def TC.jobOf (deg : ℕ) (revN : ℕ → ℕ) (me o : View) (ms : List View) : ℕ :=
  if o.r.ptr + ((ms.map (·.lab)).filter (fun l => decide (l < me.lab))).length <
      (probeOrder deg revN o.r).length then
    o.r.ptr + ((ms.map (·.lab)).filter (fun l => decide (l < me.lab))).length + 1
  else 0

/-- What a member step does to the job, head, mode and stage of a member that stays a member in DFS
mode outside stage `0`: a fresh start of the probe (stage `0` to `1`), or the job, head and record
are carried. -/
def TC.JC (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  (me.r.stage = 0 ∧ me.r.mode = 0 ∧ ∃ o, (me :: os).find? (fun v => v.lab == me.r.head &&
      (v.role == 1 || isMem v)) = some o ∧
    (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length = me.r.gsz ∧
    out.reg.stage = 1 ∧ out.reg.head = me.r.head ∧ out.move = none ∧
    out.reg.job = TC.jobOf deg revN me o ((me :: os).filter isMem)) ∨
  (me.r.mode = 0 ∧ (me.r.stage = 1 ∨ me.r.stage = 2 ∨ me.r.stage = 3 ∨ me.r.stage = 4) ∧
    out.reg.job = me.r.job ∧ out.reg.head = me.r.head ∧
    (me.r.stage = 4 → out.reg.stage = 4 ∧ decRec out.reg = decRec me.r ∧ out.move = none ∧
      (out.reg.tick = me.r.tick ∨ (me.lab = me.r.head ∧ me.r.tick ≠ me.r.dtgt ∧
        out.reg.tick = 1 - me.r.tick))))

theorem TC.js_exec_mode (me : View) (hs : me.r.stage = 4)
    (h : (execute me).role ≠ 1) (hm : (execute me).reg.mode = 0)
    (hst : (execute me).reg.stage ≠ 0) :
    (execute me) = ⟨me.role, me.r, none⟩ ∧ me.r.dkind = 6 := by
  revert h hm hst
  unfold execute
  dsimp only
  split_ifs with e1 e6 ed
  · intro _ _ h; exact absurd rfl h
  · simp only [beq_iff_eq] at e6; intro _ _ _; exact ⟨rfl, e6⟩
  · intro h; exact absurd rfl h
  · intro _ _ h; exact absurd rfl h

theorem TC.js_decRec_withDec_ne (r : Reg) (d : Dec) : (withDec r d).job = r.job ∧
    (withDec r d).head = r.head ∧ (withDec r d).stage = 4 := ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem TC.js_jc (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : (stepMember deg revN me os).role ≠ 1) (hm : (stepMember deg revN me os).reg.mode = 0)
    (hst : (stepMember deg revN me os).reg.stage ≠ 0) (hle : (stepMember deg revN me os).reg.stage ≤ 4) :
    TC.JC deg revN me os (stepMember deg revN me os) := by
  revert h1 hm hst hle
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    obtain ⟨-, -, a, b, -, -, c, -⟩ := TC.js_walk deg revN me os h2
    intro _ hm _ _
    exact Or.inr ⟨a ▸ hm, by omega, c, b, fun h => by omega⟩
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, beq_iff_eq, h2, h0, ite_true, ite_false]
      split <;> first | (exfalso; omega) | (intro _ _ _ h; exfalso; simp only at h; omega)
    · -- stage 0
      have h0' : (me.r.mode == 0) = true := by simp [h0]
      simp only [stepMember, hS, h0', beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
      split
      · rename_i o _ hf
        split_ifs with hc hi
        · intro _ _ _ _
          refine Or.inl ⟨hS, h0, o, hf, by simpa using hc, rfl, rfl, rfl, ?_⟩
          simp only [TC.jobOf, hi, ite_true]
        · intro _ _ _ _
          refine Or.inl ⟨hS, h0, o, hf, by simpa using hc, rfl, rfl, rfl, ?_⟩
          simp only [TC.jobOf, hi, ite_false]
          rfl
        · intro _ _ h; exact absurd hS h
      all_goals (intro _ _ h; exfalso; first | omega | exact h hS)
    all_goals
      have h0' : (me.r.mode == 0) = true := by simp [h0]
      simp only [stepMember, hS, h0', beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
      | (exfalso; omega)
      | (intro _ _ _ _; exact Or.inr ⟨h0, by omega, rfl, rfl, fun h => by omega⟩)
      | (intro _ _ _ _; exact Or.inr ⟨h0, by omega, (TC.js_pushf _ _).2.2.1, (TC.js_pushf _ _).2.2.2.1,
          fun h => by omega⟩)
      | (intro _ _ _ _; exact Or.inr ⟨h0, by omega, rfl, rfl, fun _ => ⟨hS, rfl, rfl, Or.inl rfl⟩⟩)
      | (intro hq1 hq2 hq3 hq4
         rename_i hc
         simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
         obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ :=
           TC.js_oreg deg revN me ((me :: os).filter isMem) me.r.gsz
         refine Or.inr ⟨h0, by omega, e6, e3, fun _ => ⟨e1.trans hS, ?_, rfl,
           Or.inr ⟨hc.1.1.1, hc.2, TC.rm_tick _ _ _ _ _⟩⟩⟩
         simp only [decRec, e7, e8, e9, e10, e11, e12, e13, e14])
      | (intro _ _ h; exfalso
         rcases sh_execute_cases me with he | he | he
         · exact ‹_› he
         · exact h he
         · skip)
      | (intro hq1 hq2 hq3 _
         obtain ⟨e, k6⟩ := TC.js_exec_mode me hS hq1 hq2 hq3
         rw [e]
         exact Or.inr ⟨h0, by omega, rfl, rfl, fun _ => ⟨hS, rfl, rfl, Or.inl rfl⟩⟩)
      | skip
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · intro _ hm _ _; exact absurd hm h0
    · split
      all_goals (try split_ifs)
      all_goals first
        | (intro _ hm _ _; exact absurd hm h0)
        | (intro hq1 hq2 hq3 _
           obtain ⟨e, k6⟩ := TC.js_exec_mode me (by omega) hq1 hq2 hq3
           rw [e] at hq2; exact absurd hq2 h0)
        | skip

/-- The owner fields of a register: tick, `ptr`, `loop0`, `par`, `pPort`. -/
def TC.OF (r s : Reg) : Prop :=
  s.tick = r.tick ∧ s.ptr = r.ptr ∧ s.loop0 = r.loop0 ∧ s.par = r.par ∧ s.pPort = r.pPort

theorem TC.js_exec_of (me : View) : TC.OF me.r (execute me).reg := by
  unfold execute TC.OF
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem TC.js_exec_role (me : View) (h : (execute me).role ≠ me.role) :
    (execute me).role = 1 ∧ me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 = me.r.dnew := by
  revert h
  unfold execute
  dsimp only
  split_ifs with e1 e6 ed
  · intro h; exact absurd rfl h
  · intro h; exact absurd rfl h
  · simp only [beq_iff_eq] at e1 e6 ed; intro _; exact ⟨rfl, e1, e6, ed⟩
  · intro h; exact absurd rfl h

theorem TC.js_exec_move (me : View) (h : (execute me).move ≠ none) :
    me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 := by
  revert h
  unfold execute
  dsimp only
  split_ifs with e1 e6 ed
  · intro h; exact absurd rfl h
  · intro h; exact absurd rfl h
  · simp only [beq_iff_eq] at e1 e6; intro _; exact ⟨e1, e6⟩
  · simp only [beq_iff_eq] at e1 e6; intro _; exact ⟨e1, e6⟩

/-- **The four kinds of member steps**: quiet (role and owner fields kept; a move only for a scout), the
acknowledgement of a helper owner, a designation by a fresh DFS decision, or an execution with its
licence. -/
def TC.M4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  (out.role = me.role ∧ TC.OF me.r out.reg ∧ (out.move ≠ none → me.r.stage = 1 ∨ me.r.stage = 2)) ∨
  (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧ me.r.tick ≠ me.r.dtgt ∧
    (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
    out = ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩) ∨
  (me.r.stage = 3 ∧ out.role = me.role ∧ out.move = none ∧
    ∃ o, (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
      me.lab + 1 = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new) ∨
  (me.r.stage = 4 ∧ out = execute me ∧ TC.LicV me os)

set_option maxHeartbeats 4000000 in
theorem TC.js_m4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.M4 deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    obtain ⟨a, -, -, -, -, -, -, b, c, d, e, f, -⟩ := TC.js_walk deg revN me os h2
    exact Or.inl ⟨a, ⟨f, b, c, d, e⟩, fun _ => Or.inr h2⟩
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, beq_iff_eq, h2, h0, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    all_goals
      have h0' : (me.r.mode == 0) = true := by simp [h0]
      simp only [stepMember, hS, h0', beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
      | (exfalso; omega)
      | exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
      | exact Or.inl ⟨rfl, ⟨(TC.js_pushf _ _).2.2.2.2.2.2.2.2.2.1, (TC.js_pushf _ _).2.2.2.2.2.1,
          (TC.js_pushf _ _).2.2.2.2.2.2.1, (TC.js_pushf _ _).2.2.2.2.2.2.2.1,
          (TC.js_pushf _ _).2.2.2.2.2.2.2.2.1⟩, fun _ => Or.inl hS⟩
      | (have hd := ‹((decideDfs _ _ _ _ _).kind == 2 && _ == _) = true›
         simp only [Bool.and_eq_true, beq_iff_eq] at hd
         exact Or.inr (Or.inr (Or.inl ⟨hS, rfl, rfl, _, hd⟩)))
      | (rename_i hc
         simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
         exact Or.inr (Or.inl ⟨hS, h0, hc.1.1.1, hc.2, hc.1.2, rfl⟩))
      | (refine Or.inr (Or.inr (Or.inr ⟨hS, rfl, fun hq => ?_, fun h => absurd h0 h⟩))
         first
           | exact Or.inl ‹_ = none›
           | (rename_i hf _ ht
              exact Or.inr ⟨_, hf, by simpa using ht⟩))
      | skip
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
        | (refine Or.inr (Or.inr (Or.inr ⟨by omega, rfl, fun h => absurd h h0, fun _ v hv => ?_⟩))
           have := List.isEmpty_iff.mp ‹_›
           intro hv0
           have : v ∈ ((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage) :=
             List.mem_filter.mpr ⟨hv, by simp [hv0]⟩
           simp_all)
        | skip

theorem TC.js_settled_cnt (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ ∨
    ((stepSettled deg revN me os).move = none ∧
      (stepSettled deg revN me os).reg.tick = 1 - me.r.tick ∧
      ∃ g0 ∈ os, isMem g0 = true ∧ g0.r.mode = 0 ∧ g0.r.head = me.lab ∧ g0.r.stage = 4 ∧
        me.r.tick ≠ g0.r.dtgt ∧
        ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
          (fun v => v.r.stage == 4)).length = g0.r.gsz) := by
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
      exact Or.inr ⟨rfl, TC.rm_tick _ _ _ _ _, g0, hm.1, hq.1.1, hq.1.2, hq.2, hc.2, hc.1.2, hc.1.1⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨rfl, TC.rm_tick _ _ _ _ _, g0, hm.1, hq.1.1, hq.1.2, hq.2, hc.2, hc.1.2, hc.1.1⟩
    · exact Or.inl rfl

theorem TC.js_vac (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : (stepSettled deg revN me os).role ≠ 1) :
    (stepSettled deg revN me os).reg.stage = 4 ∧ (stepSettled deg revN me os).reg.mode = 0 ∧
    (stepSettled deg revN me os).reg.head = me.lab ∧
    (stepSettled deg revN me os).reg.tick = (stepSettled deg revN me os).reg.dtgt ∧
    (stepSettled deg revN me os).reg.job = 0 ∧ (stepSettled deg revN me os).move = none := by
  revert h
  unfold stepSettled
  simp only []
  split
  · intro h; exact absurd rfl h
  · split_ifs
    · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; exact absurd rfl h
    · intro h; exact absurd rfl h

theorem TC.js_dd_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind ≠ 4 ∧ (decideDfs deg revN o ms G).kind ≠ 5 := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

set_option maxHeartbeats 4000000 in
/-- A member in DFS mode that holds a designated record after its step kept it, or was designated by a
fresh DFS decision. -/
theorem TC.js_pend (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h0 : me.r.mode = 0)
    (hm : me.role = 2 ∨ me.role = 3) (hr : (stepMember deg revN me os).role = me.role)
    (hs : (stepMember deg revN me os).reg.stage = 4)
    (hn : (stepMember deg revN me os).reg.dnew = me.lab + 1)
    (hk : (stepMember deg revN me os).reg.dkind = 2 ∨ (stepMember deg revN me os).reg.dkind = 4 ∨
      (stepMember deg revN me os).reg.dkind = 5) :
    (me.r.stage = 4 ∧ decRec (stepMember deg revN me os).reg = decRec me.r ∧
      (stepMember deg revN me os).move = none) ∨
    (me.r.stage = 3 ∧ ∃ o, (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
      me.lab + 1 = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new) := by
  revert hr hs hn hk
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    intro _ hs; exact absurd hs (TC.rm_walk deg revN me os h2).2
  rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
      (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
    with hS | hS | hS | hS | hS
  rotate_left 4
  · simp only [stepMember, beq_iff_eq, h2, h0, ite_true, ite_false]
    split <;> first | (exfalso; omega) | (intro _ h; exfalso; simp only at h; omega)
  all_goals
    have h0' : (me.r.mode == 0) = true := by simp [h0]
    simp only [stepMember, hS, h0', beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
      ite_false]
  all_goals split
  all_goals (try split_ifs)
  all_goals first
    | (exfalso; omega)
    | (intro _ h; exfalso; simp [clearScout, hS] at h; done)
    | (intro _ h; exfalso; simp [push, setS, hS] at h; (try split at h) <;> simp_all; done)
    | (intro _ h; exfalso; simp [hS] at h; done)
    | (intro _ _ _ _
       have hd := ‹((decideDfs _ _ _ _ _).kind == 2 && _ == _) = true›
       simp only [Bool.and_eq_true, beq_iff_eq] at hd
       refine Or.inr ⟨?_, _, hd⟩
       first | trivial | exact hS)
    | (intro _ _ hn hk
       have hd := ‹¬((decideDfs _ _ _ _ _).kind == 2 && _ == _) = true›
       simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hd
       simp only [withDec] at hn hk
       obtain ⟨k4, k5⟩ := TC.js_dd_kind deg revN ‹View› ((me :: os).filter isMem) me.r.gsz
       exfalso
       rcases hk with hk | hk | hk
       · exact hd hk hn.symm
       · exact k4 hk
       · exact k5 hk)
    | (intro _ _ _ _
       obtain ⟨-, -, -, -, -, -, e7, e8, e9, e10, e11, e12, e13, e14⟩ :=
         TC.js_oreg deg revN me ((me :: os).filter isMem) me.r.gsz
       refine Or.inl ⟨?_, by simp only [decRec, e7, e8, e9, e10, e11, e12, e13, e14], rfl⟩
       first | trivial | exact hS)
    | (intro hr hs _ _
       rcases sh_execute_cases me with he | he | he
       · exfalso; rw [he] at hr; rcases hm with hm | hm <;> omega
       · exfalso; rw [he] at hs; exact absurd hs (by norm_num)
       · refine Or.inl ⟨by first | trivial | exact hS, by rw [he], ?_⟩
         revert he
         unfold execute
         dsimp only
         split_ifs with e1 e6 ed
         · intro he; exfalso; rw [← he] at hS; simp at hS
         · intro _; rfl
         · intro he; exfalso; rw [← he] at hS; simp [homeOnly, clearDec, clearScout] at hS
         · intro he; exfalso; rw [← he] at hS; simp [clearDec, clearScout] at hS)
    | (intro _ _ _ _; refine Or.inl ⟨?_, rfl, rfl⟩; first | trivial | exact hS)
    | skip


theorem TC.js_execjob (me : View) : (execute me).role = 1 ∨ (execute me).reg.job = me.r.job ∨
    (execute me).reg.job = 0 := by
  unfold execute
  dsimp only
  split_ifs <;> simp [clearScout, clearDec]

set_option maxHeartbeats 4000000 in
theorem TC.js_jg (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = 1 ∨ (stepMember deg revN me os).reg.job = me.r.job ∨
    (stepMember deg revN me os).reg.job = 0 ∨
    (me.r.stage = 0 ∧ me.r.mode = 0 ∧ ∃ o, (me :: os).find? (fun v => v.lab == me.r.head &&
      (v.role == 1 || isMem v)) = some o ∧
      (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length = me.r.gsz ∧
      (stepMember deg revN me os).role = me.role ∧ (stepMember deg revN me os).reg.stage = 1 ∧
      (stepMember deg revN me os).reg.head = me.r.head ∧
      (stepMember deg revN me os).reg.job = TC.jobOf deg revN me o ((me :: os).filter isMem)) := by
  have hex := TC.js_execjob me
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    obtain ⟨-, -, -, -, -, -, c, -⟩ := TC.js_walk deg revN me os h2
    exact Or.inr (Or.inl c)
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, beq_iff_eq, h2, h0, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact Or.inr (Or.inl rfl)
    · have h0' : (me.r.mode == 0) = true := by simp [h0]
      simp only [stepMember, hS, h0', beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
      split
      · rename_i o _ hf
        split_ifs with hc hi
        · refine Or.inr (Or.inr (Or.inr ⟨by first | trivial | exact hS, h0, o, hf, by simpa using hc, rfl, rfl, rfl, ?_⟩))
          simp only [TC.jobOf, hi, ite_true]
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      all_goals first | exact Or.inr (Or.inl rfl) | (exfalso; omega)
    all_goals
      have h0' : (me.r.mode == 0) = true := by simp [h0]
      simp only [stepMember, hS, h0', beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
        ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inl (TC.js_pushf _ _).2.2.1)
      | exact Or.inr (Or.inl (TC.js_oreg _ _ _ _ _).2.2.2.2.2.1)
      | (rcases hex with e | e | e
         · exact Or.inl e
         · exact Or.inr (Or.inl e)
         · exact Or.inr (Or.inr (Or.inl e)))
      | (exfalso; omega)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inr (Or.inl rfl)
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inr (Or.inl rfl)
        | (rcases hex with e | e | e
           · exact Or.inl e
           · exact Or.inr (Or.inl e)
           · exact Or.inr (Or.inr (Or.inl e)))

theorem TC.js_po_le (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) : (probeOrder deg revN r).length ≤ deg := by
  have hn := TC.probeOrder_nodup deg revN r
  have hs : (probeOrder deg revN r).toFinset ⊆ Finset.range deg := by
    intro x hx
    rw [List.mem_toFinset] at hx
    unfold probeOrder at hx
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact Finset.mem_range.mpr hx.2.1
  rw [← List.toFinset_card_of_nodup hn]
  simpa using Finset.card_le_card hs

theorem TC.js_jobOf_le (deg : ℕ) (revN : ℕ → ℕ) (me o : View) (ms : List View) :
    TC.jobOf deg revN me o ms ≤ deg := by
  unfold TC.jobOf
  have := TC.js_po_le deg revN o.r
  split_ifs <;> omega

theorem TC.js_po_congr (deg : ℕ) (revN : ℕ → ℕ) (r r' : Reg) (h1 : r'.loop0 = r.loop0)
    (h2 : r'.par = r.par) (h3 : r'.pPort = r.pPort) :
    probeOrder deg revN r' = probeOrder deg revN r := by
  simp only [probeOrder, h1, h2, h3]


theorem TC.js_find_agent {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (H : ℕ) (v : View)
    (hf : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).find?
      (fun v => v.lab == H && (v.role == 1 || isMem v)) = some v) :
    ∃ o, v = viewOf (R.lt t o) ∧ R.pos t o = R.pos t i ∧ R.lab o = H ∧
      ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) := by
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hp
  obtain ⟨o, hpo, rfl⟩ : ∃ o, R.pos t o = R.pos t i ∧ v = viewOf (R.lt t o) := by
    rcases List.mem_cons.mp hm with e | e
    · exact ⟨i, rfl, e⟩
    · obtain ⟨a, -, hpa, e'⟩ := TC.tk_os_mem R t i v e
      exact ⟨a, hpa, e'⟩
  refine ⟨o, rfl, hpo, by rw [← TC.rm_lab]; exact hp.1, ?_⟩
  rcases hp.2 with e | e
  · exact Or.inl e
  · exact Or.inr ((TC.isMem_viewOf _).mp e)

/-- A member that starts a probe in round `t` (stage `0` to `1`), with the owner it read. -/
def TC.FreshA {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
  IsMember R t i ∧ (decode (R.lt t i).reg).stage = 0 ∧ (decode (R.lt t i).reg).mode = 0 ∧
  ∃ o, R.pos t o = R.pos t i ∧ R.lab o = (decode (R.lt t i).reg).head ∧
    ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) ∧
    (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [0, 1].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz ∧
    (decode (R.lt (t + 1) i).reg).stage = 1 ∧
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
    (decode (R.lt (t + 1) i).reg).job = TC.jobOf (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i)) (viewOf (R.lt t o))
      ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)

/-- A DFS-mode member that carries its job and head through round `t`. -/
def TC.CarriedA {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
  IsMember R t i ∧ (decode (R.lt t i).reg).mode = 0 ∧
  ((decode (R.lt t i).reg).stage = 1 ∨ (decode (R.lt t i).reg).stage = 2 ∨
    (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4) ∧
  (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job ∧
  (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
  ((decode (R.lt t i).reg).stage = 4 → (decode (R.lt (t + 1) i).reg).stage = 4 ∧
    R.pos (t + 1) i = R.pos t i)

theorem TC.js_jobOf_B {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (v : Fin n)
    (me o : View) (ms : List View) :
    min (TC.jobOf (R.G.degree v) (sh_revOf (R.G.rev v)) me o ms) (k + D + 8) =
      TC.jobOf (R.G.degree v) (sh_revOf (R.G.rev v)) me o ms := by
  have h1 := TC.js_jobOf_le (R.G.degree v) (sh_revOf (R.G.rev v)) me o ms
  have h2 := R.G.degree_le v
  omega

theorem TC.js_ajg {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm' : IsMember R (t + 1) i) (hj : 0 < (decode (R.lt (t + 1) i).reg).job) :
    (IsMember R t i ∧ (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job) ∨
      TC.FreshA R t i := by
  obtain ⟨out, hc, hreg, hrole, -⟩ := TC.rm_act R h.basic i
  obtain ⟨b1, -, -, -, -, b6, -⟩ := TC.js_bd _ _ (TC.rm_bd R h.basic i)
  obtain ⟨f1, -, -, -, f5, -, -, -, -, -, -, f12, -⟩ := TC.js_fin D k out.reg
  unfold IsMember at hm'
  rw [hrole] at hm'
  rw [hreg, f12] at hj
  rcases hc with rfl | hc
  · exact Or.inl ⟨hm', by rw [hreg, f12]; exact TC.js_min_self b6⟩
  · have hr := TC.js_role R h.basic i
    obtain h1 | h23 : (viewOf (R.lt t i)).role = 1 ∨
        ((viewOf (R.lt t i)).role = 2 ∨ (viewOf (R.lt t i)).role = 3) := by omega
    · exfalso
      rw [TC.rm_step_set _ _ _ _ h1] at hc
      subst hc
      have := (TC.js_vac _ _ _ _ (fun e => by rw [e] at hm'; simp at hm')).2.2.2.2.1
      rw [this] at hj; simp at hj
    · rw [TC.rm_step_mem _ _ _ _ h23] at hc
      have J := TC.js_jg (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
      rw [← hc] at J
      rcases J with e | e | e | ⟨hS, h0, v, hf, hcnt, -, hs1, hh, hjo⟩
      · rw [e] at hm'; simp at hm'
      · exact Or.inl ⟨h23, by rw [hreg, f12, e]; exact TC.js_min_self b6⟩
      · rw [e] at hj; simp at hj
      · obtain ⟨o, rfl, hpo, hlo, hro⟩ := TC.js_find_agent R t i _ v hf
        right
        refine ⟨h23, hS, h0, o, hpo, hlo, hro, hcnt, ?_, ?_, ?_⟩
        · rw [hreg, f1, hs1]; omega
        · rw [hreg, f5, hh]; exact TC.js_min_self b1
        · rw [hreg, f12, hjo]; exact TC.js_jobOf_B R _ _ _ _

theorem TC.js_ajc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm' : IsMember R (t + 1) i) (h0' : (decode (R.lt (t + 1) i).reg).mode = 0)
    (hs0 : (decode (R.lt (t + 1) i).reg).stage ≠ 0) (hs4 : (decode (R.lt (t + 1) i).reg).stage ≤ 4)
    (hA : (decode (R.lt (t + 1) i).reg).stage = 4 → ¬ TC.Acked R (t + 1) i) :
    TC.FreshA R t i ∨ TC.CarriedA R t i := by
  obtain ⟨out, hc, hreg, hrole, hpos⟩ := TC.rm_act R h.basic i
  obtain ⟨b1, b2, b3, -, -, b6, -⟩ := TC.js_bd _ _ (TC.rm_bd R h.basic i)
  obtain ⟨f1, f2, -, -, f5, -, -, -, -, -, -, f12, -⟩ := TC.js_fin D k out.reg
  have hB : 8 ≤ k + D + 8 := by omega
  unfold IsMember at hm'
  rw [hrole] at hm'
  rw [hreg, f2] at h0'
  rw [hreg, f1] at hs0 hs4
  have hm0 : out.reg.mode = 0 := (TC.js_mn hB (by omega)).mp h0'
  have hst0 : out.reg.stage ≠ 0 := fun e => hs0 (by rw [e]; omega)
  have hst4 : out.reg.stage ≤ 4 := by omega
  rcases hc with rfl | hc
  · right
    refine ⟨hm', hm0, by dsimp only at hst0 hst4; omega, by rw [hreg, f12]; exact TC.js_min_self b6,
      by rw [hreg, f5]; exact TC.js_min_self b1,
      fun e => ⟨by rw [hreg, f1]; dsimp only; rw [e]; omega, by rw [hpos]; rfl⟩⟩
  · have hr := TC.js_role R h.basic i
    obtain h1 | h23 : (viewOf (R.lt t i)).role = 1 ∨
        ((viewOf (R.lt t i)).role = 2 ∨ (viewOf (R.lt t i)).role = 3) := by omega
    · exfalso
      rw [TC.rm_step_set _ _ _ _ h1] at hc
      obtain ⟨v1, -, v3, v4, -, -⟩ := TC.js_vac _ _ _ _ (fun e => by rw [← hc] at e; rw [e] at hm'; simp at hm')
      rw [← hc] at v1 v3 v4
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, -, -⟩ := TC.js_fin D k out.reg
      refine hA (by rw [hreg, f1, v1]; omega) ?_
      intro a _ hla _
      have hd := TC.st_fin hreg
      rw [hreg, f5, v3, TC.rm_lab, TC.js_min_self (Nat.le_of_lt (by have := R.hlabk i; omega))] at hla
      rw [R.hlab hla, hd.1, hd.2, v4]
    · rw [TC.rm_step_mem _ _ _ _ h23] at hc
      have J := TC.js_jc (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
      rw [← hc] at J
      rcases J (by omega) hm0 hst0 hst4 with ⟨hS, h0, v, hf, hcnt, hs1, hh, -, hjo⟩ |
          ⟨h0, hS, hjo, hh, h4⟩
      · obtain ⟨o, rfl, hpo, hlo, hro⟩ := TC.js_find_agent R t i _ v hf
        left
        refine ⟨h23, hS, h0, o, hpo, hlo, hro, hcnt, ?_, ?_, ?_⟩
        · rw [hreg, f1, hs1]; omega
        · rw [hreg, f5, hh]; exact TC.js_min_self b1
        · rw [hreg, f12, hjo]; exact TC.js_jobOf_B R _ _ _ _
      · right
        refine ⟨h23, h0, hS, by rw [hreg, f12, hjo]; exact TC.js_min_self b6,
          by rw [hreg, f5, hh]; exact TC.js_min_self b1, fun e => ?_⟩
        exact ⟨by rw [hreg, f1, (h4 e).1]; omega, by rw [hpos, (h4 e).2.2.1]; rfl⟩


theorem TC.js_c01 {s : ℕ} (h : ([0, 1] : List ℕ).contains s = true) : s = 0 ∨ s = 1 := by
  simp at h; omega

/-- The stage-`0`/`1` members at the node of a fresh member, as a set of agents. -/
theorem TC.js_fcnt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} (i : Fin k)
    (hF : TC.FreshA R t i) :
    ∃ S : Finset (Fin k), S.card = (decode (R.lt t i).reg).gsz ∧
      ∀ b ∈ S, IsMember R t b ∧ R.pos t b = R.pos t i ∧
        ((decode (R.lt t b).reg).stage = 0 ∨ (decode (R.lt t b).reg).stage = 1) := by
  obtain ⟨hi, hs, -, o, -, -, -, hc, -⟩ := hF
  rw [TC.st_filter2] at hc
  have hq : (isMem (viewOf (R.lt t i)) && ([0, 1] : List ℕ).contains (viewOf (R.lt t i)).r.stage) =
      true := by
    rw [(TC.isMem_viewOf _).mpr hi, TC.rm_viewr, hs]; simp
  rw [TC.st_cnt_ms R t i (fun v => isMem v && ([0, 1] : List ℕ).contains v.r.stage) hq] at hc
  refine ⟨_, hc, fun b hb => ?_⟩
  have hb' := (Finset.mem_filter.mp hb).2
  simp only [Bool.and_eq_true] at hb'
  rw [TC.rm_viewr] at hb'
  exact ⟨(TC.isMem_viewOf _).mp hb'.2.1, hb'.1, TC.js_c01 hb'.2.2⟩

open Classical in
/-- **A fresh probe start sees no member in `DEC`.** -/
theorem TC.js_lfresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hF : TC.FreshA R t i) (g : Fin k) (hg : IsMember R t g) (hg4 : (decode (R.lt t g).reg).stage = 4) :
    False := by
  obtain ⟨S, hSc, hS⟩ := TC.js_fcnt R i hF
  obtain ⟨hi, his, him, o, hpo, hlo, -, -, -⟩ := hF
  have hgS : g ∉ S := fun hb => by rcases (hS g hb).2.2 with e | e <;> omega
  -- all members in `S` once the members number `gsz i`
  have key : (Finset.univ.filter (fun j => IsMember R t j)).card ≤ (decode (R.lt t i).reg).gsz →
      False := fun hc => hgS (TC.st_sub_all R t S (fun b hb => (hS b hb).1) (hSc ▸ hc) g hg)
  by_cases hmg : (decode (R.lt t g).reg).mode = 0
  · rcases (h.deck g hg hg4).1 hmg with hk | hk | hk | hk
    rotate_left 3
    · have := (h.stop g hg hg4 hmg hk i hi).1; omega
    all_goals
      have hk3 : (decode (R.lt t g).reg).dkind = 1 ∨ (decode (R.lt t g).reg).dkind = 2 ∨
          (decode (R.lt t g).reg).dkind = 3 := by omega
      have hdr : TC.DfsRec R t g := ⟨hg, hg4, hmg, hk3⟩
      have hAck : TC.Acked R t g := fun a _ hla _ =>
        h.sync.2 g a hg hg4 hmg hk3 ⟨i, hi, by omega, by omega⟩ hla
      obtain ⟨-, hgz, hmd, hhd, -⟩ := h.dsync.2 g hdr hAck i hi (by omega)
      have hcnt := (h.count g hdr).1 hAck
      -- the members out of `DEC` contain `S`
      have hsub : S ⊆ Finset.univ.filter (fun j => IsMember R t j ∧
          (decode (R.lt t j).reg).stage ≠ 4) := fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hS b hb).1, by rcases (hS b hb).2.2 with e | e <;> omega⟩
      have hle := Finset.card_le_card hsub
      have hdes : (decode (R.lt t g).reg).dnew = R.lab g + 1 := by
        by_contra hne
        have : g ∈ Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧
            (decode (R.lt t j).reg).dnew ≠ R.lab j + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hg4, hne⟩
        have := Finset.card_pos.mpr ⟨g, this⟩
        omega
      have hk2 : (decode (R.lt t g).reg).dkind = 2 := by
        rcases h.basic.2.2.1 g hg hg4 hdes with e | e | e <;> omega
      obtain ⟨a, hla, hna, -⟩ := h.mode.2.2.1 g hg hmg hg4 (Or.inl hk2)
      have hag : a = g := R.hlab (by have := hna hk2; omega)
      subst hag
      have hog : o = a := R.hlab (hlo.trans ((hhd him).trans hla.symm))
      subst hog
      have hp := ((h.dpos o hdr).2 hAck i hi (by omega)).1
      rw [if_neg (by omega)] at hp
      exact h.tgt o hg hg4 (Or.inl hk2) (hpo.trans hp).symm
  · have hk := (h.deck g hg hg4).2.1 hmg
    obtain ⟨-, h2, h3⟩ := h.retg g hg hg4 hmg hk
    rcases h2 i hi (by omega) with ⟨-, hgz, hmd, -⟩ | ⟨-, -, hmd, -⟩
    · rcases hk with hk | hk | hk
      · exact (h.deck g hg hg4).2.2 (Or.inl hk) (by omega)
      · exact (h.deck g hg hg4).2.2 (Or.inr hk) (by omega)
      · obtain ⟨hn0, -, hdg⟩ := h.rstop g hg hg4 hmg hk
        apply key
        rw [hgz, ← h3, hn0]
        exact Finset.card_le_card (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj, Nat.succ_ne_zero _⟩)
    · exact hmg (hmd ▸ him)


theorem TC.js_set_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role = 1 ∨ (stepSettled deg revN me os).role = 3 := by
  unfold stepSettled
  simp only []
  split
  · exact Or.inl rfl
  · split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem TC.js_of_fin {D k : ℕ} {r s r' : Reg} (hreg : r' = finish D k s) (hOF : TC.OF r s)
    (hb : ∀ x ∈ r.toList, x ≤ k + D + 8) : TC.OF r r' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b11, b12, b13, b14, b15⟩ := TC.js_bd _ _ hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f28, f29, f30,
    f31, f32, -⟩ := TC.js_fin D k s
  obtain ⟨o1, o2, o3, o4, o5⟩ := hOF
  subst hreg
  exact ⟨by rw [f28, o1]; exact TC.js_min_self b11, by rw [f29, o2]; exact TC.js_min_self b12,
    by rw [f30, o3]; exact TC.js_min_self b13, by rw [f31, o4]; exact TC.js_min_self b14,
    by rw [f32, o5]; exact TC.js_min_self b15⟩

/-- The tick, pointer and parent record of an owner: kept, or an acknowledgement (tick flipped)
with `gsz` members in stage `DEC`. -/
theorem TC.js_own {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o : Fin k)
    (ho : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) :
    (TC.OF (decode (R.lt t o).reg) (decode (R.lt (t + 1) o).reg) ∧
      ((R.lt t o).mem.data.val = 1 → (R.lt (t + 1) o).mem.data.val = 1)) ∨
    ((decode (R.lt (t + 1) o).reg).tick = 1 - (decode (R.lt t o).reg).tick ∧
      ∃ g, IsMember R t g ∧ R.pos t g = R.pos t o ∧ (decode (R.lt t g).reg).stage = 4 ∧
        (decode (R.lt t g).reg).mode = 0 ∧ (decode (R.lt t g).reg).head = R.lab o ∧
        (decode (R.lt t o).reg).tick ≠ (decode (R.lt t g).reg).dtgt ∧
        ∃ S : Finset (Fin k), S.card = (decode (R.lt t g).reg).gsz ∧
          ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4) := by
  obtain ⟨out, hc, hreg, hrole, -⟩ := TC.rm_act R h.basic o
  have hbd := TC.rm_bd R h.basic o
  have hfin := TC.st_fin hreg
  have hB : 8 ≤ k + D + 8 := by omega
  rcases hc with rfl | hc
  · exact Or.inl ⟨TC.js_of_fin hreg ⟨rfl, rfl, rfl, rfl, rfl⟩ hbd, fun e => hrole.trans e⟩
  rcases ho with h1 | h3
  · rw [TC.rm_step_set _ _ _ _ h1] at hc
    rcases TC.js_settled_cnt (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) with e | ⟨-, htk, g0, hg0, hgm, hgmo,
        hgh, hg4, hgt, hcnt⟩
    · rw [← hc] at e
      subst e
      exact Or.inl ⟨TC.js_of_fin hreg ⟨rfl, rfl, rfl, rfl, rfl⟩ hbd, fun _ => hrole⟩
    · rw [← hc] at htk
      right
      refine ⟨by rw [hfin.1, htk, TC.rm_viewr]; exact TC.js_min_self (by omega), ?_⟩
      obtain ⟨b, -, hbp, rfl⟩ := TC.tk_os_mem R t o g0 hg0
      rw [TC.st_filter2, TC.st_len_os] at hcnt
      refine ⟨b, (TC.isMem_viewOf _).mp hgm, hbp, hg4, hgmo, by rw [← TC.rm_viewr, hgh, TC.rm_lab], hgt, _, hcnt,
        fun c hc => ?_⟩
      have hc' := (Finset.mem_filter.mp hc).2.2.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hc'
      exact ⟨(TC.isMem_viewOf _).mp hc'.1.1.1, hc'.2⟩
  · have h23 : (viewOf (R.lt t o)).role = 2 ∨ (viewOf (R.lt t o)).role = 3 := Or.inr h3
    rw [TC.rm_step_mem _ _ _ _ h23] at hc
    have M := TC.js_m4 (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o))
    rw [← hc] at M
    rcases M with ⟨-, hOF, -⟩ | ⟨hs4, hm0, hlh, htd, hcnt, hout⟩ | ⟨-, -, -, v, hk2, hnew⟩ | ⟨-, hout, -⟩
    · exact Or.inl ⟨TC.js_of_fin hreg hOF hbd, fun e => absurd (e.symm.trans h3) (by decide)⟩
    · right
      subst hout
      refine ⟨by rw [hfin.1, TC.rm_tick, TC.rm_viewr]; exact TC.js_min_self (by omega), o, Or.inr h3,
        rfl, hs4, hm0, by rw [← TC.rm_viewr, ← hlh, TC.rm_lab], htd, ?_⟩
      rw [TC.st_filter2] at hcnt
      have hq : (isMem (viewOf (R.lt t o)) && ([4] : List ℕ).contains (viewOf (R.lt t o)).r.stage) =
          true := by
        rw [(TC.isMem_viewOf _).mpr (Or.inr h3), hs4]; simp
      rw [TC.st_cnt_ms R t o (fun v => isMem v && ([4] : List ℕ).contains v.r.stage) hq] at hcnt
      refine ⟨_, hcnt, fun b hb => ?_⟩
      have hb' := (Finset.mem_filter.mp hb).2
      simp only [Bool.and_eq_true] at hb'
      rw [TC.rm_viewr] at hb'
      exact ⟨(TC.isMem_viewOf _).mp hb'.2.1, TC.st_c4 hb'.2.2⟩
    · exfalso
      have hd : ((decideDfs (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o))) v
          ((viewOf (R.lt t o) :: sh_osOf (coLights (R.pos t) (R.lt t) o)).filter isMem)
          (viewOf (R.lt t o)).r.gsz).kind == 2 && (viewOf (R.lt t o)).lab + 1 ==
          (decideDfs (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o))) v
          ((viewOf (R.lt t o) :: sh_osOf (coLights (R.pos t) (R.lt t) o)).filter isMem)
          (viewOf (R.lt t o)).r.gsz).new) = true := by
        rw [hk2, ← hnew]; simp
      rcases TC.st_desig _ _ _ _ _ _ hd with h0 | ⟨w, hw, hw2, hwl⟩
      · rw [TC.rm_lab] at h0
        have := (h.root o h0).1
        omega
      · rcases List.mem_cons.mp (List.mem_filter.mp hw).1 with e | e
        · subst e
          have : (2 : ℕ) = 3 := hw2.symm.trans h3
          omega
        · obtain ⟨b, hb, -, rfl⟩ := TC.tk_os_mem R t o w e
          rw [TC.rm_lab, TC.rm_lab] at hwl
          exact hb (R.hlab hwl)
    · have he := TC.js_exec_of (viewOf (R.lt t o))
      rw [TC.rm_viewr, ← hout] at he
      exact Or.inl ⟨TC.js_of_fin hreg he hbd, fun e => absurd (e.symm.trans h3) (by decide)⟩

/-- **A role changes** only by a vacating owner (role `1` to `3`) or a designated member settling by
executing its record (with the licence of an execution). -/
theorem TC.js_rchg {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hne : (R.lt (t + 1) c).mem.data.val ≠ (R.lt t c).mem.data.val) :
    ((R.lt t c).mem.data.val = 1 ∧ (R.lt (t + 1) c).mem.data.val = 3) ∨
    (IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧ TC.Lic R t c ∧
      (decode (R.lt t c).reg).dkind ≠ 1 ∧ (decode (R.lt t c).reg).dkind ≠ 6 ∧
      R.lab c + 1 = (decode (R.lt t c).reg).dnew ∧ (R.lt (t + 1) c).mem.data.val = 1) := by
  obtain ⟨out, hc, -, hrole, -⟩ := TC.rm_act R h.basic c
  rw [hrole] at hne ⊢
  rcases hc with rfl | hc
  · exact absurd rfl hne
  have hr := TC.js_role R h.basic c
  obtain h1 | h23 : (viewOf (R.lt t c)).role = 1 ∨
      ((viewOf (R.lt t c)).role = 2 ∨ (viewOf (R.lt t c)).role = 3) := by omega
  · rw [TC.rm_step_set _ _ _ _ h1] at hc
    left
    refine ⟨h1, ?_⟩
    rcases TC.js_set_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) with e | e <;> rw [← hc] at e
    · exact absurd (e.trans h1.symm) hne
    · exact e
  · rw [TC.rm_step_mem _ _ _ _ h23] at hc
    have M := TC.js_m4 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [← hc] at M
    rcases M with ⟨hr', -⟩ | ⟨-, -, -, -, -, hout⟩ | ⟨-, hr', -⟩ | ⟨hs4, hout, hl⟩
    · exact absurd hr' hne
    · subst hout; exact absurd rfl hne
    · exact absurd hr' hne
    · have hvr : (viewOf (R.lt t c)).role = (R.lt t c).mem.data.val := rfl
      rw [← hvr, hout] at hne ⊢
      obtain ⟨e1, k1, k6, hd⟩ := TC.js_exec_role _ hne
      right
      exact ⟨h23, hs4, TC.js_lic R t c hl, k1, k6, by rw [← TC.rm_lab]; exact hd, e1⟩

/-- Membership is kept when no owner vacates and no designated member settles. -/
theorem TC.js_memstab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hV : ∀ a, (R.lt t a).mem.data.val = 1 → (R.lt (t + 1) a).mem.data.val = 3 → False)
    (hE : ∀ c, IsMember R t c → (decode (R.lt t c).reg).stage = 4 → TC.Lic R t c →
      (decode (R.lt t c).reg).dkind ≠ 1 → (decode (R.lt t c).reg).dkind ≠ 6 →
      R.lab c + 1 = (decode (R.lt t c).reg).dnew → False) (j : Fin k) :
    IsMember R (t + 1) j ↔ IsMember R t j := by
  by_cases he : (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val
  · unfold IsMember; rw [he]
  · rcases TC.js_rchg R h j he with ⟨a, b⟩ | ⟨a, b, c, d, e, f, -⟩
    · exact (hV j a b).elim
    · exact (hE j a b c d e f).elim


/-- **Who moves**: a scout (stage `1`/`2`) or a member executing a move record. -/
theorem TC.js_move {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (hmv : R.pos (t + 1) a ≠ R.pos t a) :
    IsMember R t a ∧ ((decode (R.lt t a).reg).stage = 1 ∨ (decode (R.lt t a).reg).stage = 2 ∨
      ((decode (R.lt t a).reg).stage = 4 ∧ (decode (R.lt t a).reg).dkind ≠ 1 ∧
        (decode (R.lt t a).reg).dkind ≠ 6)) := by
  obtain ⟨out, hc, -, -, hpos⟩ := TC.rm_act R h.basic a
  have hnm : out.move ≠ none := fun e => by rw [hpos, e] at hmv; exact hmv rfl
  rcases hc with rfl | hc
  · exact absurd rfl hnm
  have hr := TC.js_role R h.basic a
  obtain h1 | h23 : (viewOf (R.lt t a)).role = 1 ∨
      ((viewOf (R.lt t a)).role = 2 ∨ (viewOf (R.lt t a)).role = 3) := by omega
  · rw [TC.rm_step_set _ _ _ _ h1] at hc
    have := (TC.st_settled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a))).1
    rw [← hc] at this
    exact absurd this hnm
  · rw [TC.rm_step_mem _ _ _ _ h23] at hc
    have M := TC.js_m4 (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a))
    rw [← hc] at M
    refine ⟨h23, ?_⟩
    rcases M with ⟨-, -, hm⟩ | ⟨-, -, -, -, -, hout⟩ | ⟨-, -, hm, -⟩ | ⟨hs4, hout, -⟩
    · rcases hm hnm with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rw [hout] at hnm; exact absurd rfl hnm
    · exact absurd hm hnm
    · rw [hout] at hnm
      obtain ⟨k1, k6⟩ := TC.js_exec_move _ hnm
      exact Or.inr (Or.inr ⟨hs4, k1, k6⟩)

theorem TC.js_wd_dtgt (r : Reg) (d : Dec) : (withDec r d).dtgt = d.oreg.tick := rfl

/-- **An acknowledgement in round `t`** of a record not yet acknowledged makes it acknowledged. -/
theorem TC.js_ackflip {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hi : IsMember R t i) (hs : (decode (R.lt t i).reg).stage = 4)
    (hm : (decode (R.lt t i).reg).mode = 0) (hnA : ¬ TC.Acked R t i)
    (hlo : R.lab o = (decode (R.lt t i).reg).head)
    (htk : (decode (R.lt (t + 1) o).reg).tick = 1 - (decode (R.lt t o).reg).tick)
    (hdt : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt)
    (hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head) :
    TC.Acked R (t + 1) i := by
  have : ∃ a, R.pos t a = R.pos t i ∧ R.lab a = (decode (R.lt t i).reg).head ∧
      ((R.lt t a).mem.data.val = 1 ∨ IsMember R t a) ∧
      (decode (R.lt t a).reg).tick ≠ (decode (R.lt t i).reg).dtgt := by
    unfold TC.Acked at hnA
    push_neg at hnA
    exact hnA
  obtain ⟨a, hpa, hla, hra, hta⟩ := this
  have hao : a = o := R.hlab (hla.trans hlo.symm)
  subst hao
  have hM := h.recd.2 i a hi hs hm hpa hla hra hta
  have e1 := congrArg Reg.dtgt hM
  have hd : (decode (R.lt t i).reg).dtgt = 1 - (decode (R.lt t a).reg).tick := by
    rw [e1, TC.js_wd_dtgt, TC.rm_tick, TC.rm_viewr]
  intro b _ hlb _
  have hba : b = a := R.hlab (hlb.trans (hhd.trans hla.symm))
  subst hba
  rw [htk, hdt, hd]

/-- **An acknowledgement persists** while the record is kept at its node. -/
theorem TC.js_ackpers {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs : (decode (R.lt t i).reg).stage = 4)
    (hm : (decode (R.lt t i).reg).mode = 0) (hA : TC.Acked R t i)
    (hdt : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt)
    (hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head)
    (hp : R.pos (t + 1) i = R.pos t i) :
    TC.Acked R (t + 1) i := by
  intro a hpa hla _
  rw [hhd] at hla
  have hra0 := h.mode.2.1 i hi hm (by omega) a hla
  have hk := (h.deck i hi hs).1 hm
  have key : (decode (R.lt t a).reg).tick = (decode (R.lt t i).reg).dtgt := by
    by_cases hpa0 : R.pos t a = R.pos t i
    · exact hA a hpa0 hla (by rcases hra0 with e | e; exact Or.inl e; exact Or.inr (Or.inr e))
    · have hmv : R.pos (t + 1) a ≠ R.pos t a := by
        rw [hpa, hp]; exact fun e => hpa0 e.symm
      obtain ⟨ham, hst⟩ := TC.js_move R h a hmv
      rcases hst with s12 | s12 | ⟨s4, k1, k6⟩
      all_goals first
        | (have hag := TC.js_agree R h a i ham s4 hi hs
           have hk3 : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
               (decode (R.lt t i).reg).dkind = 3 := by omega
           exact absurd ((h.dpos i ⟨hi, hs, hm, hk3⟩).1 a ham s4) hpa0)
        | (by_cases k6 : (decode (R.lt t i).reg).dkind = 6
           · have := (h.stop i hi hs hm k6 a ham).1; omega
           · have hk3 : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
                 (decode (R.lt t i).reg).dkind = 3 := by omega
             exact h.sync.2 i a hi hs hm hk3 ⟨a, ham, by omega, by omega⟩ hla)
  rcases TC.js_own R h a hra0 with ⟨hof, -⟩ | ⟨-, g, hg, -, hg4, -, -, htg, -⟩
  · rw [hof.1, key, hdt]
  · have hag := TC.js_agree R h g i hg hg4 hi hs
    exact absurd (key.trans hag.2.2.1.symm) htg

open Classical in
/-- **Transfer of the exact jobs** through a round that keeps the members and the owner. -/
theorem TC.js_xfer {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} (i o : Fin k)
    (hmem : ∀ j, IsMember R (t + 1) j ↔ IsMember R t j)
    (hOF : TC.OF (decode (R.lt t o).reg) (decode (R.lt (t + 1) o).reg))
    (hnh : TC.nextHome R (t + 1) home o = home o)
    (hJ1 : (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card <
        (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).length →
      (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card + 1)
    (hJ2 : (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).length ≤ (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card →
      (decode (R.lt (t + 1) i).reg).job = 0) :
    ((decode (R.lt (t + 1) o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧ R.lab j < R.lab i)).card <
        (probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o)))
          (decode (R.lt (t + 1) o).reg)).length →
      (decode (R.lt (t + 1) i).reg).job = (decode (R.lt (t + 1) o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧ R.lab j < R.lab i)).card + 1) ∧
    ((probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o)))
          (decode (R.lt (t + 1) o).reg)).length ≤ (decode (R.lt (t + 1) o).reg).ptr +
        (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧ R.lab j < R.lab i)).card →
      (decode (R.lt (t + 1) i).reg).job = 0) := by
  have hr : (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧ R.lab j < R.lab i)) =
      (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)) :=
    Finset.filter_congr (fun j _ => by rw [hmem j])
  rw [hr, hnh, TC.js_po_congr _ _ _ _ hOF.2.2.1 hOF.2.2.2.1 hOF.2.2.2.2, hOF.2.1]
  exact ⟨hJ1, hJ2⟩


/-- A member outside stages `0`, `3`, `4` sees no member in `DEC`. -/
theorem TC.js_no4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage ≠ 0)
    (hs3 : (decode (R.lt t i).reg).stage ≠ 3) (hs4 : (decode (R.lt t i).reg).stage ≠ 4)
    (g : Fin k) (hg : IsMember R t g) (hg4 : (decode (R.lt t g).reg).stage = 4) : False := by
  by_cases hmg : (decode (R.lt t g).reg).mode = 0
  · rcases (h.deck g hg hg4).1 hmg with hk | hk | hk | hk
    rotate_left 3
    · have := (h.stop g hg hg4 hmg hk i hi).1; omega
    all_goals
      have hk3 : (decode (R.lt t g).reg).dkind = 1 ∨ (decode (R.lt t g).reg).dkind = 2 ∨
          (decode (R.lt t g).reg).dkind = 3 := by omega
      have hAck : TC.Acked R t g := fun a _ hla _ =>
        h.sync.2 g a hg hg4 hmg hk3 ⟨i, hi, hs3, hs4⟩ hla
      exact hs0 (h.dsync.2 g ⟨hg, hg4, hmg, hk3⟩ hAck i hi hs4).1
  · have hk := (h.deck g hg hg4).2.1 hmg
    rcases (h.retg g hg hg4 hmg hk).2.1 i hi hs4 with ⟨e, -⟩ | ⟨e, -⟩ <;> exact hs0 e

/-- With no member in `DEC`, the members and the owners' records are kept. -/
theorem TC.js_q0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hno : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 → False) :
    (∀ j, IsMember R (t + 1) j ↔ IsMember R t j) ∧
    (∀ o, ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) →
      TC.OF (decode (R.lt t o).reg) (decode (R.lt (t + 1) o).reg)) := by
  refine ⟨TC.js_memstab R h (fun a ha1 ha3 => ?_) (fun c hc hc4 _ _ _ _ => hno c hc hc4), fun o ho => ?_⟩
  · obtain ⟨g, hg, -, -, -, hg4, -⟩ := TC.st_vrun R h a ha1 ha3
    exact hno g hg hg4
  · rcases TC.js_own R h o ho with ⟨hof, -⟩ | ⟨-, g, hg, -, hg4, -⟩
    · exact hof
    · exact (hno g hg hg4).elim

/-- With a member in stage `3`, the members and the owners' records are kept. -/
theorem TC.js_q3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs3 : (decode (R.lt t i).reg).stage = 3) :
    (∀ j, IsMember R (t + 1) j ↔ IsMember R t j) ∧
    (∀ o, ((R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) →
      TC.OF (decode (R.lt t o).reg) (decode (R.lt (t + 1) o).reg)) := by
  have hall : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).mode = 0 → ∀ S : Finset (Fin k), S.card = (decode (R.lt t g).reg).gsz →
      (∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4) → False := by
    intro g hg hg4 hg0 S hSc hS
    have hc := TC.st_count R h i hi (by omega) (by omega) g hg hg4 hg0
    have := (hS i (TC.st_sub_all R t S (fun b hb => (hS b hb).1) (by omega) i hi)).2
    omega
  refine ⟨TC.js_memstab R h (fun a ha1 ha3 => ?_) (fun c hc hc4 hl hk1 hk6 _ => ?_), fun o ho => ?_⟩
  · obtain ⟨g, hg, -, hg0, -, hg4, -, S, hSc, hS⟩ := TC.st_vrun R h a ha1 ha3
    exact hall g hg hg4 hg0 S hSc (fun b hb => ⟨(hS b hb).1, (hS b hb).2.1⟩)
  · by_cases hmc : (decode (R.lt t c).reg).mode = 0
    · have hAck := hl.1 hmc
      rcases (h.deck c hc hc4).1 hmc with hk | hk | hk | hk
      · exact hk1 hk
      rotate_left 2
      · exact hk6 hk
      all_goals
        have hk3 : (decode (R.lt t c).reg).dkind = 1 ∨ (decode (R.lt t c).reg).dkind = 2 ∨
            (decode (R.lt t c).reg).dkind = 3 := by omega
        have := (h.dsync.2 c ⟨hc, hc4, hmc, hk3⟩ hAck i hi (by omega)).1
        omega
    · have hk := (h.deck c hc hc4).2.1 hmc
      rcases (h.retg c hc hc4 hmc hk).2.1 i hi (by omega) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  · rcases TC.js_own R h o ho with ⟨hof, -⟩ | ⟨-, g, hg, -, hg4, hg0, -, -, S, hSc, hS⟩
    · exact hof
    · exact (hall g hg hg4 hg0 S hSc hS).elim

open Classical in
/-- The rank a member reads at its node is its rank among all members when all stand there. -/
theorem TC.js_lrank {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i) :
    ((((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).map
      (·.lab)).filter (fun l => decide (l < (viewOf (R.lt t i)).lab))).length =
      (Finset.univ.filter (fun j => IsMember R t j ∧ R.lab j < R.lab i)).card := by
  rw [List.filter_map, List.length_map, TC.st_filter2, List.filter_cons_of_neg (by simp),
    TC.st_len_os]
  congr 1
  apply Finset.filter_congr
  intro b _
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, TC.rm_lab]
  constructor
  · rintro ⟨-, -, hm, hl⟩
    exact ⟨(TC.isMem_viewOf _).mp hm, hl⟩
  · rintro ⟨hm, hl⟩
    exact ⟨fun e => by subst e; omega, hall b hm, (TC.isMem_viewOf _).mpr hm, hl⟩


theorem TC.js_jobx {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.JobsExact R (t + 1) (TC.nextHome R (t + 1) home) := by
  intro i o hm' h0' hS' hlo
  have hs0 : (decode (R.lt (t + 1) i).reg).stage ≠ 0 := by
    rcases hS' with e | e | e | ⟨e, -⟩ <;> omega
  have hs4 : (decode (R.lt (t + 1) i).reg).stage ≤ 4 := by
    rcases hS' with e | e | e | ⟨e, -⟩ <;> omega
  have hA : (decode (R.lt (t + 1) i).reg).stage = 4 → ¬ TC.Acked R (t + 1) i := by
    intro e
    rcases hS' with e1 | e1 | e1 | ⟨-, hna⟩
    · omega
    · omega
    · omega
    · exact hna
  rcases TC.js_ajc R h i hm' h0' hs0 hs4 hA with hF | ⟨hi, h0, hst, hjob, hhd, h44⟩
  · have hno := TC.js_lfresh R h i hF
    obtain ⟨hqm, hqo⟩ := TC.js_q0 R h hno
    obtain ⟨S, hSc, hS⟩ := TC.js_fcnt R i hF
    obtain ⟨hi, his, him, o', hpo, hlo', -, -, -, hhd, hjob⟩ := hF
    have hoo : o' = o := R.hlab (hlo'.trans (hhd.symm.trans hlo.symm))
    subst hoo
    obtain ⟨o'', ho1, hT, hho⟩ := h.mode.1 i hi him
    have hoo : o'' = o' := R.hlab (ho1.trans hlo'.symm)
    subst hoo
    have hro : (R.lt t o'').mem.data.val = 1 ∨ (R.lt t o'').mem.data.val = 3 := by
      rcases hT with e | e | ⟨hdm, hd4, -⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact (hno o'' hdm hd4).elim
    have hnh := (TC.tree_keep R hroot hinit ht h o'' hT).2.2.2.2.2.2.1
    have hhome : home o'' = R.pos t i := by
      rw [hho]; unfold TC.baseOf; rw [if_neg (by omega)]
    have hcard := h.group.2.2.2 (fun j hj e => hno j hj e) i hi
    have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i := fun j hj =>
      (hS j (TC.st_sub_all R t S (fun b hb => (hS b hb).1) (by omega) j hj)).2.1
    refine TC.js_xfer R i o'' hqm (hqo o'' hro) hnh (fun hlt => ?_) (fun hle => ?_)
    · rw [hjob]; unfold TC.jobOf
      rw [TC.js_lrank R t i hall, TC.rm_viewr, ← hhome, if_pos hlt]
    · rw [hjob]; unfold TC.jobOf
      rw [TC.js_lrank R t i hall, TC.rm_viewr, ← hhome, if_neg (Nat.not_lt.mpr hle)]
  · have hlo' : R.lab o = (decode (R.lt t i).reg).head := hlo.trans hhd
    have hst0 : (decode (R.lt t i).reg).stage ≠ 0 := by omega
    have hro := h.mode.2.1 i hi h0 hst0 o hlo'
    have hT : TC.TreeAg R t o := by
      rcases hro with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    have hnh := (TC.tree_keep R hroot hinit ht h o hT).2.2.2.2.2.2.1
    rcases hst with s | s | s | s
    · obtain ⟨hqm, hqo⟩ := TC.js_q0 R h (TC.js_no4 R h i hi (by omega) (by omega) (by omega))
      exact TC.js_xfer R i o hqm (hqo o hro) hnh
        (fun hlt => by rw [hjob]; exact (h.jobx i o hi h0 (Or.inl s) hlo').1 hlt)
        (fun hle => by rw [hjob]; exact (h.jobx i o hi h0 (Or.inl s) hlo').2 hle)
    · obtain ⟨hqm, hqo⟩ := TC.js_q0 R h (TC.js_no4 R h i hi (by omega) (by omega) (by omega))
      exact TC.js_xfer R i o hqm (hqo o hro) hnh
        (fun hlt => by rw [hjob]; exact (h.jobx i o hi h0 (Or.inr (Or.inl s)) hlo').1 hlt)
        (fun hle => by rw [hjob]; exact (h.jobx i o hi h0 (Or.inr (Or.inl s)) hlo').2 hle)
    · obtain ⟨hqm, hqo⟩ := TC.js_q3 R h i hi s
      exact TC.js_xfer R i o hqm (hqo o hro) hnh
        (fun hlt => by rw [hjob]; exact (h.jobx i o hi h0 (Or.inr (Or.inr (Or.inl s))) hlo').1 hlt)
        (fun hle => by rw [hjob]; exact (h.jobx i o hi h0 (Or.inr (Or.inr (Or.inl s))) hlo').2 hle)
    · obtain ⟨h4', hp'⟩ := h44 s
      have hnA' := hA h4'
      have hdr := TC.st_rec R h i hi s hm' h4'
      simp only [decRec, List.cons.injEq] at hdr
      have hdt : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt := hdr.2.2.2.1
      have hnA : ¬ TC.Acked R t i := fun hAt => hnA' (TC.js_ackpers R h i hi s h0 hAt hdt hhd hp')
      have hof : TC.OF (decode (R.lt t o).reg) (decode (R.lt (t + 1) o).reg) ∧
          ((R.lt t o).mem.data.val = 1 → (R.lt (t + 1) o).mem.data.val = 1) := by
        rcases TC.js_own R h o hro with x | ⟨htk, -⟩
        · exact x
        · exact (hnA' (TC.js_ackflip R h i o hi s h0 hnA hlo' htk hdt hhd)).elim
      have hk4 := (h.deck i hi s).1 h0
      have hqm : ∀ j, IsMember R (t + 1) j ↔ IsMember R t j := by
        refine TC.js_memstab R h (fun a ha1 ha3 => ?_) (fun c hc hc4 hl hk1 hk6 _ => ?_)
        · obtain ⟨g, hg, -, -, hgh, hg4, -⟩ := TC.st_vrun R h a ha1 ha3
          have hgh' : (decode (R.lt t g).reg).head = (decode (R.lt t i).reg).head := by
            by_cases k6 : (decode (R.lt t i).reg).dkind = 6
            · exact (h.stop i hi s h0 k6 g hg).2.2.1
            · have hk3 : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
                  (decode (R.lt t i).reg).dkind = 3 := by omega
              have hpg := (h.dpos i ⟨hi, s, h0, hk3⟩).1 g hg hg4
              exact (h.grp.1 i g hi s h0 hk4 hnA hg hpg).2
          have hao : a = o := R.hlab (hgh.symm.trans (hgh'.trans hlo'.symm))
          subst hao
          have := hof.2 ha1
          omega
        · have hag := TC.js_agree R h c i hc hc4 hi s
          have hk3 : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
              (decode (R.lt t i).reg).dkind = 3 := by omega
          have hpc := (h.dpos i ⟨hi, s, h0, hk3⟩).1 c hc hc4
          have hmc : (decode (R.lt t c).reg).mode = 0 := h.dsync.1 c hc hc4 (by omega)
          have hAc := hl.1 hmc
          have hhc := (h.grp.1 i c hi s h0 hk4 hnA hc hpc).2
          apply hnA
          intro a hpa hla hra
          rw [← hag.2.2.1]
          exact hAc a (hpa.trans hpc.symm) (hla.trans hhc.symm) hra
      exact TC.js_xfer R i o hqm hof.1 hnh
        (fun hlt => by
          rw [hjob]; exact (h.jobx i o hi h0 (Or.inr (Or.inr (Or.inr ⟨s, hnA⟩))) hlo').1 hlt)
        (fun hle => by
          rw [hjob]; exact (h.jobx i o hi h0 (Or.inr (Or.inr (Or.inr ⟨s, hnA⟩))) hlo').2 hle)


open Classical in
/-- Distinct members have distinct ranks. -/
theorem TC.js_rank_inj {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i j : Fin k) (hi : IsMember R t i) (hj : IsMember R t j)
    (he : (Finset.univ.filter (fun x => IsMember R t x ∧ R.lab x < R.lab i)).card =
      (Finset.univ.filter (fun x => IsMember R t x ∧ R.lab x < R.lab j)).card) : i = j := by
  have key : ∀ a b : Fin k, IsMember R t a → R.lab a < R.lab b →
      (Finset.univ.filter (fun x => IsMember R t x ∧ R.lab x < R.lab a)).card <
      (Finset.univ.filter (fun x => IsMember R t x ∧ R.lab x < R.lab b)).card := by
    intro a b ha hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, hab⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by omega⟩
  rcases lt_trichotomy (R.lab i) (R.lab j) with hl | hl | hl
  · have := key i j hi hl; omega
  · exact R.hlab hl
  · have := key j i hj hl; omega

open Classical in
/-- The job of a fresh probe start, through any agent labelled with its head. -/
theorem TC.js_fjob {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hF : TC.FreshA R t i) (hp : 0 < (decode (R.lt (t + 1) i).reg).job) (o : Fin k)
    (hlo : R.lab o = (decode (R.lt t i).reg).head) :
    (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t o).reg).ptr +
      (Finset.univ.filter (fun x => IsMember R t x ∧ R.lab x < R.lab i)).card + 1 ∧
    ∀ j, IsMember R t j → R.pos t j = R.pos t i ∧
      ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 1) := by
  have hno := TC.js_lfresh R h i hF
  obtain ⟨S, hSc, hS⟩ := TC.js_fcnt R i hF
  obtain ⟨hi, -, -, o', -, hlo', -, -, -, -, hjob⟩ := hF
  have hoo : o' = o := R.hlab (hlo'.trans hlo.symm)
  subst hoo
  have hcard := h.group.2.2.2 (fun j hj e => hno j hj e) i hi
  have hsub : ∀ j, IsMember R t j → j ∈ S := fun j hj =>
    TC.st_sub_all R t S (fun b hb => (hS b hb).1) (by omega) j hj
  have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i := fun j hj => (hS j (hsub j hj)).2.1
  refine ⟨?_, fun j hj => (hS j (hsub j hj)).2⟩
  rw [hjob] at hp ⊢
  unfold TC.jobOf at hp ⊢
  rw [TC.js_lrank R t i hall, TC.rm_viewr] at hp ⊢
  split_ifs at hp ⊢
  · rfl
  · omega

open Classical in
theorem TC.js_fk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hF : TC.FreshA R t i) (hj : IsMember R t j)
    (he : (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t j).reg).job)
    (hp : 0 < (decode (R.lt t j).reg).job) : i = j := by
  obtain ⟨hi, his, him, o, -, hlo, -⟩ := id hF
  obtain ⟨hji, hall⟩ := TC.js_fjob R h i hF (by rw [he]; exact hp) o hlo
  rcases (hall j hj).2 with s0 | s1
  · have := ((TC.js_clr_iff _).mp (h.shape.1 j hj s0)).1
    omega
  · obtain ⟨-, hmd, hhd, -⟩ := h.group.1 i j hi hj (by omega) (by omega)
    have hlo' : R.lab o = (decode (R.lt t j).reg).head := hlo.trans (hhd him)
    have hx := h.jobx j o hj (hmd.symm.trans him) (Or.inl s1) hlo'
    by_cases hlt : (decode (R.lt t o).reg).ptr +
        (Finset.univ.filter (fun x => IsMember R t x ∧ R.lab x < R.lab j)).card <
        (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
          (decode (R.lt t o).reg)).length
    · have e1 := hx.1 hlt
      exact TC.js_rank_inj R t i j hi hj (by omega)
    · have := hx.2 (Nat.le_of_not_lt hlt); omega

theorem TC.js_jobs {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.JobsOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  refine ⟨fun i j hi' hj' hp he => ?_, fun i o hi' h0' hs' hp hlo => ?_⟩
  · rcases TC.js_ajg R h i hi' hp with ⟨hi, ei⟩ | hFi <;>
      rcases TC.js_ajg R h j hj' (by rw [← he]; exact hp) with ⟨hj, ej⟩ | hFj
    · exact h.jobs.1 i j hi hj (ei ▸ hp) (ei.symm.trans (he.trans ej))
    · exact (TC.js_fk R h j i hFj hi (he.symm.trans ei) (by rw [← ei]; exact hp)).symm
    · exact TC.js_fk R h i j hFi hj (he.trans ej) (by rw [← ej, ← he]; exact hp)
    · obtain ⟨hi, his, him, o, -, hlo, -⟩ := id hFi
      obtain ⟨hj, hjs, -, -⟩ := id hFj
      obtain ⟨-, -, hhd, -⟩ := h.group.1 i j hi hj (by omega) (by omega)
      have e1 := (TC.js_fjob R h i hFi hp o hlo).1
      have e2 := (TC.js_fjob R h j hFj (by rw [← he]; exact hp) o (hlo.trans (hhd him))).1
      exact TC.js_rank_inj R t i j hi hj (by omega)
  · have hx := TC.js_jobx R hroot hinit ht h i o hi' h0'
      (by rcases hs' with e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))) hlo
    by_cases hlt : (decode (R.lt (t + 1) o).reg).ptr +
        (Finset.univ.filter (fun x => IsMember R (t + 1) x ∧ R.lab x < R.lab i)).card <
        (probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
          (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o)))
          (decode (R.lt (t + 1) o).reg)).length
    · have := hx.1 hlt; omega
    · have := hx.2 (Nat.le_of_not_lt hlt); omega


/-- **`JobsOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.jobs_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.JobsOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  exact TC.js_jobs R hroot hinit ht h

/-- **`JobsExact` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.jobx_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.JobsExact R (t + 1) (TC.nextHome R (t + 1) home) := by
  exact TC.js_jobx R hroot hinit ht h

/-- **`ShapeOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.shape_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.ShapeOk R (t + 1) := by
  exact TC.js_shape R hroot hinit ht h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
