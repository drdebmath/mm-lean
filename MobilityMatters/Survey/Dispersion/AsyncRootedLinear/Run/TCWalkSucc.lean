module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCWalkW
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCJobsSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCScoutSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clause `WalkOk` after one round (hub task 3742 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: scout walks.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`); consumed by
`TC.walk_succ` in `Run/TCHomesSucc.lean`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `WalkOk` holds at round `t + 1` | `TC.walk_succ_core` | PROVED (part (W) from `TC.walk_succ_W`, part (S) from `TC.ws_S`) |
| (helper) part (S) of `WalkOk` after one round: case split kept / probe start / scout leaves / walk step | `TC.ws_S` | PROVED |
| (helper) a probe conclusion transfers across a quiet scout round | `TC.ws_xfer` | PROVED |
| (helper) the static walk `swalk` is stable after six steps and respects the probe-relevant fields | `TC.ws_stab`, `TC.ws_swalkPE` | PROVED |
| (helper) quiet scout round facts, originally in `Run/TCHomesSucc.lean` as `ps_*`: the `wq_*` lemmas below are the shared proofs, and exactly these `ps_*` names in `Run/TCHomesSucc.lean` are thin applications of them: `TC.ps_exec`, `TC.ps_probeOrder`, `TC.ps_resolve_v`, `TC.ps_resolve_P`, `TC.ps_setS`, `TC.ps_walk_fields`, `TC.ps_quiet_member`, `TC.ps_finK`, `TC.ps_settled_keep`, `TC.ps_qB`, `TC.ps_res`, `TC.ps_vis`, `TC.ps_settled_stage`, `TC.ps_os_mem`, `TC.ps_setAt_head`, `TC.ps_walk4`. Also shared by definition: `TC.PsQ` is `TC.WqQ` and `TC.psP` is `TC.wqP` | `TC.wq_exec`, `TC.wq_probeOrder`, `TC.wq_resolve_v`, `TC.wq_resolve_P`, `TC.wq_setS`, `TC.wq_walk_fields`, `TC.wq_quiet_member`, `TC.wq_finK`, `TC.wq_settled_keep`, `TC.wq_qB`, `TC.wq_res`, `TC.wq_vis`, `TC.wq_settled_stage`, `TC.wq_os_mem`, `TC.wq_setAt_head`, `TC.wq_walk4`, `TC.WqQ`, `TC.wqP` | PROVED |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem TC.ws_setS (r : Reg) (m q : ℕ) :
    (setS r m q).stage = r.stage ∧ (setS r m q).wph = r.wph ∧ (setS r m q).fs = r.fs ∧
    (setS r m q).lc = r.lc ∧ (setS r m q).slen = r.slen ∧ (setS r m q).rk = r.rk ∧
    (setS r m q).rLab = r.rLab ∧ (setS r m q).rQA = r.rQA ∧ (setS r m q).rQM = r.rQM ∧
    (setS r m q).jport = r.jport ∧ (setS r m q).job = r.job ∧ (setS r m q).head = r.head ∧
    (setS r m q).mode = r.mode := by
  unfold setS
  split <;> simp

theorem TC.ws_setS_s (r : Reg) (m q : ℕ) :
    (setS r m q).s1 = (if m = 1 then q else r.s1) ∧ (setS r m q).s2 = (if m = 2 then q else r.s2) ∧
    (setS r m q).s3 = (if m = 3 then q else r.s3) ∧ (setS r m q).s4 = (if m = 4 then q else r.s4) ∧
    (setS r m q).s5 = (if m = 5 then q else r.s5) := by
  unfold setS
  split <;> simp_all

theorem TC.ws_getS (r : Reg) (m : ℕ) :
    getS r m = if m = 1 then r.s1 else if m = 2 then r.s2 else if m = 3 then r.s3 else
      if m = 4 then r.s4 else if m = 5 then r.s5 else 0 := by
  unfold getS
  split <;> simp_all

/-- The fields a scout step reads and writes. -/
def TC.PE (a b : Reg) : Prop :=
  a.stage = b.stage ∧ a.wph = b.wph ∧ a.fs = b.fs ∧ a.lc = b.lc ∧ a.slen = b.slen ∧
  a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.s3 = b.s3 ∧ a.s4 = b.s4 ∧ a.s5 = b.s5 ∧ a.rk = b.rk ∧
  a.rLab = b.rLab ∧ a.rQA = b.rQA ∧ a.rQM = b.rQM

theorem TC.ws_walkPE (deg : ℕ) (revN : ℕ → ℕ) (l ρ : ℕ) (a b : Reg) (os : List View)
    (h : TC.PE a b) :
    TC.PE (walk deg revN ⟨l, ρ, a⟩ os).reg (walk deg revN ⟨l, ρ, b⟩ os).reg ∧
    (walk deg revN ⟨l, ρ, a⟩ os).move = (walk deg revN ⟨l, ρ, b⟩ os).move := by
  cases a
  cases b
  simp only [TC.PE] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  dsimp only [walk]
  repeat' (first | split_ifs | split)
  all_goals simp [TC.PE, push, top, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]

/-- A measure of the steps left in the walk out. -/
def TC.wsMu (r : Reg) : ℕ :=
  if r.stage = 2 then
    (if r.wph = 1 then 6 else if r.wph = 2 then (if r.fs = 1 then 4 else 2)
      else if r.wph = 3 then (if r.fs = 1 then 3 else 1) else 0)
  else 0

theorem TC.ws_mu_le (r : Reg) : TC.wsMu r ≤ 6 := by
  unfold TC.wsMu
  split_ifs <;> omega

theorem TC.ws_walk_mu (deg : ℕ) (revN : ℕ → ℕ) (l ρ : ℕ) (r : Reg) (os : List View)
    (hs : r.stage = 2) :
    TC.wsMu (walk deg revN ⟨l, ρ, r⟩ os).reg < TC.wsMu r ∨
    (TC.wsMu r = 0 ∧ walk deg revN ⟨l, ρ, r⟩ os = ⟨ρ, r, none⟩) ∨ r.wph = 4 := by
  rcases (by omega : r.wph = 1 ∨ r.wph = 2 ∨ r.wph = 3 ∨ r.wph = 4 ∨
      (r.wph ≠ 1 ∧ r.wph ≠ 2 ∧ r.wph ≠ 3 ∧ r.wph ≠ 4)) with hw | hw | hw | hw | hw
  rotate_left 3
  · exact Or.inr (Or.inr hw)
  · right; left
    refine ⟨by unfold TC.wsMu; simp [hs, hw.1, hw.2.1, hw.2.2.1], ?_⟩
    dsimp only [walk]
    split <;> simp_all
  all_goals left
  all_goals dsimp only [walk]
  all_goals simp only [hw]
  all_goals (repeat' (first | split_ifs | split))
  all_goals simp_all [TC.wsMu, push, top, TC.ws_setS]

theorem TC.ws_stab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) : ∀ f x r, TC.wsMu r ≤ f →
      TC.swalk R T H (f + 1) x r = TC.swalk R T H f x r
  | 0, x, r, hm => by
    show (if r.stage = 2 ∧ r.wph ≠ 4 then _ else r) = r
    split_ifs with hc
    · rcases TC.ws_walk_mu (R.G.degree x) (sh_revOf (R.G.rev x)) 0 2 r (TC.setAt R T H x) hc.1
        with e | ⟨-, e⟩ | e
      · omega
      · rw [e]; rfl
      · exact absurd e hc.2
    · rfl
  | f + 1, x, r, hm => by
    show (if r.stage = 2 ∧ r.wph ≠ 4 then _ else r) = (if r.stage = 2 ∧ r.wph ≠ 4 then _ else r)
    split_ifs with hc
    · apply TC.ws_stab R T H f
      rcases TC.ws_walk_mu (R.G.degree x) (sh_revOf (R.G.rev x)) 0 2 r (TC.setAt R T H x) hc.1
        with e | ⟨e0, e⟩ | e
      · omega
      · rw [e]; simp only []; omega
      · exact absurd e hc.2
    · rfl

theorem TC.ws_swalkPE {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) : ∀ f x a b, TC.PE a b →
      TC.PE (TC.swalk R T H f x a) (TC.swalk R T H f x b)
  | 0, _, _, _, h => h
  | f + 1, x, a, b, h => by
    have e1 := h.1
    have e2 := h.2.1
    obtain ⟨hP, hm⟩ := TC.ws_walkPE (R.G.degree x) (sh_revOf (R.G.rev x)) 0 2 a b
      (TC.setAt R T H x) h
    show TC.PE (if a.stage = 2 ∧ a.wph ≠ 4 then _ else a) (if b.stage = 2 ∧ b.wph ≠ 4 then _ else b)
    rw [e1, e2]
    split_ifs
    · rw [hm]
      exact TC.ws_swalkPE R T H f _ _ _ hP
    · exact h

/-- The first step of a scout leaving with `wph = 1`, `slen = 1`: the walk resolves like the
reference record of `WalkOk`. -/
theorem TC.ws_start {V : Type} (deg : V → ℕ) (rv : V → ℕ → ℕ) (mv : V → ℕ → V)
    (O : V → Option ℕ) (x : V) (r : Reg) (hs : r.stage = 2) (hw : r.wph = 1) (hsl : r.slen = 1)
    (ms : List View) :
    resolve ms ⟨0, 2, TC.wkPW deg rv mv O 14 x r⟩ =
      resolve ms ⟨0, 2, TC.wkPW deg rv mv O 14 x ({ stage := 2, wph := 1, slen := 1 } : Reg)⟩ := by
  rw [TC.wk_res, TC.wk_res]
  cases hx : O x with
  | some l =>
    simp [TC.wkPW_succ, walk, TC.wkL, top, TC.wkMv, hx, hs, hw, hsl, TC.ws_getS]
  | none =>
    by_cases d0 : 1 ≤ deg x
    swap
    · simp [TC.wkPW_succ, walk, TC.wkL, top, TC.wkMv, hx, d0, hs, hw, hsl, TC.ws_getS]
    cases hy : O (mv x 0) with
    | some l =>
      simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, d0, hs, hw, hsl,
        TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
    | none =>
      by_cases lc : rv x 0 = 0
      · by_cases d1 : 2 ≤ deg (mv x 0)
        swap
        · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, d0, d1, lc, hs, hw,
            hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
        cases hy' : O (mv (mv x 0) 1) with
        | some l =>
          simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', d0, d1, lc, hs,
            hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
        | none =>
          by_cases d2 : 1 ≤ deg (mv (mv x 0) 1)
          swap
          · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', d0, d1, d2, lc,
              hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
          cases hw' : O (mv (mv (mv x 0) 1) 0) with
          | some l =>
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', hw', d0, d1,
              d2, lc, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
          | none =>
            by_cases lc2 : rv (mv (mv x 0) 1) 0 = 0
            swap
            · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', hw', d0, d1,
                d2, lc, lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
            by_cases d3 : 2 ≤ deg (mv (mv (mv x 0) 1) 0)
            swap
            · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', hw', d0, d1,
                d2, d3, lc, lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
            cases hz : O (mv (mv (mv (mv x 0) 1) 0) 1) with
            | some l =>
              simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', hw', hz, d0,
                d1, d2, d3, lc, lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
            | none =>
              simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hy', hw', hz, d0,
                d1, d2, d3, lc, lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
      · by_cases d2 : 1 ≤ deg (mv x 0)
        swap
        · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, d0, d2, lc, hs, hw,
            hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
        cases hw' : O (mv (mv x 0) 0) with
        | some l =>
          simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hw', d0, d2, lc, hs,
            hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
        | none =>
          by_cases lc2 : rv (mv x 0) 0 = 0
          swap
          · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hw', d0, d2, lc,
              lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
          by_cases d3 : 2 ≤ deg (mv (mv x 0) 0)
          swap
          · simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hw', d0, d2, d3, lc,
              lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
          cases hz : O (mv (mv (mv x 0) 0) 1) with
          | some l =>
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hw', hz, d0, d2, d3,
              lc, lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]
          | none =>
            simp [TC.wkPW_succ, walk, TC.wkL, top, push, TC.wkMv, b2n, hx, hy, hw', hz, d0, d2, d3,
              lc, lc2, hs, hw, hsl, TC.ws_getS, TC.ws_setS, TC.ws_setS_s]

/-- The scout fields of a register are at most `B`. -/
def TC.PB (B : ℕ) (r : Reg) : Prop :=
  r.stage ≤ B ∧ r.wph ≤ B ∧ r.fs ≤ B ∧ r.lc ≤ B ∧ r.slen ≤ B ∧ r.s1 ≤ B ∧ r.s2 ≤ B ∧ r.s3 ≤ B ∧
  r.s4 ≤ B ∧ r.s5 ≤ B ∧ r.rk ≤ B ∧ r.rLab ≤ B ∧ r.rQA ≤ B ∧ r.rQM ≤ B

theorem TC.pb_of (B : ℕ) (r : Reg) (hb : ∀ x ∈ r.toList, x ≤ B) : TC.PB B r :=
  ⟨hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]),
    hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]),
    hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]),
    hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList]),
    hb _ (by simp [Reg.toList]), hb _ (by simp [Reg.toList])⟩

theorem TC.pb_top {B : ℕ} {r : Reg} (h : TC.PB B r) : top r ≤ B := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, h9, h10, -⟩ := h
  unfold top
  rw [TC.ws_getS]
  split_ifs <;> omega

theorem TC.pb_ret {B : ℕ} (ro : ℕ) {r : Reg} (h8 : 8 ≤ B) (h : TC.PB B r) :
    TC.PB B (TC.wRet ro r).reg := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  unfold TC.wRet
  split_ifs <;> simp only [TC.PB] <;> omega

theorem TC.pb_set {B : ℕ} {r : Reg} (h : TC.PB B r) (rk' rL fs' : ℕ) (h1 : rk' ≤ B) (h2 : rL ≤ B)
    (h3 : fs' ≤ B) :
    TC.PB B { r with rk := rk', rLab := rL } ∧ TC.PB B { r with fs := fs' } ∧
    TC.PB B { r with rk := rk' } ∧ TC.PB B { r with rQM := top r, fs := fs' } := by
  have ht := TC.pb_top h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  simp only [TC.PB]
  omega

theorem TC.pb_anchor {B : ℕ} {r : Reg} (h8 : 8 ≤ B) (h : TC.PB B r) (a : ℕ) (ha : a ≤ B) :
    TC.PB B (TC.wAnchor r a) := by
  have ht := TC.pb_top h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  unfold TC.wAnchor
  split_ifs <;> simp only [TC.PB] <;> omega

theorem TC.pb_push {B : ℕ} {r : Reg} (h : TC.PB B r) (q w lc : ℕ) (hq : q ≤ B) (hw : w ≤ B)
    (hlc : lc ≤ B) (hs : r.slen + 1 ≤ B) :
    TC.PB B { push r q with wph := w, lc := lc } ∧ TC.PB B { push r q with wph := w } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := TC.ws_setS r (r.slen + 1) q
  obtain ⟨f1, f2, f3, f4, f5⟩ := TC.ws_setS_s r (r.slen + 1) q
  simp only [TC.PB, push, e1, e3, e6, e7, e8, e9, f1, f2, f3, f4, f5]
  split_ifs <;> omega

theorem TC.pb_fstep {B : ℕ} (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) {r : Reg} (h8 : 8 ≤ B)
    (h : TC.PB B r) (hrv : revN 0 ≤ B) (hs : r.slen + 1 ≤ B) :
    TC.PB B (TC.wFstep deg revN ro r).reg := by
  unfold TC.wFstep
  split_ifs
  · exact (TC.pb_push h _ 2 _ hrv (by omega) (by unfold b2n; split_ifs <;> omega) hs).1
  · exact TC.pb_ret ro h8 (TC.pb_set h 4 0 0 (by omega) (by omega) (by omega)).2.2.1

theorem TC.pb_nextF {B : ℕ} (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) {r : Reg} (h8 : 8 ≤ B)
    (h : TC.PB B r) (hrv : revN 0 ≤ B) (hs : r.slen + 1 ≤ B) :
    TC.PB B (TC.wNextF deg revN ro r).reg := by
  unfold TC.wNextF
  split_ifs
  · exact TC.pb_fstep deg revN ro h8 (TC.pb_set h 0 0 2 (by omega) (by omega) (by omega)).2.2.2
      hrv hs
  · exact TC.pb_ret ro h8 (TC.pb_set h 4 0 0 (by omega) (by omega) (by omega)).2.2.1

/-- The fields of a scout step stay below the register bound. -/
theorem TC.ws_walk_pb (deg : ℕ) (revN : ℕ → ℕ) (l ρ : ℕ) (r : Reg) (os : List View) (B : ℕ)
    (hb : TC.PB B r) (hl : ∀ s ∈ os, s.lab ≤ B) (hrv : ∀ p, revN p ≤ B)
    (h8 : 8 ≤ B) (hsl : r.slen + 1 ≤ B) : TC.PB B (walk deg revN ⟨l, ρ, r⟩ os).reg := by
  have hs : ∀ s, (os.filter (fun v => v.role == 1)).head? = some s → s.lab ≤ B :=
    fun s hs => hl s (List.mem_filter.mp (List.mem_of_head? hs)).1
  rw [TC.walk_eq]
  unfold TC.walk'
  dsimp only
  split
  · split
    · rename_i s hS
      exact TC.pb_ret ρ h8 (TC.pb_set hb 1 s.lab 0 (by omega) (hs s hS) (by omega)).1
    · exact TC.pb_fstep deg revN ρ h8 (TC.pb_set hb 0 0 1 (by omega) (by omega) (by omega)).2.1
        (hrv 0) hsl
  · split
    · rename_i s hS
      exact TC.pb_ret ρ h8 (TC.pb_anchor h8 hb s.lab (hs s hS))
    · split_ifs
      · exact (TC.pb_push hb _ 3 0 (hrv 1) (by omega) (by omega) hsl).2
      · exact TC.pb_ret ρ h8 (TC.pb_set hb 4 0 0 (by omega) (by omega) (by omega)).2.2.1
      · exact TC.pb_nextF deg revN ρ h8 hb (hrv 0) hsl
  · split
    · rename_i s hS
      exact TC.pb_ret ρ h8 (TC.pb_anchor h8 hb s.lab (hs s hS))
    · exact TC.pb_nextF deg revN ρ h8 hb (hrv 0) hsl
  · exact TC.pb_ret ρ h8 hb
  · exact hb

theorem TC.wq_exec (me : View) : (execute me).reg.stage = 0 ∨ (execute me).reg = me.r := by
  dsimp only [execute]
  split_ifs <;> simp [clearScout, clearDec, homeOnly]

theorem TC.wq_setS (r : Reg) (i q : ℕ) : (setS r i q).fLab = r.fLab ∧ (setS r i q).aPort = r.aPort ∧
    (setS r i q).loop0 = r.loop0 ∧ (setS r i q).par = r.par ∧ (setS r i q).pPort = r.pPort ∧
    (setS r i q).job = r.job ∧ (setS r i q).head = r.head ∧ (setS r i q).mode = r.mode ∧
    (setS r i q).kk = r.kk ∧ (setS r i q).stage = r.stage ∧ (setS r i q).rk = r.rk ∧
    (setS r i q).rLab = r.rLab ∧ (setS r i q).rQA = r.rQA ∧ (setS r i q).rQM = r.rQM ∧
    (setS r i q).gsz = r.gsz ∧ (setS r i q).jport = r.jport ∧ (setS r i q).wph = r.wph ∧
    (setS r i q).slen = r.slen := by
  unfold setS
  split <;> simp

/-- The fields a scout step keeps. -/
theorem TC.wq_walk_fields (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role ∧
    (walk deg revN me os).reg.fLab = me.r.fLab ∧ (walk deg revN me os).reg.aPort = me.r.aPort ∧
    (walk deg revN me os).reg.loop0 = me.r.loop0 ∧ (walk deg revN me os).reg.par = me.r.par ∧
    (walk deg revN me os).reg.pPort = me.r.pPort ∧ (walk deg revN me os).reg.job = me.r.job ∧
    (walk deg revN me os).reg.head = me.r.head ∧ (walk deg revN me os).reg.mode = me.r.mode ∧
    (walk deg revN me os).reg.kk = me.r.kk := by
  dsimp only [walk]
  repeat' split
  all_goals simp_all [push, top, TC.wq_setS]

/-- A member step outside stage `DEC` that takes no DFS decision keeps the role and the owner fields;
in stage `RET` it keeps everything. -/
theorem TC.wq_quiet_member (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h4 : me.r.stage ≠ 4)
    (hc : me.r.stage = 3 → me.r.mode = 0 →
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length ≠ me.r.gsz) :
    (stepMember deg revN me os).role = me.role ∧
    (stepMember deg revN me os).reg.fLab = me.r.fLab ∧
    (stepMember deg revN me os).reg.aPort = me.r.aPort ∧
    (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∧
    (stepMember deg revN me os).reg.par = me.r.par ∧
    (stepMember deg revN me os).reg.pPort = me.r.pPort ∧
    (me.r.stage = 3 → stepMember deg revN me os = ⟨me.role, me.r, none⟩) := by
  by_cases h2 : me.r.stage = 2
  · have e : stepMember deg revN me os = walk deg revN me os := by simp [stepMember, h2]
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := TC.wq_walk_fields deg revN me os
    rw [e]
    exact ⟨a1, a2, a3, a4, a5, a6, by omega⟩
  by_cases h3 : me.r.stage = 3
  · by_cases hm : me.r.mode = 0
    · have e : stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
        cases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with
        | none => exact TC.rm_cls3n deg revN me os h3 hm hf
        | some o =>
          rcases TC.rm_cls3 deg revN me os h3 hm o hf with e | ⟨hl, -⟩ | ⟨hl, -⟩
          · exact e
          · exact absurd hl (hc h3 hm)
          · exact absurd hl (hc h3 hm)
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · have e : stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
        have h2f : (me.r.stage == 2) = false := by simp [h2]
        have hmf : (me.r.mode == 0) = false := by simp [hm]
        unfold stepMember
        simp only [h2f, hmf, Bool.false_eq_true, ↓reduceIte]
        repeat' split
        all_goals simp_all
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have h2f : (me.r.stage == 2) = false := by simp [h2]
    unfold stepMember
    simp only [h2f, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals simp_all [clearScout, push, TC.wq_setS, withDec]

theorem TC.wq_probeOrder (deg : ℕ) (revN : ℕ → ℕ) (r r' : Reg) (h1 : r'.loop0 = r.loop0)
    (h2 : r'.par = r.par) (h3 : r'.pPort = r.pPort) :
    probeOrder deg revN r' = probeOrder deg revN r := by
  simp only [probeOrder, h1, h2, h3]

theorem TC.wq_resolve_v (ms : List View) (v w : View) (h1 : v.r.rk = w.r.rk)
    (h2 : v.r.rLab = w.r.rLab) (h3 : v.r.rQA = w.r.rQA) (h4 : v.r.rQM = w.r.rQM) :
    resolve ms v = resolve ms w := by
  unfold resolve
  rw [h1, h2, h3, h4]

/-- What `resolve` reads of the members: label, role, and the anchor record of a helper. -/
def TC.wqP (v : View) : View :=
  ⟨v.lab, v.role, { fLab := TC.if3 v.role v.r.fLab, aPort := TC.if3 v.role v.r.aPort }⟩

theorem TC.wq_resolve_P (ms : List View) (v : View) :
    resolve (ms.map TC.wqP) v = resolve ms v := by
  have hf : (ms.map TC.wqP).filter (fun h => h.role == 3) =
      (ms.filter (fun h => h.role == 3)).map TC.wqP := by
    rw [List.filter_map]; rfl
  have hr : ∀ a q, findRec ((ms.filter (fun h => h.role == 3)).map TC.wqP) a q =
      findRec (ms.filter (fun h => h.role == 3)) a q := by
    intro a q
    unfold findRec
    rw [List.find?_map, Option.map_map]
    have : ∀ h ∈ ms.filter (fun h => h.role == 3),
        ((fun h : View => h.r.fLab == a + 2 && h.r.aPort == q) ∘ TC.wqP) h =
          (fun h : View => h.r.fLab == a + 2 && h.r.aPort == q) h := by
      intro h hh
      have h3 : h.role = 3 := by simpa using (List.mem_filter.mp hh).2
      simp [TC.wqP, TC.if3, h3]
    rw [List.find?_congr this]
    rfl
  unfold resolve
  simp only [hf, hr]

/-- Fields a step keeps survive the clamp of `finish`. -/
theorem TC.wq_finK {D kk : ℕ} (r0 r : Reg) (hb : ∀ x ∈ r0.toList, x ≤ kk + D + 8) :
    (r.fLab = r0.fLab → (finish D kk r).fLab = r0.fLab) ∧
    (r.aPort = r0.aPort → (finish D kk r).aPort = r0.aPort) ∧
    (r.loop0 = r0.loop0 → (finish D kk r).loop0 = r0.loop0) ∧
    (r.par = r0.par → (finish D kk r).par = r0.par) ∧
    (r.pPort = r0.pPort → (finish D kk r).pPort = r0.pPort) ∧
    (r.job = r0.job → (finish D kk r).job = r0.job) ∧
    (r.rk = r0.rk → (finish D kk r).rk = r0.rk) ∧
    (r.rLab = r0.rLab → (finish D kk r).rLab = r0.rLab) ∧
    (r.rQA = r0.rQA → (finish D kk r).rQA = r0.rQA) ∧
    (r.rQM = r0.rQM → (finish D kk r).rQM = r0.rQM) ∧
    (r.head = r0.head → (finish D kk r).head = r0.head) ∧
    (r.mode = r0.mode → (finish D kk r).mode = r0.mode) := by
  obtain ⟨bj, bk, bL, bA, bM, bF, bP, -, b0, -, -, bpar, bpP, -, -, -, bh, -, bm⟩ := TC.rm_le r0 _ hb
  obtain ⟨-, fm, fh, -, -, fj, fk, fL, fA, fM, fF, fP, -, f0, -, fpar, fpP, -⟩ := TC.rm_fin D kk r
  exact ⟨fun e => by rw [fF, e]; exact min_eq_left bF, fun e => by rw [fP, e]; exact min_eq_left bP,
    fun e => by rw [f0, e]; exact min_eq_left b0, fun e => by rw [fpar, e]; exact min_eq_left bpar,
    fun e => by rw [fpP, e]; exact min_eq_left bpP, fun e => by rw [fj, e]; exact min_eq_left bj,
    fun e => by rw [fk, e]; exact min_eq_left bk, fun e => by rw [fL, e]; exact min_eq_left bL,
    fun e => by rw [fA, e]; exact min_eq_left bA, fun e => by rw [fM, e]; exact min_eq_left bM,
    fun e => by rw [fh, e]; exact min_eq_left bh, fun e => by rw [fm, e]; exact min_eq_left bm⟩

/-- **A quiet round**: roles are kept, owners (settled agents and helpers) keep their anchor and
probe-order fields, settled agents stay where they are. -/
def TC.WqQ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ j, (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧
    (((R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 3) →
      (decode (R.lt (t + 1) j).reg).fLab = (decode (R.lt t j).reg).fLab ∧
      (decode (R.lt (t + 1) j).reg).aPort = (decode (R.lt t j).reg).aPort ∧
      (decode (R.lt (t + 1) j).reg).loop0 = (decode (R.lt t j).reg).loop0 ∧
      (decode (R.lt (t + 1) j).reg).par = (decode (R.lt t j).reg).par ∧
      (decode (R.lt (t + 1) j).reg).pPort = (decode (R.lt t j).reg).pPort) ∧
    ((R.lt t j).mem.data.val = 1 → R.pos (t + 1) j = R.pos t j)

/-- A settled agent that is not acknowledging keeps everything (one round). -/
theorem TC.wq_settled_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (j : Fin k)
    (h1 : (R.lt t j).mem.data.val = 1)
    (hno : (decode (R.lt (t + 1) j).reg).tick = (decode (R.lt t j).reg).tick ∨
      ∀ a, IsMember R t a → R.pos t a = R.pos t j → (decode (R.lt t a).reg).stage = 4 →
      (decode (R.lt t a).reg).mode = 0 → (decode (R.lt t a).reg).head = R.lab j →
      (decode (R.lt t j).reg).tick ≠ (decode (R.lt t a).reg).dtgt → False) :
    (R.lt (t + 1) j).mem.data.val = 1 ∧ decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg ∧
      R.pos (t + 1) j = R.pos t j := by
  by_cases ha : j ∈ R.act t
  · obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t j ha (h.basic.1 j) (h.basic.2.1 j)
    have hr1 : (viewOf (R.lt t j)).role = 1 := h1
    rw [TC.rm_step_set _ _ _ _ hr1] at hout
    rcases TC.rm_settled (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
        (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) with e | ⟨-, htk, -, g0, hg, hm, hm0, hh, h4, hne⟩
    · rw [hout] at e
      subst e
      have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic j
      refine ⟨hrol, ?_, ?_⟩
      · rw [hdec]; exact TC.tk_fin_self (h.basic.1 j) hsc
      · rw [hpos]; rfl
    · exfalso
      rcases hno with hno | hno
      · rw [hout] at htk
        exact TC.rm_tick_flip _ _ _ hdec htk hno
      obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t j g0 hg
      exact hno a ((TC.isMem_viewOf _).mp hm) hpa h4 hm0 (by have e := hh; rw [TC.rm_lab] at e; exact e) hne
  · obtain ⟨hp, hl⟩ := R.hidle t j ha
    exact ⟨by rw [hl]; exact h1, by rw [hl], hp⟩

/-- **Quiet round, scout case**: with no member in stage `DEC` and some member outside stages
`RET`/`DEC`, no group takes a decision and nobody acknowledges. -/
theorem TC.wq_qB {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4)
    (hS : ∃ s, IsMember R t s ∧ (decode (R.lt t s).reg).stage ≠ 3 ∧
      (decode (R.lt t s).reg).stage ≠ 4) :
    TC.WqQ R t ∧ ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 3 →
      decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg := by
  classical
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  -- a member step under the scout case
  have mem : ∀ j, IsMember R t j → (R.lt (t + 1) j).mem.data.val = (R.lt t j).mem.data.val ∧
      ((R.lt t j).mem.data.val = 3 →
        (decode (R.lt (t + 1) j).reg).fLab = (decode (R.lt t j).reg).fLab ∧
        (decode (R.lt (t + 1) j).reg).aPort = (decode (R.lt t j).reg).aPort ∧
        (decode (R.lt (t + 1) j).reg).loop0 = (decode (R.lt t j).reg).loop0 ∧
        (decode (R.lt (t + 1) j).reg).par = (decode (R.lt t j).reg).par ∧
        (decode (R.lt (t + 1) j).reg).pPort = (decode (R.lt t j).reg).pPort) ∧
      ((decode (R.lt t j).reg).stage = 3 → decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg) := by
    intro j hj
    by_cases ha : j ∈ R.act t
    · obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t j ha (h.basic.1 j) (h.basic.2.1 j)
      have hjm : (viewOf (R.lt t j)).role = 2 ∨ (viewOf (R.lt t j)).role = 3 := hj
      rw [TC.rm_step_mem _ _ _ _ hjm] at hout
      have hc : (viewOf (R.lt t j)).r.stage = 3 → (viewOf (R.lt t j)).r.mode = 0 →
          (((viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).filter isMem).filter
            (fun v => [3, 4].contains v.r.stage)).length ≠ (viewOf (R.lt t j)).r.gsz := by
        intro h3 _ heq
        have h3' : (decode (R.lt t j).reg).stage = 3 := h3
        have hcnt := TC.rm_count R t j (Or.inl h3') hj
        have hgsz := h.group.2.2.2 (fun a ha => hB1 a ha) j hj
        obtain ⟨s, hs, hs3, hs4⟩ := hS
        have hlt : (Finset.univ.filter (fun a => R.pos t a = R.pos t j ∧ IsMember R t a ∧
            ((decode (R.lt t a).reg).stage = 3 ∨ (decode (R.lt t a).reg).stage = 4))).card <
            (Finset.univ.filter (fun a => IsMember R t a)).card := by
          apply Finset.card_lt_card
          refine ⟨fun a ha => ?_, fun hsub => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha.2.1
          · have := hsub (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            rcases this.2.2 with e | e
            · exact hs3 e
            · exact hs4 e
        have : (((viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).filter isMem).filter
            (fun v => [3, 4].contains v.r.stage)).length = (decode (R.lt t j).reg).gsz := heq
        change ((TC.msAt R t j).filter (fun v => [3, 4].contains v.r.stage)).length = _ at this
        omega
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := TC.wq_quiet_member (R.G.degree (R.pos t j))
        (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j))
        (hB1 j hj) hc
      rw [hout] at e1 e2 e3 e4 e5 e6 e7
      obtain ⟨f1, f2, f3, f4, f5, -⟩ := TC.wq_finK (D := D) (kk := k) (decode (R.lt t j).reg) out.reg
        (hsc j)
      refine ⟨hrol.trans e1, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h3 => ?_⟩
      · rw [hdec]; exact f1 e2
      · rw [hdec]; exact f2 e3
      · rw [hdec]; exact f3 e4
      · rw [hdec]; exact f4 e5
      · rw [hdec]; exact f5 e6
      · rw [hdec, e7 h3]; exact TC.tk_fin_self (h.basic.1 j) (hsc j)
    · obtain ⟨-, hl⟩ := R.hidle t j ha
      rw [hl]
      exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  refine ⟨fun j => ?_, fun j hj h3 => (mem j hj).2.2 h3⟩
  by_cases hj : IsMember R t j
  · obtain ⟨m1, m2, -⟩ := mem j hj
    refine ⟨m1, fun h13 => m2 ?_, fun h1 => ?_⟩
    · rcases h13 with e | e
      · exfalso; rcases hj with e' | e' <;> omega
      · exact e
    · exfalso; rcases hj with e' | e' <;> omega
  · have h1 : (R.lt t j).mem.data.val = 1 := by
      have := h.basic.2.1 j
      have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
      unfold IsMember at hj
      omega
    obtain ⟨k1, k2, k3⟩ := TC.wq_settled_keep R h j h1
      (Or.inr fun a ha _ h4 _ _ _ => hB1 a ha h4)
    rw [k1, k2, h1]
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => k3⟩

/-- In a quiet round `resolve` reads the same helpers. -/
theorem TC.wq_res {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hQ : TC.WqQ R t) (v : View) : resolve (TC.allMs R (t + 1)) v = resolve (TC.allMs R t) v := by
  classical
  have hset : (Finset.univ.filter (fun j => IsMember R (t + 1) j)) =
      Finset.univ.filter (fun j => IsMember R t j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold IsMember
    rw [(hQ j).1]
  have hP : ∀ j, TC.wqP (viewOf (R.lt (t + 1) j)) = TC.wqP (viewOf (R.lt t j)) := by
    intro j
    have hl : (viewOf (R.lt (t + 1) j)).lab = (viewOf (R.lt t j)).lab := by
      rw [TC.rm_lab, TC.rm_lab]
    have hr : (viewOf (R.lt (t + 1) j)).role = (viewOf (R.lt t j)).role := (hQ j).1
    have hf : TC.if3 (viewOf (R.lt (t + 1) j)).role (viewOf (R.lt (t + 1) j)).r.fLab =
        TC.if3 (viewOf (R.lt t j)).role (viewOf (R.lt t j)).r.fLab := by
      rw [hr]
      unfold TC.if3
      split_ifs with h3
      · exact ((hQ j).2.1 (Or.inr h3)).1
      · rfl
    have ha : TC.if3 (viewOf (R.lt (t + 1) j)).role (viewOf (R.lt (t + 1) j)).r.aPort =
        TC.if3 (viewOf (R.lt t j)).role (viewOf (R.lt t j)).r.aPort := by
      rw [hr]
      unfold TC.if3
      split_ifs with h3
      · exact ((hQ j).2.1 (Or.inr h3)).2.1
      · rfl
    unfold TC.wqP
    rw [hf, ha, hl, hr]
  rw [← TC.wq_resolve_P (TC.allMs R (t + 1)), ← TC.wq_resolve_P (TC.allMs R t)]
  unfold TC.allMs
  rw [hset, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left (fun j _ => hP j)

/-- In a quiet round no node becomes visited. -/
theorem TC.wq_vis {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (hQ : TC.WqQ R t) (x : Fin n) (hx : TC.Visited R (t + 1) x) : TC.Visited R t x := by
  rcases TC.wk_hs_vis_succ R t x hx with hv | ⟨j, hj1, hjp⟩
  · exact hv
  · have h1 : (R.lt t j).mem.data.val = 1 := by rw [← (hQ j).1]; exact hj1
    exact ⟨t, le_rfl, j, h1, ((hQ j).2.2 h1).symm.trans hjp⟩

theorem TC.wq_settled_stage (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h : (stepSettled deg revN me os).role ≠ 1) : (stepSettled deg revN me os).reg.stage = 4 := by
  revert h
  dsimp only [stepSettled]
  split
  · intro h; exact absurd rfl h
  · split_ifs
    · intro _; rfl
    · intro h; exact absurd rfl h
    · intro h; exact absurd rfl h

theorem TC.wq_os_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i a : Fin k) (hne : a ≠ i) (hp : R.pos t a = R.pos t i) :
    viewOf (R.lt t a) ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) := by
  apply Multiset.mem_coe.mp
  rw [TC.osOf_coe]
  unfold coLights
  rw [Multiset.map_map]
  exact Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hp⟩), rfl⟩

/-- With no designated forward member, a scout meets at its node the settled agent `setAt` names. -/
theorem TC.wq_setAt_head {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hnd : ∀ j, ¬ TC.DesigF R t j) (i : Fin k) (hi : IsMember R t i) :
    (((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1)).head?).map (·.lab) =
      (((TC.setAt R t home (R.pos t i)).filter (fun v => v.role == 1)).head?).map (·.lab) := by
  classical
  set L := (sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => v.role == 1) with hLd
  set L' := (TC.setAt R t home (R.pos t i)).filter (fun v => v.role == 1) with hLd'
  have memL : ∀ v ∈ L, ∃ a, (R.lt t a).mem.data.val = 1 ∧ R.pos t a = R.pos t i ∧
      v.lab = R.lab a := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
    obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t i v hv1
    exact ⟨a, beq_iff_eq.mp hv2, hpa, TC.rm_lab R t a⟩
  have memL' : ∀ v ∈ L', ∃ a, (R.lt t a).mem.data.val = 1 ∧ home a = R.pos t i ∧
      v.lab = R.lab a := by
    intro v hv
    obtain ⟨hv1, -⟩ := List.mem_filter.mp hv
    unfold TC.setAt at hv1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv1
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    rcases ha.2.1 with h1 | hD
    · exact ⟨a, h1, ha.2.2, rfl⟩
    · exact absurd hD (hnd a)
  by_cases hex : ∃ a, (R.lt t a).mem.data.val = 1 ∧ R.pos t a = R.pos t i
  · obtain ⟨a0, ha1, hap⟩ := hex
    have hh0 : home a0 = R.pos t i := (h.tree.1 a0 ha1).symm.trans hap
    have hne : a0 ≠ i := by
      rintro rfl
      rcases hi with e | e <;> omega
    have hL : viewOf (R.lt t a0) ∈ L := List.mem_filter.mpr
      ⟨TC.wq_os_mem R t i a0 hne hap, by show ((R.lt t a0).mem.data.val == 1) = true; simp [ha1]⟩
    have hL' : (⟨R.lab a0, 1, decode (R.lt t a0).reg⟩ : View) ∈ L' := by
      apply List.mem_filter.mpr
      refine ⟨?_, rfl⟩
      unfold TC.setAt
      apply List.mem_map.mpr
      exact ⟨a0, by rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl ha1, hh0⟩,
        rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, L.head? = some v := by
      cases hc : L.head? with
      | none => rw [List.head?_eq_none_iff] at hc; rw [hc] at hL; simp at hL
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ : ∃ v, L'.head? = some v := by
      cases hc : L'.head? with
      | none => rw [List.head?_eq_none_iff] at hc; rw [hc] at hL'; simp at hL'
      | some v => exact ⟨v, rfl⟩
    rw [hv, hv']
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨a, ha1', hpa, hla⟩ := memL v (List.mem_of_head? hv)
    obtain ⟨b, hb1, hhb, hlb⟩ := memL' v' (List.mem_of_head? hv')
    rw [hla, hlb, h.homes.1 a b (Or.inl ha1') (Or.inl hb1)
      ((h.tree.1 a ha1').symm.trans (hpa.trans hhb.symm))]
  · push Not at hex
    have e1 : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun v hv => by
      obtain ⟨a, h1, hp, -⟩ := memL v hv
      exact hex a h1 hp)
    have e2 : L' = [] := List.eq_nil_iff_forall_not_mem.mpr (fun v hv => by
      obtain ⟨a, h1, hh, -⟩ := memL' v hv
      exact hex a h1 ((h.tree.1 a h1).trans hh))
    rw [e1, e2]

theorem TC.wq_walk4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h : me.r.wph = 4) :
    (walk deg revN me os).reg.rk = me.r.rk ∧ (walk deg revN me os).reg.rLab = me.r.rLab ∧
    (walk deg revN me os).reg.rQA = me.r.rQA ∧ (walk deg revN me os).reg.rQM = me.r.rQM := by
  simp only [walk, h]
  split <;> simp

/-- What a member step does when the member stays in stage `1` or `2` with a job. -/
theorem TC.ws_cls (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : (stepMember deg revN me os).reg.stage = 1 ∨ (stepMember deg revN me os).reg.stage = 2)
    (hj : 0 < (stepMember deg revN me os).reg.job) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.r.stage = 0 ∧ ∃ o, (me :: os).find? (fun v => v.lab == me.r.head &&
        (v.role == 1 || isMem v)) = some o ∧
      (stepMember deg revN me os).reg.jport =
        (probeOrder deg revN o.r).getD ((stepMember deg revN me os).reg.job - 1) 0 ∧
      (stepMember deg revN me os).reg.job ≤ (probeOrder deg revN o.r).length) ∨
    (me.r.stage = 1 ∧ stepMember deg revN me os =
      ⟨me.role, { push me.r (revN me.r.jport) with stage := 2, wph := 1 }, some me.r.jport⟩) ∨
    (me.r.stage = 2 ∧ stepMember deg revN me os = walk deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · exact Or.inr (Or.inr (Or.inr ⟨h2, by simp [stepMember, h2]⟩))
  have h2f : (me.r.stage == 2) = false := by simp [h2]
  revert hs hj
  unfold stepMember
  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals intro hs hj
  all_goals first
    | exact Or.inl rfl
    | (exfalso; simp_all [withDec, clearScout, push, setS]; done)
    | (exfalso; rcases TC.wq_exec me with e | e <;> simp_all [push, setS, TC.js_oreg]; done)
    | (exact Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩)))
    | (exact Or.inr (Or.inl ⟨by assumption, _, by assumption, by simp, by simp; omega⟩))


theorem TC.ws_walk_keep (deg : ℕ) (revN : ℕ → ℕ) (l ρ : ℕ) (r : Reg) (os : List View)
    (hsl : r.slen ≠ 0) :
    (walk deg revN ⟨l, ρ, r⟩ os).reg.s1 = r.s1 ∧ (walk deg revN ⟨l, ρ, r⟩ os).reg.jport = r.jport := by
  dsimp only [walk]
  repeat' (first | split_ifs | split)
  all_goals simp [push, TC.ws_setS, TC.ws_setS_s, hsl]

theorem TC.ws_walk_w4 (deg : ℕ) (revN : ℕ → ℕ) (l ρ : ℕ) (r : Reg) (os : List View)
    (hw : r.wph = 4) (hs : (walk deg revN ⟨l, ρ, r⟩ os).reg.stage = 2) :
    (walk deg revN ⟨l, ρ, r⟩ os).reg.wph = 4 := by
  revert hs
  dsimp only [walk]
  simp only [hw]
  split_ifs <;> simp

theorem TC.ws_fin_pe {D k : ℕ} (w : Reg) (hb : TC.PB (k + D + 8) w) : TC.PE w (finish D k w) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hb
  obtain ⟨f1, -, -, -, -, -, -, -, -, -, -, -, -, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23,
    f24, f25, f26, -⟩ := TC.js_fin D k w
  simp only [TC.PE, f1, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26]
  omega

theorem TC.ws_pe_res (ms : List View) (a b : Reg) (h : TC.PE a b) :
    resolve ms ⟨0, 2, a⟩ = resolve ms ⟨0, 2, b⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e11, e12, e13, e14⟩ := h
  exact TC.wq_resolve_v ms _ _ e11 e12 e13 e14

theorem TC.ws_pc_res {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) (a b : Reg) (x : Fin n)
    (he : resolve (TC.allMs R T) ⟨0, 2, b⟩ = resolve (TC.allMs R T) ⟨0, 2, a⟩)
    (hP : TC.PConcl R T H a x) : TC.PConcl R T H b x :=
  ⟨fun hn => hP.1 (by rw [← he]; exact hn), fun l hl => hP.2 l (by rw [← he]; exact hl)⟩

/-- In a scout round nobody is designated, at `t` or at `t + 1`. -/
theorem TC.ws_noDesig {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4)
    (i : Fin k) (hi : IsMember R t i) (h3 : (decode (R.lt t i).reg).stage ≠ 3)
    (h4 : (decode (R.lt t i).reg).stage ≠ 4) :
    (∀ j, ¬ TC.DesigF R t j) ∧ (∀ j, ¬ TC.DesigF R (t + 1) j) := by
  refine ⟨fun j hj => hB1 j hj.1 hj.2.1, fun j hj => ?_⟩
  have hT : TC.TreeAg R (t + 1) j := Or.inr (Or.inr hj)
  by_cases hT0 : TC.TreeAg R t j
  · obtain ⟨hD, -⟩ := (TC.tree_keep R hroot hinit ht h j hT0).2.2.2.2.2.2.2 hj
    exact hB1 j hD.1 hD.2.1
  · obtain ⟨-, -, -, -, hall, -⟩ := TC.wk_hs_fresh R hroot hinit ht h j hT hT0
    rcases (hall i hi).2.1 with e | e
    · exact h3 e
    · exact h4 e

open Classical in
theorem TC.ws_setAt_hd {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ)
    (H : Fin k → Fin n) (y : Fin n) :
    (((TC.setAt R T H y).filter (fun v => v.role == 1)).head?).map (·.lab) =
      ((Finset.univ.filter (fun j => ((R.lt T j).mem.data.val = 1 ∨ TC.DesigF R T j) ∧
        H j = y)).toList.head?).map R.lab := by
  unfold TC.setAt
  rw [List.filter_eq_self.mpr (fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; rfl)]
  rw [List.head?_map, Option.map_map]
  rfl

open Classical in
/-- In a scout round every node keeps its first settled label. -/
theorem TC.ws_hocc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hQ : TC.WqQ R t)
    (hnd : ∀ j, ¬ TC.DesigF R t j) (hnd' : ∀ j, ¬ TC.DesigF R (t + 1) j) (y : Fin n) :
    (((TC.setAt R (t + 1) (TC.nextHome R (t + 1) home) y).filter (fun v => v.role == 1)).head?).map
        (·.lab) = (((TC.setAt R t home y).filter (fun v => v.role == 1)).head?).map (·.lab) := by
  rw [TC.ws_setAt_hd, TC.ws_setAt_hd]
  have e : (Finset.univ.filter (fun j => ((R.lt (t + 1) j).mem.data.val = 1 ∨ TC.DesigF R (t + 1) j) ∧
      TC.nextHome R (t + 1) home j = y)) =
      Finset.univ.filter (fun j => ((R.lt t j).mem.data.val = 1 ∨ TC.DesigF R t j) ∧ home j = y) := by
    apply Finset.filter_congr
    intro j _
    rw [(hQ j).1]
    constructor
    · rintro ⟨h1 | hD, hj⟩
      · refine ⟨Or.inl h1, ?_⟩
        have hn : TC.nextHome R (t + 1) home j = R.pos (t + 1) j := by
          unfold TC.nextHome; rw [ite_eq_left (by rw [(hQ j).1]; exact h1)]
        rw [← hj, hn, (hQ j).2.2 h1, h.tree.1 j h1]
      · exact absurd hD (hnd' j)
    · rintro ⟨h1 | hD, hj⟩
      · refine ⟨Or.inl h1, ?_⟩
        have hn : TC.nextHome R (t + 1) home j = R.pos (t + 1) j := by
          unfold TC.nextHome; rw [ite_eq_left (by rw [(hQ j).1]; exact h1)]
        rw [← hj, hn, (hQ j).2.2 h1, h.tree.1 j h1]
      · exact absurd hD (hnd j)
  rw [e]

/-- **Transfer of a probe conclusion across a scout round.** -/
theorem TC.ws_xfer {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hQ : TC.WqQ R t)
    (hnd : ∀ j, ¬ TC.DesigF R t j) (hnd' : ∀ j, ¬ TC.DesigF R (t + 1) j) (A : Reg) (x : Fin n)
    (hP : TC.PConcl R t home A x) : TC.PConcl R (t + 1) (TC.nextHome R (t + 1) home) A x :=
  TC.wk_pconcl_transfer R A x (TC.wq_res R hQ _) (fun hv => Or.inl (TC.wq_vis R hQ x hv))
    (fun j hj _ => absurd hj (hnd' j))
    (fun a ha hax => by
      rcases ha with ha | hD
      · have hT : TC.TreeAg R t a := by
          rcases ha with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        refine ⟨Or.inl (by rw [(hQ a).1]; exact ha), ?_⟩
        rw [(TC.tree_keep R hroot hinit ht h a hT).2.2.2.2.2.2.1, hax]
      · exact absurd hD (hnd a)) hP

/-- The owner of a scout keeps its home and probe order across a scout round. -/
theorem TC.ws_order {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hQ : TC.WqQ R t)
    (o : Fin k) (hoT : TC.TreeAg R t o)
    (hro : (R.lt t o).mem.data.val = 1 ∨ (R.lt t o).mem.data.val = 3) :
    TC.nextHome R (t + 1) home o = home o ∧
    probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
        (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o))) (decode (R.lt (t + 1) o).reg) =
      probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o))) (decode (R.lt t o).reg) := by
  have e := (TC.tree_keep R hroot hinit ht h o hoT).2.2.2.2.2.2.1
  obtain ⟨-, -, e0, e1, e2⟩ := (hQ o).2.1 hro
  exact ⟨e, by rw [e, TC.wq_probeOrder _ _ _ _ e0 e1 e2]⟩

theorem TC.ws_rev_le {D : ℕ} (rv : Fin D → Fin D) (p B : ℕ) (hB : D ≤ B) : sh_revOf rv p ≤ B := by
  unfold sh_revOf
  split
  · have := (rv ⟨p, ‹_›⟩).isLt; omega
  · omega

/-- The common facts of a carried scout (stage `1` or `2` at `t`). -/
theorem TC.ws_carry {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hi : IsMember R t i) (hm : (decode (R.lt t i).reg).mode = 0)
    (hs : (decode (R.lt t i).reg).stage = 1 ∨ (decode (R.lt t i).reg).stage = 2)
    (hlo : R.lab o = (decode (R.lt t i).reg).head) :
    TC.WqQ R t ∧ (∀ j, ¬ TC.DesigF R t j) ∧ (∀ j, ¬ TC.DesigF R (t + 1) j) ∧
    TC.nextHome R (t + 1) home o = home o ∧
    probeOrder (R.G.degree (TC.nextHome R (t + 1) home o))
        (sh_revOf (R.G.rev (TC.nextHome R (t + 1) home o))) (decode (R.lt (t + 1) o).reg) =
      probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o))) (decode (R.lt t o).reg) ∧
    home o = TC.baseOf R t i := by
  have hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 := fun j hj hj4 =>
    TC.js_no4 R h i hi (by omega) (by omega) (by omega) j hj hj4
  have hQ := (TC.wq_qB R h hB1 ⟨i, hi, by omega, by omega⟩).1
  obtain ⟨hnd, hnd'⟩ := TC.ws_noDesig R hroot hinit ht h hB1 i hi (by omega) (by omega)
  obtain ⟨o', hlo', hoT, hho⟩ := h.mode.1 i hi hm
  obtain rfl : o' = o := R.hlab (hlo'.trans hlo.symm)
  have hro := h.mode.2.1 i hi hm (by omega) o' hlo'
  obtain ⟨e1, e2⟩ := TC.ws_order R hroot hinit ht h hQ o' hoT hro
  exact ⟨hQ, hnd, hnd', e1, e2, hho⟩

theorem TC.ws_p1f (r : Reg) (x : ℕ) :
    ({ push r x with stage := 2, wph := 1 } : Reg).stage = 2 ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).wph = 1 ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).mode = r.mode ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).job = r.job ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).head = r.head ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).jport = r.jport ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).slen = r.slen + 1 ∧
    ({ push r x with stage := 2, wph := 1 } : Reg).s1 = (if r.slen + 1 = 1 then x else r.s1) := by
  unfold push setS
  split <;> simp_all

/-- The part-(S) conclusion for a member `i` with job owner `o` at round `T`, homes `H`. -/
def TC.WsG {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (T : ℕ) (H : Fin k → Fin n)
    (i o : Fin k) : Prop :=
    (decode (R.lt T i).reg).jport = (probeOrder (R.G.degree (H o))
        (sh_revOf (R.G.rev (H o))) (decode (R.lt T o).reg)).getD
        ((decode (R.lt T i).reg).job - 1) 0 ∧
    ((decode (R.lt T i).reg).stage = 2 →
      getS (decode (R.lt T i).reg) 1 = sh_revOf (R.G.rev (H o))
        (decode (R.lt T i).reg).jport ∧
      ((decode (R.lt T i).reg).wph ≠ 4 → TC.PConcl R T H
        (TC.swalk R T H 14 (R.pos T i)
          (decode (R.lt T i).reg))
        (TC.mvP R.G (H o) (decode (R.lt T i).reg).jport)) ∧
      ((decode (R.lt T i).reg).wph = 4 → TC.PConcl R T H
        (decode (R.lt T i).reg)
        (TC.mvP R.G (H o) (decode (R.lt T i).reg).jport)))

/-- **Part (S) of `WalkOk` after one round.** -/
theorem TC.ws_S {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ i o, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode = 0 →
    ((decode (R.lt (t + 1) i).reg).stage = 1 ∨ (decode (R.lt (t + 1) i).reg).stage = 2) →
    0 < (decode (R.lt (t + 1) i).reg).job → R.lab o = (decode (R.lt (t + 1) i).reg).head →
    TC.WsG R (t + 1) (TC.nextHome R (t + 1) home) i o := by
  classical
  intro i o hi' hm' hst' hjob' hlo'
  have hsc : ∀ c, ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := TC.rm_bd R h.basic
  have hB8 : 8 ≤ k + D + 8 := by omega
  have hDB : D ≤ k + D + 8 := by omega
  obtain ⟨out, hout, hreg, hrol, hpos⟩ := TC.rm_act R h.basic i
  have hos : out.reg.stage = 1 ∨ out.reg.stage = 2 := by rw [hreg, (TC.js_fin D k _).1] at hst'; omega
  have hom : out.reg.mode = 0 := by rw [hreg, (TC.js_fin D k _).2.1] at hm'; omega
  have hoj : 0 < out.reg.job := by rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1] at hjob'; omega
  -- the agent was a member at `t`
  have hi : IsMember R t i := by
    rcases hout with rfl | hc
    · unfold IsMember at hi' ⊢; rw [hrol] at hi'; exact hi'
    · by_contra hn
      have h1 : (viewOf (R.lt t i)).role = 1 := by
        have := h.basic.2.1 i
        have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
        unfold IsMember at hn
        show (R.lt t i).mem.data.val = 1
        omega
      rw [TC.rm_step_set _ _ _ _ h1] at hc
      by_cases hro : (stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))).role = 1
      · rw [hc, hro] at hrol; unfold IsMember at hi'; omega
      · have := TC.wq_settled_stage _ _ _ _ hro
        rw [← hc] at this
        omega
  have hb := TC.rm_le _ _ (hsc i)
  have hjpB : (decode (R.lt t i).reg).jport ≤ k + D + 8 := hsc i _ (by simp [Reg.toList])
  have hs1B : (decode (R.lt t i).reg).s1 ≤ k + D + 8 := hsc i _ (by simp [Reg.toList])
  -- a carried scout keeps its register and its node
  have carried : decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg →
      R.pos (t + 1) i = R.pos t i → TC.WsG R (t + 1) (TC.nextHome R (t + 1) home) i o := by
    intro ek ep
    unfold TC.WsG
    rw [ek] at hm' hst' hjob' hlo' ⊢
    rw [ep]
    obtain ⟨hQ, hnd, hnd', eh, eo, -⟩ := TC.ws_carry R hroot hinit ht h i o hi hm' hst' hlo'
    obtain ⟨hjp, hs2⟩ := h.swk.2 i o hi hm' hst' hjob' hlo'
    rw [eo, eh]
    refine ⟨hjp, fun h2 => ?_⟩
    obtain ⟨g1, gA, gB⟩ := hs2 h2
    refine ⟨g1, fun hw => ?_, fun hw => TC.ws_xfer R hroot hinit ht h hQ hnd hnd' _ _ (gB hw)⟩
    rw [TC.wk_swalk_congr R t (t + 1) home (TC.nextHome R (t + 1) home)
      (TC.ws_hocc R h hQ hnd hnd')]
    exact TC.ws_xfer R hroot hinit ht h hQ hnd hnd' _ _ (gA hw)
  rcases hout with rfl | hc
  · exact carried (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) (by rw [hpos]; rfl)
  rw [TC.rm_step_mem _ _ (viewOf (R.lt t i)) _ hi] at hc
  unfold TC.WsG
  have hos' := hos
  have hoj' := hoj
  rw [hc] at hos' hoj'
  rcases TC.ws_cls _ _ _ _ hos' hoj' with e | ⟨hs0, v1, hf1, ejp, ejl⟩ | ⟨hs1, e⟩ | ⟨h2, e⟩
  · rw [e] at hc
    subst hc
    exact carried (by rw [hreg]; exact TC.tk_fin_self (h.basic.1 i) (hsc i)) (by rw [hpos]; rfl)
  · -- a fresh probe start (stage `0` to `1`)
    have hr1 : out.role ≠ 1 := by rw [← hrol]; unfold IsMember at hi'; omega
    have J := TC.js_jc (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by rw [← hc]; exact hr1) (by rw [← hc]; exact hom)
      (by rw [← hc]; omega) (by rw [← hc]; omega)
    rw [← hc] at J ejp ejl
    rcases J with ⟨-, hm0, v, hf, hcnt, hs1', hh, -, hjo⟩ | ⟨-, hS, -⟩
    swap
    · exfalso; omega
    obtain rfl : v1 = v := Option.some.inj (hf1.symm.trans hf)
    obtain ⟨o0, rfl, hpo, hlo0, hro0⟩ := TC.js_find_agent R t i _ v1 hf
    have hF : TC.FreshA R t i := ⟨hi, hs0, hm0, o0, hpo, hlo0, hro0, hcnt,
      by rw [hreg, (TC.js_fin D k _).1, hs1']; omega, by rw [hreg, (TC.js_fin D k _).2.2.2.2.1, hh]; exact min_eq_left hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1, hjo]; exact TC.js_jobOf_B R _ _ _ _⟩
    have hB1 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 := fun j hj hj4 =>
      TC.js_lfresh R h i hF j hj hj4
    have hQ := (TC.wq_qB R h hB1 ⟨i, hi, by change (decode (R.lt t i).reg).stage = 0 at hs0; omega,
      by change (decode (R.lt t i).reg).stage = 0 at hs0; omega⟩).1
    have hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.1, hh]; exact min_eq_left hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain rfl : o0 = o := R.hlab (hlo0.trans (hhd.symm.trans hlo'.symm))
    obtain ⟨o', hlo', hoT, hho⟩ := h.mode.1 i hi hm0
    obtain rfl : o' = o0 := R.hlab (hlo'.trans hlo0.symm)
    have hro : (R.lt t o').mem.data.val = 1 ∨ (R.lt t o').mem.data.val = 3 := by
      rcases hoT with e | e | hD
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd hD.2.1 (hB1 o' hD.1)
    obtain ⟨e1, e2⟩ := TC.ws_order R hroot hinit ht h hQ o' hoT hro
    have hbase : home o' = R.pos t i := by
      rw [hho]; unfold TC.baseOf; rw [ite_eq_right (by change (decode (R.lt t i).reg).stage = 0 at hs0; omega)]
    have hjB : out.reg.job ≤ k + D + 8 := by
      rw [hjo]; have := TC.js_jobOf_le (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (viewOf (R.lt t o')) ((viewOf (R.lt t i) ::
          sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)
      have := R.G.degree_le (R.pos t i); omega
    have hjpB' : out.reg.jport ≤ k + D + 8 := by
      rw [ejp]
      have := TC.sc_probeOrder_lt (deg := R.G.degree (R.pos t i)) (revN := sh_revOf (R.G.rev (R.pos t i)))
        (o := (viewOf (R.lt t o')).r) (i := out.reg.job - 1) (by omega)
      have := R.G.degree_le (R.pos t i); omega
    have ej' : (decode (R.lt (t + 1) i).reg).job = out.reg.job := by rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1]; exact min_eq_left hjB
    refine ⟨?_, fun h2' => ?_⟩
    · rw [e2, hbase, ej', hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.1, min_eq_left hjpB', ejp]
      try rfl
    · exfalso; rw [hreg, (TC.js_fin D k _).1, hs1'] at h2'; omega
  · -- a scout leaves (stage `1` to `2`)
    change (decode (R.lt t i).reg).stage = 1 at hs1
    have hoR : out.reg = { push (decode (R.lt t i).reg) (sh_revOf (R.G.rev (R.pos t i))
        (decode (R.lt t i).reg).jport) with stage := 2, wph := 1 } := by rw [hc, e]; rfl
    have hoM : out.move = some (decode (R.lt t i).reg).jport := by rw [hc, e]; rfl
    obtain ⟨sl0, -, -⟩ := h.scout.1 i hi hs1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := TC.ws_p1f (decode (R.lt t i).reg)
      (sh_revOf (R.G.rev (R.pos t i)) (decode (R.lt t i).reg).jport)
    rw [hoR] at hom hoj
    rw [g3] at hom
    rw [g4] at hoj
    have hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.1, hoR, g5]; exact min_eq_left hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hj' : (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1, hoR, g4]; exact min_eq_left hb.1
    have hjp' : (decode (R.lt (t + 1) i).reg).jport = (decode (R.lt t i).reg).jport := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, g6]; exact min_eq_left hjpB
    have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans hhd
    obtain ⟨hQ, hnd, hnd', eh, eo, hho⟩ := TC.ws_carry R hroot hinit ht h i o hi hom (Or.inl hs1) hlo
    obtain ⟨hjp, -⟩ := h.swk.2 i o hi hom (Or.inl hs1) hoj hlo
    have hbase : home o = R.pos t i := by
      rw [hho]; unfold TC.baseOf; rw [ite_eq_right (by omega)]
    refine ⟨by rw [hjp', hj', eo, hjp], fun _ => ⟨?_, fun _ => ?_, fun hw => ?_⟩⟩
    · show (decode (R.lt (t + 1) i).reg).s1 = _
      rw [hjp', eh, hbase, hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, g8, sl0, ite_eq_left rfl]
      exact min_eq_left (TC.ws_rev_le _ _ _ hDB)
    · rw [hjp', eh, hbase]
      have hx : R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).jport := by
        rw [hpos, hoM]; rfl
      rw [← hx]
      have hW := TC.walk_succ_W R hroot hinit ht h (R.pos (t + 1) i)
      refine TC.ws_pc_res R _ _ _ _ _ ?_ hW
      rw [TC.wk_bridge, TC.wk_bridge]
      refine TC.ws_start _ _ _ _ _ _ ?_ ?_ ?_ _
      · rw [hreg, (TC.js_fin D k _).1, hoR, g1]; omega
      · rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, g2]; omega
      · rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, g7, sl0]; omega
    · exfalso; rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, g2] at hw; omega
  · -- a walking scout
    change (decode (R.lt t i).reg).stage = 2 at h2
    have hvw : viewOf (R.lt t i) = ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val,
        decode (R.lt t i).reg⟩ := rfl
    rw [e, hvw] at hc
    have hoR : out.reg = (walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg := by rw [hc]
    have hoM : out.move = (walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).move := by rw [hc]
    clear hc e
    obtain ⟨-, -, wm, wh, -, -, wj, -⟩ := TC.js_walk (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val,
        decode (R.lt t i).reg⟩ (sh_osOf (coLights (R.pos t) (R.lt t) i)) h2
    have hsh := h.scout.2 i hi h2
    have hsl1 : 1 ≤ (decode (R.lt t i).reg).slen ∧ (decode (R.lt t i).reg).slen ≤ 5 := by
      rcases hsh with ⟨-, a, -⟩ | ⟨-, ⟨-, a⟩ | ⟨-, a | a⟩⟩ | ⟨-, ⟨-, a⟩ | ⟨-, a | a⟩⟩ | ⟨-, a, b⟩ <;> omega
    obtain ⟨ws1, wjp⟩ := TC.ws_walk_keep (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      ((R.lt t i).label.getD 0) (R.lt t i).mem.data.val (decode (R.lt t i).reg)
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by omega)
    rw [hoR] at hom hoj
    have hm : (decode (R.lt t i).reg).mode = 0 := by rw [← hom]; exact wm.symm
    have hjob : 0 < (decode (R.lt t i).reg).job := by rw [wj] at hoj; exact hoj
    have hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.1, hoR, wh]; exact min_eq_left hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hj' : (decode (R.lt (t + 1) i).reg).job = (decode (R.lt t i).reg).job := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.1, hoR, wj]; exact min_eq_left hb.1
    have hjp' : (decode (R.lt (t + 1) i).reg).jport = (decode (R.lt t i).reg).jport := by
      rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, wjp]; exact min_eq_left hjpB
    have hlo : R.lab o = (decode (R.lt t i).reg).head := hlo'.trans hhd
    obtain ⟨hQ, hnd, hnd', eh, eo, -⟩ := TC.ws_carry R hroot hinit ht h i o hi hm (Or.inr h2) hlo
    obtain ⟨hjp, hs2⟩ := h.swk.2 i o hi hm (Or.inr h2) hjob hlo
    obtain ⟨g1, gA, gB⟩ := hs2 h2
    refine ⟨by rw [hjp', hj', eo, hjp], fun h2' => ⟨?_, ?_⟩⟩
    · show (decode (R.lt (t + 1) i).reg).s1 = _
      rw [hjp', eh, hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, ws1, min_eq_left hs1B]
      exact g1
    rw [hjp', eh]
    by_cases hw4 : (decode (R.lt t i).reg).wph = 4
    · have hst2 : (walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩
          (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg.stage = 2 := by
        rw [hreg, (TC.js_fin D k _).1, hoR] at h2'; omega
      have hw' : (decode (R.lt (t + 1) i).reg).wph = 4 := by
        rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, TC.ws_walk_w4 _ _ _ _ _ _ hw4 hst2]
        omega
      refine ⟨fun hw => absurd hw' hw, fun _ => ?_⟩
      obtain ⟨e1, e2, e3, e4⟩ := TC.wq_walk4 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        ⟨(R.lt t i).label.getD 0, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) hw4
      refine TC.ws_pc_res R _ _ (decode (R.lt t i).reg) _ _ ?_
        (TC.ws_xfer R hroot hinit ht h hQ hnd hnd' _ _ (gB hw4))
      apply TC.wq_resolve_v
      · show (decode (R.lt (t + 1) i).reg).rk = _
        rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, e1]; exact min_eq_left hb.2.1
      · show (decode (R.lt (t + 1) i).reg).rLab = _
        rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, e2]; exact min_eq_left hb.2.2.1
      · show (decode (R.lt (t + 1) i).reg).rQA = _
        rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, e3]; exact min_eq_left hb.2.2.2.1
      · show (decode (R.lt (t + 1) i).reg).rQM = _
        rw [hreg, (TC.js_fin D k _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hoR, e4]; exact min_eq_left hb.2.2.2.2.1
    · set w0 := walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        ⟨0, 2, decode (R.lt t i).reg⟩ (TC.setAt R t home (R.pos t i)) with hw0
      have hS := TC.wk_walk_S (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        ((R.lt t i).label.getD 0) 0 (R.lt t i).mem.data.val 2 (decode (R.lt t i).reg)
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) (TC.setAt R t home (R.pos t i))
        (TC.wq_setAt_head R h hnd i hi)
      have hpos' : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D w0.move) := by
        rw [hpos, hoM, hS.2]
      have e14 : TC.swalk R t home 14 (R.pos t i) (decode (R.lt t i).reg) =
          TC.swalk R t home 13 (stepTo R.G (R.pos t i) (toAct D w0.move)) w0.reg := by
        show TC.swalk R t home (13 + 1) _ _ = _
        rw [TC.swalk, ite_eq_left ⟨h2, hw4⟩]
      have hstab := TC.ws_stab R t home 13 (stepTo R.G (R.pos t i) (toAct D w0.move)) w0.reg
        (le_trans (TC.ws_mu_le _) (by omega))
      have hlab : ∀ s ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), s.lab ≤ k + D + 8 := by
        intro s hs
        obtain ⟨a, -, -, rfl⟩ := TC.tk_os_mem R t i s hs
        rw [TC.rm_lab]
        have := R.hlabk a
        omega
      have hPB := TC.ws_walk_pb (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        ((R.lt t i).label.getD 0) (R.lt t i).mem.data.val (decode (R.lt t i).reg)
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) (k + D + 8) (TC.pb_of _ _ (hsc i)) hlab
        (fun p => TC.ws_rev_le _ _ _ hDB) hB8 (by omega)
      have hPE : TC.PE w0.reg (decode (R.lt (t + 1) i).reg) := by
        rw [hreg, hoR, hS.1]
        rw [hS.1] at hPB
        exact TC.ws_fin_pe _ hPB
      have k1 : TC.PConcl R t home (TC.swalk R t home 14
          (stepTo R.G (R.pos t i) (toAct D w0.move)) w0.reg)
          (TC.mvP R.G (home o) (decode (R.lt t i).reg).jport) := by
        rw [hstab, ← e14]; exact gA hw4
      have k2 := TC.ws_xfer R hroot hinit ht h hQ hnd hnd' _ _ k1
      have k3 := TC.ws_pc_res R _ _ _ _ _ (TC.ws_pe_res _ _ _ (TC.ws_swalkPE R t home 14 _ _ _ hPE)).symm k2
      have k4 := TC.wk_swalk_congr R t (t + 1) home (TC.nextHome R (t + 1) home)
        (TC.ws_hocc R h hQ hnd hnd') 14 (stepTo R.G (R.pos t i) (toAct D w0.move))
        (decode (R.lt (t + 1) i).reg)
      rw [← k4] at k3
      refine ⟨fun _ => by rw [hpos']; exact k3, fun hw => ?_⟩
      have k5 : TC.swalk R (t + 1) (TC.nextHome R (t + 1) home) 14
          (stepTo R.G (R.pos t i) (toAct D w0.move)) (decode (R.lt (t + 1) i).reg) =
          decode (R.lt (t + 1) i).reg := by
        show TC.swalk R (t + 1) _ (13 + 1) _ _ = _
        rw [TC.swalk, ite_eq_right (by omega)]
      rw [← k5]; exact k3

/-- **`WalkOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome`. -/
theorem TC.walk_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.WalkOk R (t + 1) (TC.nextHome R (t + 1) home) := by
  exact ⟨TC.walk_succ_W R hroot hinit ht h, TC.ws_S R hroot hinit ht h⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
