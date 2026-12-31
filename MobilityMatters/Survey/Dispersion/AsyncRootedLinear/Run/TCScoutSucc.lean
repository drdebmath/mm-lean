module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clause `OwnScout` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: I7: stack shape of scouts.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnScout` holds at round `t + 1` | `TC.scout_succ` | PROVED (from `TC.BasicOk` and `TC.OwnScout` at round `t`; the other clauses are not used) |
| (helpers) Alg. 4 walk of a scout, piece by piece (`walk` = `TC.walk'` by `rfl`) | `TC.wRet`, `TC.wAnchor`, `TC.wFstep`, `TC.wNextF`, `TC.walk'`, `TC.walk_eq`, `TC.sc_walk` | DEFINED / PROVED |
| (helpers) one step keeps the scout facts (`TC.ScIn` → `TC.ScOk`) | `TC.sc_stepMember`, `TC.sc_stepSettled`, `TC.sc_step` | PROVED |
| (helpers) the clamp of `finish` keeps the shape | `TC.sc_clamp`, `TC.sc_shape_min` | PROVED |

Proof: an idle agent keeps its light and node.  An activated agent writes `finish k (step …)`.
Stage `ARR → RDY` clears the scout fields (`clearScout`) and takes `jport` from the owner's
`probeOrder` at the agent's node, whose entries are `< degree`; the agent does not move.  A member
staying in `RDY` keeps its fields and node.  `RDY → OUT` pushes one port on the empty stack
(`slen = 1`, `fs = 0`, `wph = 1`).  On the walk (`wph` 1..4) a push adds one to `slen` with `fs`
set as in the four disjuncts, the walk back subtracts one and leaves stage `OUT` at `slen = 0`.
Every other output has stage `0`, `3` or `4`, or role `1`.  The clamp at `k + D + 8 ≥ 8` keeps all
these small fields, and can only lower `jport`.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The stack shape of a scout in stage `OUT` (the second conjunct of `TC.OwnScout`). -/
def TC.ScShape (r : Reg) : Prop :=
  (r.wph = 1 ∧ r.slen = 1 ∧ r.fs = 0) ∨
  (r.wph = 2 ∧ ((r.fs = 1 ∧ r.slen = 2) ∨ (r.fs = 2 ∧ (r.slen = 3 ∨ r.slen = 4)))) ∨
  (r.wph = 3 ∧ ((r.fs = 1 ∧ r.slen = 3) ∨ (r.fs = 2 ∧ (r.slen = 4 ∨ r.slen = 5)))) ∨
  (r.wph = 4 ∧ 1 ≤ r.slen ∧ r.slen ≤ 5)

/-- The scout facts of a member's own view at a node of degree `deg`. -/
def TC.ScIn (deg : ℕ) (me : View) : Prop :=
  (me.role = 2 ∨ me.role = 3) →
    (me.r.stage = 1 → me.r.slen = 0 ∧ me.r.fs = 0 ∧ (0 < me.r.job → me.r.jport < deg)) ∧
    (me.r.stage = 2 → TC.ScShape me.r)

/-- The scout facts of one step's output: a member in stage `RDY` stays put. -/
def TC.ScOk (deg : ℕ) (o : Out) : Prop :=
  (o.role = 2 ∨ o.role = 3) →
    (o.reg.stage = 1 → o.reg.slen = 0 ∧ o.reg.fs = 0 ∧ (0 < o.reg.job → o.reg.jport < deg) ∧
      o.move = none) ∧
    (o.reg.stage = 2 → TC.ScShape o.reg)

theorem TC.sc_setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl
theorem TC.sc_setS_slen (r : Reg) (i q : ℕ) : (setS r i q).slen = r.slen := by
  unfold setS; split <;> rfl
theorem TC.sc_setS_fs (r : Reg) (i q : ℕ) : (setS r i q).fs = r.fs := by
  unfold setS; split <;> rfl
theorem TC.sc_setS_wph (r : Reg) (i q : ℕ) : (setS r i q).wph = r.wph := by
  unfold setS; split <;> rfl

theorem TC.sc_keep (deg : ℕ) (me : View) (h : TC.ScIn deg me) :
    TC.ScOk deg ⟨me.role, me.r, none⟩ := by
  intro hr
  exact ⟨fun hs => ⟨(h hr).1 hs |>.1, (h hr).1 hs |>.2.1, (h hr).1 hs |>.2.2, rfl⟩, (h hr).2⟩

theorem TC.sc_stage_ne (deg : ℕ) (o : Out) (h1 : o.reg.stage ≠ 1) (h2 : o.reg.stage ≠ 2) :
    TC.ScOk deg o :=
  fun _ => ⟨fun hs => absurd hs h1, fun hs => absurd hs h2⟩

theorem TC.sc_role1 (deg : ℕ) (o : Out) (h : o.role = 1) : TC.ScOk deg o := by
  intro hr; omega

theorem TC.sc_withDec (deg ro : ℕ) (r : Reg) (d : Dec) (m : Option ℕ) :
    TC.ScOk deg ⟨ro, withDec r d, m⟩ :=
  TC.sc_stage_ne _ _ (by simp [withDec]) (by simp [withDec])

theorem TC.sc_exec (deg : ℕ) (me : View) (hst : me.r.stage = 4) : TC.ScOk deg (execute me) := by
  rcases sh_execute_cases me with h | h | h
  · exact TC.sc_role1 _ _ h
  · exact TC.sc_stage_ne _ _ (by omega) (by omega)
  · exact TC.sc_stage_ne _ _ (by rw [h, hst]; omega) (by rw [h, hst]; omega)

theorem TC.sc_oreg_stage (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.sc_probeOrder_lt {deg : ℕ} {revN : ℕ → ℕ} {o : Reg} {i : ℕ}
    (hi : i < (probeOrder deg revN o).length) : (probeOrder deg revN o).getD i 0 < deg := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hm := List.getElem_mem hi
  unfold probeOrder at hm
  have := (List.mem_filter.mp hm).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-! ## The walk of a scout, piece by piece -/

/-- The walk back (`ret` in `walk`). -/
def TC.wRet (ro : ℕ) (r : Reg) : Out :=
  if ({ r with slen := r.slen - 1 } : Reg).slen == 0 then
    ⟨ro, { ({ r with slen := r.slen - 1 } : Reg) with stage := 3, wph := 0 }, some (top r)⟩
  else ⟨ro, { ({ r with slen := r.slen - 1 } : Reg) with wph := 4 }, some (top r)⟩

/-- The anchor record (`anchor` in `walk`). -/
def TC.wAnchor (r : Reg) (a : ℕ) : Reg :=
  if r.fs == 1 then { r with rk := 2, rLab := a, rQA := top r }
  else { r with rk := 3, rLab := a, rQA := top r }

/-- One `f`-step (`fstep` in `walk`). -/
def TC.wFstep (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) (r : Reg) : Out :=
  if 1 ≤ deg then ⟨ro, { push r (revN 0) with wph := 2, lc := b2n (revN 0 == 0) }, some 0⟩
  else TC.wRet ro { r with rk := 4 }

/-- The next `f`-step or the walk back (`nextF` in `walk`). -/
def TC.wNextF (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) (r : Reg) : Out :=
  if r.fs == 1 then TC.wFstep deg revN ro { r with rQM := top r, fs := 2 }
  else TC.wRet ro { r with rk := 4 }

/-- `walk` with its local functions named. -/
def TC.walk' (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) : Out :=
  match me.r.wph with
  | 1 =>
    match (os.filter (fun v => v.role == 1)).head? with
    | some s => TC.wRet me.role { me.r with rk := 1, rLab := s.lab }
    | none => TC.wFstep deg revN me.role { me.r with fs := 1 }
  | 2 =>
    match (os.filter (fun v => v.role == 1)).head? with
    | some s => TC.wRet me.role (TC.wAnchor me.r s.lab)
    | none =>
      if me.r.lc == 1 then
        if 2 ≤ deg then ⟨me.role, { push me.r (revN 1) with wph := 3 }, some 1⟩
        else TC.wRet me.role { me.r with rk := 4 }
      else TC.wNextF deg revN me.role me.r
  | 3 =>
    match (os.filter (fun v => v.role == 1)).head? with
    | some s => TC.wRet me.role (TC.wAnchor me.r s.lab)
    | none => TC.wNextF deg revN me.role me.r
  | 4 => TC.wRet me.role me.r
  | _ => ⟨me.role, me.r, none⟩

theorem TC.walk_eq (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    walk deg revN me os = TC.walk' deg revN me os := rfl

theorem TC.sc_wRet (deg ro : ℕ) (r : Reg) (hst : r.stage = 2) (hs : r.slen ≤ 5) :
    TC.ScOk deg (TC.wRet ro r) := by
  unfold TC.wRet
  split_ifs with h
  · exact TC.sc_stage_ne _ _ (by simp) (by simp)
  · intro _
    refine ⟨fun h1 => by simp only at h1; omega, fun _ => ?_⟩
    simp only [beq_iff_eq] at h
    unfold TC.ScShape
    simp only [true_and]
    omega

theorem TC.sc_wAnchor (r : Reg) (a : ℕ) : (TC.wAnchor r a).stage = r.stage ∧
    (TC.wAnchor r a).slen = r.slen ∧ (TC.wAnchor r a).fs = r.fs := by
  unfold TC.wAnchor; split <;> exact ⟨rfl, rfl, rfl⟩

theorem TC.sc_push (r : Reg) (q : ℕ) : (push r q).stage = r.stage ∧
    (push r q).slen = r.slen + 1 ∧ (push r q).fs = r.fs := by
  simp [push, TC.sc_setS_stage, TC.sc_setS_fs]

theorem TC.sc_wFstep (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) (r : Reg) (hst : r.stage = 2)
    (h : (r.fs = 1 ∧ r.slen = 1) ∨ (r.fs = 2 ∧ (r.slen = 2 ∨ r.slen = 3))) :
    TC.ScOk deg (TC.wFstep deg revN ro r) := by
  unfold TC.wFstep
  split_ifs
  · obtain ⟨h1, h2, h3⟩ := TC.sc_push r (revN 0)
    intro _
    refine ⟨fun hs => by simp only at hs; omega, fun _ => ?_⟩
    unfold TC.ScShape
    simp only [true_and]
    omega
  · exact TC.sc_wRet _ _ _ hst (by (try simp); omega)

theorem TC.sc_wNextF (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) (r : Reg) (hst : r.stage = 2)
    (hs : r.slen ≤ 5) (h : r.fs = 1 → r.slen = 2 ∨ r.slen = 3) :
    TC.ScOk deg (TC.wNextF deg revN ro r) := by
  unfold TC.wNextF
  split_ifs with h1
  · simp only [beq_iff_eq] at h1
    exact TC.sc_wFstep _ _ _ _ hst (by (try simp); omega)
  · exact TC.sc_wRet _ _ _ hst (by (try simp); omega)

theorem TC.sc_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : me.r.stage = 2) (hsh : TC.ScShape me.r) : TC.ScOk deg (walk deg revN me os) := by
  unfold TC.ScShape at hsh
  rw [TC.walk_eq]
  unfold TC.walk'
  split
  · split
    · exact TC.sc_wRet _ _ _ hst (by (try simp); omega)
    · exact TC.sc_wFstep _ _ _ _ hst (by (try simp); omega)
  · split
    · obtain ⟨h1, h2, h3⟩ := TC.sc_wAnchor me.r ‹View›.lab
      exact TC.sc_wRet _ _ _ (by rw [h1]; exact hst) (by omega)
    · split_ifs
      · obtain ⟨h1, h2, h3⟩ := TC.sc_push me.r (revN 1)
        intro _
        refine ⟨fun hs => by simp only at hs; omega, fun _ => ?_⟩
        unfold TC.ScShape
        simp only [true_and]
        omega
      · exact TC.sc_wRet _ _ _ hst (by (try simp); omega)
      · exact TC.sc_wNextF _ _ _ _ hst (by omega) (by omega)
  · split
    · obtain ⟨h1, h2, h3⟩ := TC.sc_wAnchor me.r ‹View›.lab
      exact TC.sc_wRet _ _ _ (by rw [h1]; exact hst) (by omega)
    · exact TC.sc_wNextF _ _ _ _ hst (by omega) (by omega)
  · exact TC.sc_wRet _ _ _ hst (by omega)
  · exact TC.sc_keep _ _ (fun _ => ⟨fun h => by omega, fun _ => by unfold TC.ScShape; exact hsh⟩)

/-! ## One step -/

theorem TC.sc_toRdy (deg : ℕ) (revN : ℕ → ℕ) (ro : ℕ) (r o : Reg) (i : ℕ)
    (hi : i < (probeOrder deg revN o).length) :
    TC.ScOk deg ⟨ro, { clearScout r with
      stage := 1, job := i + 1, jport := (probeOrder deg revN o).getD i 0 }, none⟩ := by
  intro _
  refine ⟨fun _ => ⟨rfl, rfl, fun _ => TC.sc_probeOrder_lt hi, rfl⟩, fun hs => ?_⟩
  simp at hs

theorem TC.sc_toRdy0 (deg ro : ℕ) (r : Reg) :
    TC.ScOk deg ⟨ro, { clearScout r with stage := 1 }, none⟩ := by
  intro _
  refine ⟨fun _ => ⟨rfl, rfl, fun h => by simp [clearScout] at h, rfl⟩, fun hs => ?_⟩
  simp at hs

theorem TC.sc_toOut (deg : ℕ) (ro : ℕ) (r : Reg) (q : ℕ) (m : Option ℕ) (hsl : r.slen = 0)
    (hfs : r.fs = 0) : TC.ScOk deg ⟨ro, { push r q with stage := 2, wph := 1 }, m⟩ := by
  obtain ⟨_, h2, h3⟩ := TC.sc_push r q
  intro _
  refine ⟨fun hs => by simp at hs, fun _ => ?_⟩
  unfold TC.ScShape
  simp only [true_and]
  omega

theorem TC.sc_stage3 (deg ro : ℕ) (r : Reg) (m : Option ℕ) :
    TC.ScOk deg ⟨ro, { r with stage := 3, rk := 0 }, m⟩ :=
  TC.sc_stage_ne _ _ (by simp) (by simp)

theorem TC.sc_stage4 (deg ro : ℕ) (r : Reg) (m : Option ℕ) (hs : r.stage = 4) :
    TC.ScOk deg ⟨ro, r, m⟩ :=
  TC.sc_stage_ne _ _ (by simp only; omega) (by simp only; omega)

theorem TC.sc_oreg (deg : ℕ) (revN : ℕ → ℕ) (me : View) (ms : List View) (G ro : ℕ)
    (m : Option ℕ) (hst : me.r.stage = 4) :
    TC.ScOk deg ⟨ro, (decideDfs deg revN me ms G).oreg, m⟩ :=
  TC.sc_stage_ne _ _ (by simp only; rw [TC.sc_oreg_stage, hst]; omega)
    (by simp only; rw [TC.sc_oreg_stage, hst]; omega)

theorem TC.sc_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hin : TC.ScIn deg me) (hm : me.role = 2 ∨ me.role = 3) :
    TC.ScOk deg (stepMember deg revN me os) := by
  have hin' := hin hm
  unfold stepMember
  simp only []
  split_ifs with h2
  · simp only [beq_iff_eq] at h2
    exact TC.sc_walk deg revN me os h2 (hin'.2 h2)
  all_goals repeat' split
  all_goals first
    | with_reducible exact TC.sc_keep _ _ hin
    | (have hs : me.r.stage = 4 := by assumption
       with_reducible exact TC.sc_exec _ _ hs)
    | (with_reducible apply TC.sc_toRdy; assumption)
    | with_reducible exact TC.sc_toRdy0 _ _ _
    | (have hs : me.r.stage = 1 := by assumption
       with_reducible exact TC.sc_toOut _ _ _ _ _ (hin'.1 hs).1 (hin'.1 hs).2.1)
    | with_reducible exact TC.sc_stage3 _ _ _ _
    | with_reducible exact TC.sc_withDec _ _ _ _ _
    | (have hs : me.r.stage = 4 := by assumption
       with_reducible exact TC.sc_oreg _ _ _ _ _ _ _ hs)
    | (with_reducible apply TC.sc_stage4; simp [withDec])

theorem TC.sc_stepSettled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.ScOk deg (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · exact TC.sc_role1 _ _ rfl
  · split_ifs
    · exact TC.sc_withDec _ _ _ _ _
    · exact TC.sc_role1 _ _ rfl
    · exact TC.sc_role1 _ _ rfl

theorem TC.sc_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hin : TC.ScIn deg me) (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) :
    TC.ScOk deg (step deg revN me os) := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · simp only [step, h]; exact TC.sc_stepSettled deg revN me os
  · simp only [step, h]; exact TC.sc_stepMember deg revN me os hin (Or.inl h)
  · simp only [step, h]; exact TC.sc_stepMember deg revN me os hin (Or.inr h)

/-! ## The run -/

theorem TC.sc_clamp (B : ℕ) (r : Reg) : (Reg.clamp B r).slen = min r.slen B ∧
    (Reg.clamp B r).fs = min r.fs B ∧ (Reg.clamp B r).wph = min r.wph B ∧
    (Reg.clamp B r).job = min r.job B ∧ (Reg.clamp B r).jport = min r.jport B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.sc_shape_min (B : ℕ) (hB : 8 ≤ B) (r r' : Reg) (h1 : r'.slen = min r.slen B)
    (h2 : r'.fs = min r.fs B) (h3 : r'.wph = min r.wph B) (h : TC.ScShape r) : TC.ScShape r' := by
  have hs : r.slen ≤ 5 ∧ r.wph ≤ 4 := by unfold TC.ScShape at h; omega
  unfold TC.ScShape at h ⊢
  rw [h1, h3, Nat.min_eq_left (by omega : r.slen ≤ B), Nat.min_eq_left (by omega : r.wph ≤ B)]
  rcases h with h | h | h | h
  · left; rw [h2, Nat.min_eq_left (by omega : r.fs ≤ B)]; exact h
  · right; left; rw [h2, Nat.min_eq_left (by omega : r.fs ≤ B)]; exact h
  · right; right; left; rw [h2, Nat.min_eq_left (by omega : r.fs ≤ B)]; exact h
  · right; right; right; exact h

theorem TC.sc_roleFin {x : ℕ} (h : x < rootedDs) : (roleFin x).val = x := by
  simp [roleFin, h]

/-- **`OwnScout` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.scout_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.OwnScout R (t + 1) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨hs1, hs2⟩ := h.scout
  have key : ∀ i, (IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 1 →
      (decode (R.lt (t + 1) i).reg).slen = 0 ∧ (decode (R.lt (t + 1) i).reg).fs = 0 ∧
      (0 < (decode (R.lt (t + 1) i).reg).job →
        (decode (R.lt (t + 1) i).reg).jport < R.G.degree (R.pos (t + 1) i))) ∧
      (IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 2 →
        TC.ScShape (decode (R.lt (t + 1) i).reg)) := by
    intro i
    by_cases ha : i ∈ R.act t
    · have e := (R.hact t i ha).2
      have ep := (R.hact t i ha).1
      have hmv : (rootedRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
          (coLights (R.pos t) (R.lt t) i)).2 = toAct D (step (R.G.degree (R.pos t i))
            (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
            (sh_osOf (coLights (R.pos t) (R.lt t) i))).move := rfl
      rw [hmv] at ep
      have hrole : 1 ≤ (viewOf (R.lt t i)).role ∧ (viewOf (R.lt t i)).role ≤ 3 := by
        have := hne i
        have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
        exact ⟨by show 1 ≤ (R.lt t i).mem.data.val; omega,
          by show (R.lt t i).mem.data.val ≤ 3; omega⟩
      have hin : TC.ScIn (R.G.degree (R.pos t i)) (viewOf (R.lt t i)) :=
        fun hm => ⟨fun hs => hs1 i hm hs, fun hs => hs2 i hm hs⟩
      have hB := TC.sc_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hin hrole.1 hrole.2
      have hreg := sh_rule_reg (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i)
      have hmem := sh_rule_role (deg := R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i)
      have hteam : teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = k := by
        have hn0 : ((viewOf (R.lt t i)).role == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [teamSize, hn0, Bool.false_eq_true, ↓reduceIte]
        exact hkk i
      rw [hteam] at hreg
      generalize step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out at hB hreg hmem ep
      have hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg := by
        rw [e, sh_relabel_reg, hreg, decode_encode]
      have hrol : IsMember R (t + 1) i → out.role = 2 ∨ out.role = 3 := by
        intro hm
        unfold IsMember at hm
        rw [e, sh_relabel_mem, hmem] at hm
        rcases hm with hm | hm
        · left
          by_contra hc
          have : out.role < rootedDs := by
            by_contra hc'
            simp [roleFin, hc'] at hm
          rw [TC.sc_roleFin this] at hm; exact hc hm
        · right
          by_contra hc
          have : out.role < rootedDs := by
            by_contra hc'
            simp [roleFin, hc'] at hm
          rw [TC.sc_roleFin this] at hm; exact hc hm
      obtain ⟨c1, c2, c3, c4, c5⟩ := TC.sc_clamp (k + D + 8) { out.reg with kk := k }
      have cs := sh_stage_clamp (k + D + 8) { out.reg with kk := k }
      simp only [finish] at hdec
      have f1 : (decode (R.lt (t + 1) i).reg).slen = min out.reg.slen (k + D + 8) := by
        rw [hdec]; exact c1
      have f2 : (decode (R.lt (t + 1) i).reg).fs = min out.reg.fs (k + D + 8) := by
        rw [hdec]; exact c2
      have f3 : (decode (R.lt (t + 1) i).reg).wph = min out.reg.wph (k + D + 8) := by
        rw [hdec]; exact c3
      have f4 : (decode (R.lt (t + 1) i).reg).job = min out.reg.job (k + D + 8) := by
        rw [hdec]; exact c4
      have f5 : (decode (R.lt (t + 1) i).reg).jport = min out.reg.jport (k + D + 8) := by
        rw [hdec]; exact c5
      have f6 : (decode (R.lt (t + 1) i).reg).stage = min out.reg.stage (k + D + 8) := by
        rw [hdec]; exact cs
      clear c1 c2 c3 c4 c5 cs hdec hreg e hmem
      generalize decode (R.lt (t + 1) i).reg = r' at *
      refine ⟨fun hm hs => ?_, fun hm hs => ?_⟩
      · have hs' : out.reg.stage = 1 := by omega
        obtain ⟨d1, d2, d3, d4⟩ := (hB (hrol hm)).1 hs'
        have hp : R.pos (t + 1) i = R.pos t i := by rw [ep, d4]; rfl
        rw [hp]
        clear ep hp
        refine ⟨by omega, by omega, fun hj => ?_⟩
        have := d3 (by omega)
        omega
      · have hs' : out.reg.stage = 2 := by omega
        have := (hB (hrol hm)).2 hs'
        exact TC.sc_shape_min (k + D + 8) (by omega) out.reg r' f1 f2 f3 this
    · have e := (R.hidle t i ha)
      unfold IsMember
      rw [e.1, e.2]
      exact ⟨fun hm hs => hs1 i hm hs, fun hm hs => hs2 i hm hs⟩
  exact ⟨fun i hm hs => (key i).1 hm hs, fun i hm hs => (key i).2 hm hs⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
