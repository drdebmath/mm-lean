module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCBasicSucc

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clause `DiscOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: the parent of a tree agent was discovered earlier.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DiscOk` holds at round `t + 1` | `TC.disc_succ` | PROVED (from `TC.BasicOk`, `OwnTree` I3, `OwnMode` I6a and `DiscOk` at round `t`, and the run after the start phase) |
| (helpers) one step and the parent record: kept on a tree agent, or a fresh designated forward member with `par = head + 1` | `TC.DsOk`, `TC.ds_step`, `TC.ds_stepMember`, `TC.ds_stepSettled`, `TC.ds_decideDfs_new`, `TC.ds_decideDfs_oreg_par` | PROVED |
| (helper) the agent of label `0` stays settled with `par = 0` after the start phase | `TC.ds_step_root`, `TC.ds_root` | PROVED |

Proof: an idle agent keeps its light.  An activated agent that is a tree agent at `t + 1` either
was one at `t` (or a designated member in stage `DEC`, a tree agent by `BasicOk`) and keeps its
`par` (`stepSettled` and `decideDfs` never write `par`, the clamp at `kk + D + 8` keeps it), or it
is a member in stage `RET` that `decideDfs` designates for a forward move and that writes
`par = head + 1`.  In the second case the member is unsettled: the designated label is the least
label of an unsettled member, or `0` when there is none, and the agent of label `0` is settled at
every round after the start phase (`TC.ds_root`: its own steps keep `role = 1`, `par = 0`, since a
vacating decision needs a parent).  So it gets the stamp `t + 1`, and the owner of its head
(`OwnMode` I6a) is a tree agent at `t`, of stamp `≤ t`.  A kept `par > 0` names a settled agent or
helper (`OwnTree` I3), a tree agent at `t` whose stamp is kept.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A tree state of a light: settled, helper, or designated forward member. -/
def TC.dsTree (lab role : ℕ) (r : Reg) : Prop :=
  role = 1 ∨ role = 3 ∨ ((role = 2 ∨ role = 3) ∧ r.stage = 4 ∧ r.dkind = 2 ∧ r.dnew = lab + 1)

/-- Before a step: a tree state, or a designated member in stage `DEC` (of any kind). -/
def TC.dsPre (me : View) : Prop :=
  TC.dsTree me.lab me.role me.r ∨ ((me.role = 2 ∨ me.role = 3) ∧ me.r.stage = 4 ∧ me.r.dnew = me.lab + 1)

/-- What one step does to the parent record of a tree state. -/
def TC.DsOk (me : View) (os : List View) (o : Out) : Prop :=
  TC.dsTree me.lab o.role o.reg →
    (TC.dsPre me ∧ o.reg.par = me.r.par) ∨
    ((me.role = 2 ∨ me.role = 3) ∧ me.r.stage = 3 ∧ me.r.mode = 0 ∧ o.reg.par = me.r.head + 1 ∧
      (me.role = 3 → me.lab = 0 ∨ ∃ v ∈ os, v.role = 2 ∧ v.lab = me.lab))

theorem TC.ds_pre (me : View) (os : List View) (o : Out) (hpar : o.reg.par = me.r.par)
    (hpre : TC.dsPre me) : TC.DsOk me os o := fun _ => Or.inl ⟨hpre, hpar⟩

theorem TC.ds_gen (me : View) (os : List View) (o : Out) (hro : o.role = me.role)
    (hpar : o.reg.par = me.r.par)
    (hk : (o.role = 2 ∨ o.role = 3) → o.reg.stage = 4 → o.reg.dkind = 2 → o.reg.dnew = me.lab + 1 →
      TC.dsPre me) : TC.DsOk me os o := by
  intro ht
  left
  refine ⟨?_, hpar⟩
  rcases ht with h | h | ⟨hm, hs, hk2, hn⟩
  · exact Or.inl (Or.inl (hro ▸ h))
  · exact Or.inl (Or.inr (Or.inl (hro ▸ h)))
  · exact hk hm hs hk2 hn

theorem TC.ds_keep (me : View) (os : List View) (m : Option ℕ) : TC.DsOk me os ⟨me.role, me.r, m⟩ :=
  TC.ds_gen _ _ _ rfl rfl (fun hm hs hk hn => Or.inl (Or.inr (Or.inr ⟨hm, hs, hk, hn⟩)))

theorem TC.ds_nostage (me : View) (os : List View) (o : Out) (hro : o.role = me.role)
    (hpar : o.reg.par = me.r.par) (hs : o.reg.stage ≠ 4) : TC.DsOk me os o :=
  TC.ds_gen _ _ _ hro hpar (fun _ h => absurd h hs)

theorem TC.ds_decideDfs_oreg_par (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.par = o.r.par := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.ds_decideDfs_vac (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : o.r.par = 0) : (decideDfs deg revN o ms G).vac = false := by
  have hp : decide (0 < o.r.par) = false := by simp [h]
  unfold decideDfs
  dsimp only
  simp only [hp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.ds_newOwner (ms : List View) :
    ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab = 0 ∨
      ∃ v ∈ ms, v.role = 2 ∧ v.lab = ((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab := by
  generalize hU : ms.filter (fun m : View => m.role == 2) = U
  have hmem : ∀ v ∈ U, v ∈ ms ∧ v.role = 2 := by
    intro v hv; rw [← hU, List.mem_filter, beq_iff_eq] at hv; exact hv
  rcases U with _ | ⟨u, us⟩
  · left; rfl
  · right
    simp only [List.headD_cons, List.map_cons, List.foldl_cons, min_self]
    rcases TC.foldl_min_mem (us.map (·.lab)) u.lab with h | h
    · rw [h]; exact ⟨u, (hmem u (by simp)).1, (hmem u (by simp)).2, rfl⟩
    · obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
      exact ⟨v, (hmem v (by simp [hv])).1, (hmem v (by simp [hv])).2, hv'⟩

theorem TC.ds_decideDfs_new (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) :
    ∃ y, (decideDfs deg revN o ms G).new = y + 1 ∧ (y = 0 ∨ ∃ v ∈ ms, v.role = 2 ∧ v.lab = y) := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  have : d.kind = 2 → d.new = (((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab) + 1 := by
    rw [← hd]
    unfold decideDfs
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> first | (intro _; rfl) | (intro hk; simp at hk)
  exact ⟨_, this hk, TC.ds_newOwner ms⟩

theorem TC.ds_setS_par (r : Reg) (i q : ℕ) : (setS r i q).par = r.par := by
  unfold setS; split <;> rfl

theorem TC.ds_setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl

theorem TC.ds_walk_ps (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    (walk deg revN me os).reg.par = me.r.par ∧ (walk deg revN me os).reg.stage ≠ 4 := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst]
  all_goals (split <;> simp [hst])

theorem TC.ds_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    TC.DsOk me os (walk deg revN me os) :=
  TC.ds_nostage _ _ _ (TC.bs_walk_role _ _ _ _) (TC.ds_walk_ps deg revN me os hst).1
    (TC.ds_walk_ps deg revN me os hst).2

theorem TC.ds_exec (me : View) (os : List View) (hm : me.role = 2 ∨ me.role = 3)
    (hs : me.r.stage = 4) : TC.DsOk me os (execute me) := by
  unfold execute
  simp only []
  split_ifs with h1 h6 hd
  · exact TC.ds_nostage _ _ _ rfl (by simp [clearScout]) (by simp)
  · exact TC.ds_keep _ _ _
  · exact TC.ds_pre _ _ _ (by simp [homeOnly, clearDec, clearScout])
      (Or.inr ⟨hm, hs, by simp only [beq_iff_eq] at hd; omega⟩)
  · exact TC.ds_nostage _ _ _ rfl (by simp [clearDec, clearScout]) (by simp [clearDec, clearScout])

theorem TC.ds_decideRet_kind (o : View) (ms : List View) (mode carry G : ℕ) :
    (decideRet o ms mode carry G).kind ≠ 2 := by
  unfold decideRet
  dsimp only
  split_ifs <;> simp

theorem TC.ds_ret (me : View) (os : List View) (o : View) (ms : List View) (mode carry G : ℕ) :
    TC.DsOk me os ⟨me.role, withDec me.r (decideRet o ms mode carry G), none⟩ :=
  TC.ds_gen _ _ _ rfl (by simp [withDec]) (fun _ _ hk _ => absurd hk (TC.ds_decideRet_kind _ _ _ _ _))

theorem TC.ds_dec_nd (me : View) (os : List View) (d : Dec)
    (hc : ¬ (d.kind == 2 && me.lab + 1 == d.new) = true) :
    TC.DsOk me os ⟨me.role, withDec me.r d, none⟩ :=
  TC.ds_gen _ _ _ rfl (by simp [withDec]) (fun _ _ hk hn => by
    simp only [withDec] at hk hn
    exact absurd (by simp [hk, hn]) hc)

theorem TC.ds_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (ms : List View) (G : ℕ)
    (b1 b2 : Bool) (h : (me.lab == me.r.head && me.role == 3 && b1 && b2) = true) :
    TC.DsOk me os ⟨me.role, (decideDfs deg revN me ms G).oreg, none⟩ := by
  have h3 : me.role = 3 := by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2
  exact TC.ds_pre _ _ _ (TC.ds_decideDfs_oreg_par _ _ _ _ _) (Or.inl (Or.inr (Or.inl h3)))

theorem TC.ds_fwd (me : View) (os : List View) (o : View) (b : View → Bool) (d : Dec) (r' : Reg)
    (m : Option ℕ) (hm : me.role = 2 ∨ me.role = 3) (hs : me.r.stage = 3)
    (hmode : (me.r.mode == 0) = true)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && b v) = some o)
    (hc : (d.kind == 2 && me.lab + 1 == d.new) = true)
    (hd : d.kind = 2 → ∃ y, d.new = y + 1 ∧
      (y = 0 ∨ ∃ v ∈ (me :: os).filter isMem, v.role = 2 ∧ v.lab = y))
    (hpar : r'.par = o.lab + 1) : TC.DsOk me os ⟨me.role, r', m⟩ := by
  intro _
  right
  have ho : o.lab = me.r.head := by
    have := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨y, hy, hy'⟩ := hd hc.1
  refine ⟨hm, hs, by simpa using hmode, by rw [hpar, ho], fun h3 => ?_⟩
  have hly : me.lab = y := by omega
  rcases hy' with h0 | ⟨v, hv, hv2, hvl⟩
  · exact Or.inl (hly.trans h0)
  · right
    rcases List.mem_cons.mp (List.mem_filter.mp hv).1 with rfl | hvo
    · omega
    · exact ⟨v, hvo, hv2, hvl.trans hly.symm⟩

theorem TC.ds_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hm : me.role = 2 ∨ me.role = 3) :
    TC.DsOk me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact TC.ds_walk deg revN me os h2
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact TC.ds_keep _ _ _
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
      ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | exact TC.ds_keep _ _ _
        | exact TC.ds_exec _ _ hm hS
        | exact TC.ds_ret _ _ _ _ _ _ _
        | exact TC.ds_ack _ _ _ _ _ _ _ _ ‹_›
        | exact TC.ds_dec_nd _ _ _ ‹_›
        | exact TC.ds_fwd me os _ _ _ _ _ hm hS (by simp [h0]) ‹_› ‹_› (fun hk => TC.ds_decideDfs_new _ _ _ _ _ hk) rfl
        | exact TC.ds_nostage _ _ _ rfl (by simp [clearScout, push, TC.ds_setS_par])
            (by simp)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact TC.ds_keep _ _ _
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact TC.ds_keep _ _ _
        | exact TC.ds_exec _ _ hm ‹_›
        | exact TC.ds_ret _ _ _ _ _ _ _

theorem TC.ds_stepSettled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h1 : me.role = 1) :
    TC.DsOk me os (stepSettled deg revN me os) := by
  have hp : TC.dsPre me := Or.inl (Or.inl h1)
  unfold stepSettled
  simp only []
  split
  · exact TC.ds_pre _ _ _ rfl hp
  · split_ifs
    · exact TC.ds_pre _ _ _ (by simp [withDec, clearScout, TC.ds_decideDfs_oreg_par]) hp
    · exact TC.ds_pre _ _ _ (TC.ds_decideDfs_oreg_par _ _ _ _ _) hp
    · exact TC.ds_pre _ _ _ rfl hp

theorem TC.ds_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) : TC.DsOk me os (step deg revN me os) := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · simp only [step, h]; exact TC.ds_stepSettled deg revN me os h
  · simp only [step, h]; exact TC.ds_stepMember deg revN me os (Or.inl h)
  · simp only [step, h]; exact TC.ds_stepMember deg revN me os (Or.inr h)

/-- The settled agent of label `0` stays settled with no parent: its step keeps both. -/
theorem TC.ds_step_root (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : me.role = 1) (h0 : me.r.par = 0) :
    (step deg revN me os).role = 1 ∧ (step deg revN me os).reg.par = 0 := by
  simp only [step, h1]
  unfold stepSettled
  simp only []
  split
  · exact ⟨rfl, h0⟩
  · split_ifs with hc hv
    · rw [TC.ds_decideDfs_vac _ _ _ _ _ h0] at hv; simp at hv
    · exact ⟨rfl, by rw [TC.ds_decideDfs_oreg_par]; exact h0⟩
    · exact ⟨rfl, h0⟩

/-! ## The run -/

theorem TC.ds_clamp_par (B : ℕ) (r : Reg) : (Reg.clamp B r).par = min r.par B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- After the start phase the agent of label `0` is settled with no parent, at every round
(it settles at the root in the start phase, `TC.init_cases`, and `TC.ds_step_root` keeps it). -/
theorem TC.ds_root {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) :
    ∀ s, t0 ≤ s → ∀ z, R.lab z = 0 →
      (R.lt s z).mem.data.val = 1 ∧ (decode (R.lt s z).reg).par = 0 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro z hz
    rcases TC.init_cases R hinit z with ⟨_, h1, hr⟩ | ⟨h0, _, _⟩
    · exact ⟨h1, by rw [hr]⟩
    · exact absurd hz h0
  | succ s _ ih =>
    intro z hz
    obtain ⟨h1, hp⟩ := ih z hz
    by_cases ha : z ∈ R.act s
    · have e := (R.hact s z ha).2
      have hst := TC.ds_step_root (R.G.degree (R.pos s z)) (sh_revOf (R.G.rev (R.pos s z)))
        (viewOf (R.lt s z)) (sh_osOf (coLights (R.pos s) (R.lt s) z)) h1 hp
      have hreg := sh_rule_reg (deg := R.G.degree (R.pos s z)) (R.G.rev (R.pos s z)) (R.lt s z)
        (coLights (R.pos s) (R.lt s) z)
      have hmem := sh_rule_role (deg := R.G.degree (R.pos s z)) (R.G.rev (R.pos s z)) (R.lt s z)
        (coLights (R.pos s) (R.lt s) z)
      generalize step (R.G.degree (R.pos s z)) (sh_revOf (R.G.rev (R.pos s z)))
        (viewOf (R.lt s z)) (sh_osOf (coLights (R.pos s) (R.lt s) z)) = out at hst hreg hmem
      refine ⟨?_, ?_⟩
      · rw [e, sh_relabel_mem, hmem, hst.1]; exact TC.bs_roleFin (by decide)
      · rw [e, sh_relabel_reg, hreg, decode_encode]
        simp only [finish, TC.ds_clamp_par, hst.2]
        simp
    · rw [(R.hidle s z ha).2]; exact ⟨h1, hp⟩

/-- **`DiscOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.disc_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DiscOk R (t + 1) (TC.nextDisc R t disc) := by
  obtain ⟨hD1, hD2⟩ := h.disc
  have hI3 := h.tree.2.2.1
  have hI6 := h.mode.1
  obtain ⟨hkk, hne, h3, h4⟩ := h.basic
  have hroot0 := TC.ds_root R hinit t ht
  have key : ∀ c, TC.TreeAg R (t + 1) c →
      (TC.TreeAg R t c ∧ (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par) ∨
      (¬ TC.TreeAg R t c ∧ ∃ o, TC.TreeAg R t o ∧ R.lab o + 1 = (decode (R.lt (t + 1) c).reg).par) := by
    intro c hc
    by_cases ha : c ∈ R.act t
    · have e := (R.hact t c ha).2
      have hrole : 1 ≤ (viewOf (R.lt t c)).role ∧ (viewOf (R.lt t c)).role ≤ 3 := by
        have := hne c
        have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
        exact ⟨by show 1 ≤ (R.lt t c).mem.data.val; omega,
          by show (R.lt t c).mem.data.val ≤ 3; omega⟩
      have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by
        simp [viewOf, ARun.label_eq R t c]
      have hDs := TC.ds_step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole.1 hrole.2
      have hR := TC.bs_step_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole.1 hrole.2
      have hreg := sh_rule_reg (deg := R.G.degree (R.pos t c)) (R.G.rev (R.pos t c)) (R.lt t c)
        (coLights (R.pos t) (R.lt t) c)
      have hmem := sh_rule_role (deg := R.G.degree (R.pos t c)) (R.G.rev (R.pos t c)) (R.lt t c)
        (coLights (R.pos t) (R.lt t) c)
      have hteam : teamSize (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = k := by
        have hn0 : ((viewOf (R.lt t c)).role == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [teamSize, hn0, Bool.false_eq_true, ↓reduceIte]
        exact hkk c
      rw [hteam] at hreg
      generalize step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out at hDs hR hreg hmem
      have hdec : decode (R.lt (t + 1) c).reg = finish D k out.reg := by
        rw [e, sh_relabel_reg, hreg, decode_encode]
      have hrol : (R.lt (t + 1) c).mem.data.val = out.role := by
        rw [e, sh_relabel_mem, hmem]
        exact TC.bs_roleFin (by show out.role < 4; omega)
      have hlabk := R.hlabk c
      have htr : TC.dsTree (viewOf (R.lt t c)).lab out.role out.reg := by
        unfold TC.TreeAg TC.DesigF IsMember at hc
        rw [hdec, hrol] at hc
        simp only [finish, sh_stage_clamp, TC.bs_clamp_dkind, TC.bs_clamp_dnew] at hc
        rw [hlabi]
        rcases hc with h | h | ⟨hm, hs, hk, hn⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hm, by omega, by omega, by omega⟩)
      have hpar' : (decode (R.lt (t + 1) c).reg).par = min out.reg.par (k + D + 8) := by
        rw [hdec]; simp [finish, TC.ds_clamp_par]
      rcases hDs htr with ⟨hpre, hp⟩ | ⟨hm, hs, hmode, hp, h3lab⟩
      · left
        have hparB : (decode (R.lt t c).reg).par ≤ k + D + 8 := by
          have := sh_run_selfOk R t c (decode (R.lt t c).reg).par (by simp [Reg.toList])
          rw [hkk c] at this; exact this
        refine ⟨?_, ?_⟩
        · simp only [TC.dsPre, TC.dsTree, viewOf] at hpre
          unfold TC.TreeAg TC.DesigF IsMember
          rcases hpre with (h | h | ⟨hm, hs, hk, hn⟩) | ⟨hm, hs, hn⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨hm, hs, hk, by rw [← hlabi]; exact hn⟩)
          · have hn' : (decode (R.lt t c).reg).dnew = R.lab c + 1 := by rw [← hlabi]; exact hn
            rcases h3 c hm hs hn' with hk | hk | hk
            · exact Or.inr (Or.inr ⟨hm, hs, hk, hn'⟩)
            · exact Or.inr (Or.inl (h4 c hm hs hn' (Or.inl hk)))
            · exact Or.inr (Or.inl (h4 c hm hs hn' (Or.inr hk)))
        · rw [hpar', hp]; exact min_eq_left hparB
      · right
        change (R.lt t c).mem.data.val = 2 ∨ (R.lt t c).mem.data.val = 3 at hm
        change (decode (R.lt t c).reg).stage = 3 at hs
        change (decode (R.lt t c).reg).mode = 0 at hmode
        change out.reg.par = (decode (R.lt t c).reg).head + 1 at hp
        have hr2 : (R.lt t c).mem.data.val = 2 := by
          rcases hm with hm | hm
          · exact hm
          · exfalso
            rcases h3lab hm with h0 | ⟨v, hv, _, hvl⟩
            · have := (hroot0 c (by rw [← hlabi]; exact h0)).1
              omega
            · exact TC.bs_os_lab R t c v hv hvl
        have hnt : ¬ TC.TreeAg R t c := by
          unfold TC.TreeAg TC.DesigF
          rintro (h | h | ⟨_, hs', _⟩) <;> omega
        obtain ⟨o, hol, hto, -⟩ := hI6 c (Or.inl hr2) hmode
        refine ⟨hnt, o, hto, ?_⟩
        rw [hpar', hp, ← hol]
        have := R.hlabk o
        omega
    · have e := (R.hidle t c ha).2
      left
      have hct : TC.TreeAg R t c := by
        unfold TC.TreeAg TC.DesigF IsMember at hc ⊢; rw [e] at hc; exact hc
      exact ⟨hct, by rw [e]⟩
  refine ⟨fun c hc => ?_, fun c hc hp => ?_⟩
  · unfold TC.nextDisc
    split_ifs with h'
    · exact (hD1 c h').trans (Nat.le_succ t)
    · exact le_rfl
  · rcases key c hc with ⟨ht', hpar⟩ | ⟨hn, o, ho, hpo⟩
    · rw [hpar] at hp ⊢
      obtain ⟨a, hal, hlt⟩ := hD2 c ht' hp
      obtain ⟨a', hal', hrole', -⟩ := hI3 c ht' hp
      have haa : a = a' := R.hlab (by omega)
      have hta : TC.TreeAg R t a := by
        subst haa
        rcases hrole' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      refine ⟨a, hal, ?_⟩
      simp only [TC.nextDisc, hta, ht', ite_true]
      exact hlt
    · refine ⟨o, hpo, ?_⟩
      simp only [TC.nextDisc, ho, hn, ite_true, ite_false]
      exact Nat.lt_succ_of_le (hD1 o ho)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
