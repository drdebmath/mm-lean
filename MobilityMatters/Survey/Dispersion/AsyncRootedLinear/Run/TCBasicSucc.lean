module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clause `BasicOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: team size, no fresh agent, kinds of designated records.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `BasicOk` holds at round `t + 1` | `TC.basic_succ` | PROVED (from `TC.BasicOk` at round `t`; the other clauses are not used) |
| (helpers) roles of one step, kinds of fresh records (`decideDfs`: kind `2` or `new = 0`; `decideRet`: kinds `4`/`5` with a helper of label `new - 1`) | `TC.bs_step_role`, `TC.bs_decideDfs_new`, `TC.bs_decideRet_new`, `TC.bs_step` | PROVED |

Proof: an idle agent keeps its light.  An activated agent writes `finish kk (step …)` with
`kk = k` (role `≠ 0`); the clamp at `kk + D + 8 > lab + 1` keeps `stage = 4`, `dkind` and
`dnew = lab + 1` exact.  A designated record at `t + 1` is either kept from round `t`
(`stepMember` keeps `dkind/dnew`, the owner's own acknowledgement keeps them by
`sh_decRec_oreg`) or fresh: from `decideDfs` (kind `2`), or from `decideRet` (kinds `4`/`5`, the
helper found has the agent's own label, hence is the agent itself, role `3`).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Roles of one step (restated from `MacroInv.lean`, which sits above this file) -/

theorem TC.bs_walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals rfl

theorem TC.bs_execute_role (me : View) : (execute me).role = 1 ∨ (execute me).role = me.role := by
  unfold execute
  simp only []
  split_ifs <;> simp

theorem TC.bs_stepMember_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = 1 ∨ (stepMember deg revN me os).role = me.role := by
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first | exact Or.inr (TC.bs_walk_role _ _ _ _) | exact TC.bs_execute_role _ | simp

theorem TC.bs_stepSettled_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role = 1 ∨ (stepSettled deg revN me os).role = 3 := by
  unfold stepSettled
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp

theorem TC.bs_step_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) :
    1 ≤ (step deg revN me os).role ∧ (step deg revN me os).role ≤ 3 := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · simp only [step, h]
    rcases TC.bs_stepSettled_role deg revN me os with h' | h' <;> omega
  · simp only [step, h]
    rcases TC.bs_stepMember_role deg revN me os with h' | h' <;> omega
  · simp only [step, h]
    rcases TC.bs_stepMember_role deg revN me os with h' | h' <;> omega

/-! ## Kinds of fresh records -/

theorem TC.bs_decideDfs_new (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 2 ∨ (decideDfs deg revN o ms G).new = 0 := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

theorem TC.bs_decideDfs_oreg_stage (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.bs_find_lab (q : View → Bool) (l : List View) (x : ℕ)
    (h : (Option.map (fun v : View => v.lab + 1) ((l.filter (fun h => h.role == 3)).find? q)).getD 0 =
      x + 1) : ∃ v ∈ l, v.role = 3 ∧ v.lab = x := by
  generalize hf : List.find? q (l.filter (fun h => h.role == 3)) = f at h
  rcases f with _ | v
  · simp at h
  · have hm := List.mem_of_find?_eq_some hf
    rw [List.mem_filter, beq_iff_eq] at hm
    simp only [Option.map_some, Option.getD_some, Nat.add_right_cancel_iff] at h
    exact ⟨v, hm.1, hm.2, h⟩

theorem TC.bs_decideRet_new (o : View) (ms : List View) (mode carry G x : ℕ)
    (h : (decideRet o ms mode carry G).new = x + 1) :
    ((decideRet o ms mode carry G).kind = 4 ∨ (decideRet o ms mode carry G).kind = 5) ∧
      ∃ v ∈ ms, v.role = 3 ∧ v.lab = x := by
  unfold decideRet at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> exact ⟨by simp, TC.bs_find_lab _ _ _ h⟩

/-! ## One step: a designated record is fresh of the right kind, or kept -/

/-- What one step `o` of the agent `me` does to a designated record: if `o` is a member in stage
`DEC` designated by `dnew = lab + 1`, the record has kind `2`, `4` or `5` (a helper for `4`/`5`),
or it is the record of `me`, kept, with `me` in stage `DEC` and the same role. -/
def TC.BsOk (me : View) (o : Out) : Prop :=
  (o.role = 2 ∨ o.role = 3) → o.reg.stage = 4 → o.reg.dnew = me.lab + 1 →
    ((o.reg.dkind = 2 ∨ o.reg.dkind = 4 ∨ o.reg.dkind = 5) ∧
      ((o.reg.dkind = 4 ∨ o.reg.dkind = 5) → o.role = 3)) ∨
    (o.role = me.role ∧ me.r.stage = 4 ∧ o.reg.dkind = me.r.dkind ∧ o.reg.dnew = me.r.dnew)

theorem TC.bs_keep (me : View) (m : Option ℕ) : TC.BsOk me ⟨me.role, me.r, m⟩ :=
  fun _ hs _ => Or.inr ⟨rfl, hs, rfl, rfl⟩

theorem TC.bs_stage_ne (me : View) (o : Out) (h : o.reg.stage ≠ 4) : TC.BsOk me o :=
  fun _ hs _ => absurd hs h

theorem TC.bs_role1 (me : View) (o : Out) (h : o.role = 1) : TC.BsOk me o := by
  intro hr; omega

theorem TC.bs_dfs (me : View) (ro : ℕ) (r : Reg) (m : Option ℕ) (d : Dec)
    (hd : d.kind = 2 ∨ d.new = 0) (hk : r.dkind = d.kind) (hn : r.dnew = d.new) :
    TC.BsOk me ⟨ro, r, m⟩ := by
  intro _ _ hnew
  left
  simp only at hnew ⊢
  rcases hd with hd | hd
  · refine ⟨Or.inl (hk.trans hd), fun h => ?_⟩; omega
  · omega

theorem TC.bs_exec (me : View) : TC.BsOk me (execute me) := by
  intro hr hs _
  rcases sh_execute_cases me with h | h | h
  · omega
  · omega
  · right
    rcases TC.bs_execute_role me with h' | h'
    · omega
    · exact ⟨h', by rw [← h]; exact hs, by rw [h], by rw [h]⟩

theorem TC.bs_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    TC.BsOk me (walk deg revN me os) := by
  apply TC.bs_stage_ne
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst]
  all_goals (split <;> simp [hst])

theorem TC.bs_ret (me : View) (os : List View) (hlab : ∀ v ∈ os, v.lab ≠ me.lab) (o : View)
    (mode carry G : ℕ) :
    TC.BsOk me ⟨me.role, withDec me.r (decideRet o ((me :: os).filter isMem) mode carry G), none⟩ := by
  intro _ _ hnew
  simp only [withDec] at hnew ⊢
  obtain ⟨hk, v, hv, hv3, hvl⟩ := TC.bs_decideRet_new o _ mode carry G me.lab hnew
  left
  refine ⟨Or.inr hk, fun _ => ?_⟩
  have hv' := (List.mem_filter.mp hv).1
  rcases List.mem_cons.mp hv' with rfl | hvo
  · exact hv3
  · exact absurd hvl (hlab v hvo)

theorem TC.bs_oreg (deg : ℕ) (revN : ℕ → ℕ) (me : View) (ms : List View) (G : ℕ) :
    TC.BsOk me ⟨me.role, (decideDfs deg revN me ms G).oreg, none⟩ := by
  intro _ hs _
  right
  have h := sh_decRec_oreg deg revN me ms G
  simp only [decRec, List.cons.injEq] at h
  simp only at hs
  exact ⟨rfl, by rw [← TC.bs_decideDfs_oreg_stage deg revN me ms G]; exact hs, h.1, h.2.2.1⟩

theorem TC.bs_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hlab : ∀ v ∈ os, v.lab ≠ me.lab) :
    TC.BsOk me (stepMember deg revN me os) := by
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first
    | exact TC.bs_keep _ _
    | exact TC.bs_exec _
    | exact TC.bs_oreg _ _ _ _ _
    | exact TC.bs_ret _ _ hlab _ _ _ _
    | exact TC.bs_dfs _ _ _ _ _ (TC.bs_decideDfs_new _ _ _ _ _) rfl rfl
    | exact TC.bs_walk deg revN me os (by simpa using ‹(me.r.stage == 2) = true›)
    | exact TC.bs_stage_ne _ _ (by simp)

theorem TC.bs_stepSettled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.BsOk me (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · exact TC.bs_role1 _ _ rfl
  · split_ifs
    · exact TC.bs_dfs _ _ _ _ _ (TC.bs_decideDfs_new _ _ _ _ _) rfl rfl
    · exact TC.bs_role1 _ _ rfl
    · exact TC.bs_role1 _ _ rfl

theorem TC.bs_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) (hlab : ∀ v ∈ os, v.lab ≠ me.lab) :
    TC.BsOk me (step deg revN me os) := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · simp only [step, h]; exact TC.bs_stepSettled deg revN me os
  · simp only [step, h]; exact TC.bs_stepMember deg revN me os hlab
  · simp only [step, h]; exact TC.bs_stepMember deg revN me os hlab

/-! ## The run -/

theorem TC.bs_clamp_dkind (B : ℕ) (r : Reg) : (Reg.clamp B r).dkind = min r.dkind B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.bs_clamp_dnew (B : ℕ) (r : Reg) : (Reg.clamp B r).dnew = min r.dnew B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.bs_roleFin {x : ℕ} (h : x < rootedDs) : (roleFin x).val = x := by
  simp [roleFin, h]

/-- The co-located views of agent `i` carry the labels of the other agents. -/
theorem TC.bs_os_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    ∀ v ∈ sh_osOf (coLights (R.pos t) (R.lt t) i), v.lab ≠ (viewOf (R.lt t i)).lab := by
  intro v hv
  have hv' : v ∈ ((sh_osOf (coLights (R.pos t) (R.lt t) i) : List View) : Multiset View) :=
    Multiset.mem_coe.mpr hv
  rw [TC.osOf_coe] at hv'
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hv'
  unfold coLights at hm
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
  have ha' := (Finset.mem_filter.mp (Finset.mem_val.mp ha)).2.1
  simp only [viewOf, ARun.label_eq R t a, ARun.label_eq R t i, Option.getD_some]
  exact fun h => ha' (R.hlab h)

/-- **`BasicOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.basic_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.BasicOk R (t + 1) := by
  obtain ⟨hkk, hne, h3, h4⟩ := h.basic
  -- one agent at a time: the four facts at `t + 1`
  have key : ∀ i, (decode (R.lt (t + 1) i).reg).kk = k ∧ (R.lt (t + 1) i).mem.data.val ≠ 0 ∧
      (IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage = 4 →
        (decode (R.lt (t + 1) i).reg).dnew = R.lab i + 1 →
        ((decode (R.lt (t + 1) i).reg).dkind = 2 ∨ (decode (R.lt (t + 1) i).reg).dkind = 4 ∨
          (decode (R.lt (t + 1) i).reg).dkind = 5) ∧
        (((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) →
          (R.lt (t + 1) i).mem.data.val = 3)) := by
    intro i
    by_cases ha : i ∈ R.act t
    · have e := (R.hact t i ha).2
      have hrole : 1 ≤ (viewOf (R.lt t i)).role ∧ (viewOf (R.lt t i)).role ≤ 3 := by
        have := hne i
        have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
        exact ⟨by show 1 ≤ (R.lt t i).mem.data.val; omega,
          by show (R.lt t i).mem.data.val ≤ 3; omega⟩
      have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by
        simp [viewOf, ARun.label_eq R t i]
      have hB := TC.bs_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2
        (TC.bs_os_lab R t i)
      have hR := TC.bs_step_role (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2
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
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out at hB hR hreg hmem
      have hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg := by
        rw [e, sh_relabel_reg, hreg, decode_encode]
      have hrol : (R.lt (t + 1) i).mem.data.val = out.role := by
        rw [e, sh_relabel_mem, hmem]
        exact TC.bs_roleFin (by show out.role < 4; omega)
      have hlabk := R.hlabk i
      rw [hdec, hrol]
      simp only [finish, Reg.clamp_kk, sh_stage_clamp, TC.bs_clamp_dkind, TC.bs_clamp_dnew]
      refine ⟨by omega, by omega, fun hm hs hn => ?_⟩
      have hm' : out.role = 2 ∨ out.role = 3 := by
        unfold IsMember at hm; rw [hrol] at hm; exact hm
      have hs' : out.reg.stage = 4 := by omega
      have hn' : out.reg.dnew = (viewOf (R.lt t i)).lab + 1 := by
        rw [hlabi]
        by_contra hc
        rcases Nat.lt_or_ge out.reg.dnew (k + D + 8) with hlt | hge
        · rw [min_eq_left hlt.le] at hn; exact hc hn
        · rw [min_eq_right hge] at hn; omega
      rcases hB hm' hs' hn' with ⟨hk1, hk2⟩ | ⟨hro, hst, hk1, hn1⟩
      · refine ⟨?_, fun hk => hk2 ?_⟩
        · rcases hk1 with hk1 | hk1 | hk1 <;> rw [hk1] <;> omega
        · rcases hk with hk | hk
          · left
            rcases Nat.lt_or_ge out.reg.dkind (k + D + 8) with hlt | hge
            · rwa [min_eq_left hlt.le] at hk
            · rw [min_eq_right hge] at hk; omega
          · right
            rcases Nat.lt_or_ge out.reg.dkind (k + D + 8) with hlt | hge
            · rwa [min_eq_left hlt.le] at hk
            · rw [min_eq_right hge] at hk; omega
      · have hmt : IsMember R t i := by
          unfold IsMember; show (viewOf (R.lt t i)).role = 2 ∨ (viewOf (R.lt t i)).role = 3
          rw [← hro]; exact hm'
        have hn2 : (decode (R.lt t i).reg).dnew = R.lab i + 1 := by
          rw [← hlabi]; exact hn1 ▸ hn'
        have hc3 := h3 i hmt hst hn2
        have hk1' : out.reg.dkind = (decode (R.lt t i).reg).dkind := hk1
        rw [hk1']
        refine ⟨?_, fun hk => ?_⟩
        · rcases hc3 with hc | hc | hc <;> rw [hc] <;> omega
        · have hk' : (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 := by
            rcases hc3 with hc | hc | hc <;> rw [hc] at hk ⊢ <;> omega
          have := h4 i hmt hst hn2 hk'
          rw [hro]; exact this
    · have e := (R.hidle t i ha).2
      unfold IsMember
      rw [e]
      exact ⟨hkk i, hne i, fun hm hs hn => ⟨h3 i hm hs hn, h4 i hm hs hn⟩⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2.1, fun i hm hs hn => ((key i).2.2 hm hs hn).1,
    fun i hm hs hn hk => ((key i).2.2 hm hs hn).2 hk⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
