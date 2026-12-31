module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.Shared.DupClampEqSelf

@[expose] public section

/-!
# A full DFS group covers its batch of probes, and a resolved probe leads to a visited node (piece of hub task 3679)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Lemma 8, Alg. 2/4/5] (rule verification) | `macroMove_dfsStop_probe` | PROVED (from `TC.Cert`; rests on the open clause subtasks of `TC.cert_succ`) |
| (helper) a member in stage `DEC`, mode `0`, holds a DFS kind `1`, `2`, `3` or `6` | `dsp_KindOk`, `dsp_kind_succ`, `dsp_cert_kind` | PROVED |
| (helper) the views at a node, as a multiset of agents | `dsp_local_coe` | PROVED |
| (helper) the label ranks of a set of agents are `0, ..., card - 1` | `dsp_rank_surj` | PROVED (by `Shared.rank_surj`) |

At a full DFS group in stage RET (3), mode 0, at the node of the owner `o` of its head: every
index `idx` of the probe order with `o.r.ptr ≤ idx < o.r.ptr + gsz` is the job (`job = idx + 1`)
of some member at the node, and if that member's probe result resolves (`resolve` is `some`),
the probed neighbour through port `order[idx]` is visited. Model: fair SSYNC atomic LCM,
co-located lights only.

Proof: the traversal certificate `TC.Cert` holds at round `t` (`TC.cert_init`, `TC.cert_succ`),
together with `dsp_KindOk` (proved here by the same round induction).  A member in stage `DEC`
holds a DFS record that is not acknowledged (else `DecSyncOk` puts `i` in stage `0`), so
`DecCountOk` (or `GroupOk` when nobody is in `DEC`) gives `gsz` members in all; `hcnt` counts `gsz`
of them at the node in stages `3`/`4`, so every member is there.  The label ranks are
`0, ..., gsz - 1`, and `JobsExact` gives `job = ptr + rank + 1`; `ProbeOk` with `HomesOk` gives a
visited probed node, after `TC.resolve_perm` (unique anchors, `AnchorsOk` + `HomesOk`) replaces the
members at the node by all members.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Kinds of DFS-mode records in stage `DEC` -/

/-- A member in stage `DEC` (`4`) and mode `0` holds a DFS kind `1`, `2`, `3` or `6`. -/
def dsp_KindOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 → (decode (R.lt t j).reg).mode = 0 →
    (decode (R.lt t j).reg).dkind = 1 ∨ (decode (R.lt t j).reg).dkind = 2 ∨
      (decode (R.lt t j).reg).dkind = 3 ∨ (decode (R.lt t j).reg).dkind = 6

/-- What one step `o` of `me` does to the kind of a DFS-mode record in stage `DEC`. -/
def dsp_KsOk (me : View) (o : Out) : Prop :=
  (o.role = 2 ∨ o.role = 3) → o.reg.stage = 4 → o.reg.mode = 0 →
    (o.reg.dkind = 1 ∨ o.reg.dkind = 2 ∨ o.reg.dkind = 3 ∨ o.reg.dkind = 6) ∨
    (o.role = me.role ∧ me.r.stage = 4 ∧ o.reg.dkind = me.r.dkind ∧ o.reg.mode = me.r.mode)

theorem dsp_ks_keep (me : View) (m : Option ℕ) : dsp_KsOk me ⟨me.role, me.r, m⟩ :=
  fun _ hs _ => Or.inr ⟨rfl, hs, rfl, rfl⟩

theorem dsp_ks_stage_ne (me : View) (o : Out) (h : o.reg.stage ≠ 4) : dsp_KsOk me o :=
  fun _ hs => absurd hs h

theorem dsp_ks_role1 (me : View) (o : Out) (h : o.role = 1) : dsp_KsOk me o := by
  intro hr; omega

theorem dsp_decideDfs_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

theorem dsp_decideDfs_oreg_mode (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem dsp_ks_dfs (me : View) (ro : ℕ) (r : Reg) (m : Option ℕ) (d : Dec)
    (hd : d.kind = 1 ∨ d.kind = 2 ∨ d.kind = 3 ∨ d.kind = 6) (hk : r.dkind = d.kind) :
    dsp_KsOk me ⟨ro, r, m⟩ :=
  fun _ _ _ => Or.inl (by simp only; rw [hk]; exact hd)

theorem dsp_ks_oreg (deg : ℕ) (revN : ℕ → ℕ) (me : View) (ms : List View) (G : ℕ) :
    dsp_KsOk me ⟨me.role, (decideDfs deg revN me ms G).oreg, none⟩ := by
  intro _ hs _
  right
  have h := sh_decRec_oreg deg revN me ms G
  simp only [decRec, List.cons.injEq] at h
  simp only at hs
  exact ⟨rfl, by rw [← TC.bs_decideDfs_oreg_stage deg revN me ms G]; exact hs, h.1,
    dsp_decideDfs_oreg_mode deg revN me ms G⟩

theorem dsp_ks_exec (me : View) : dsp_KsOk me (execute me) := by
  intro hr hs _
  rcases sh_execute_cases me with h | h | h
  · omega
  · omega
  · right
    rcases TC.bs_execute_role me with h' | h'
    · omega
    · exact ⟨h', by rw [← h]; exact hs, by rw [h], by rw [h]⟩

theorem dsp_ks_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    dsp_KsOk me (walk deg revN me os) := by
  apply dsp_ks_stage_ne
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst]
  all_goals (split <;> simp [hst])

theorem dsp_ks_ret (me : View) (o : View) (ms : List View) (mode carry G : ℕ)
    (hm : ¬ (me.r.mode == 0) = true) :
    dsp_KsOk me ⟨me.role, withDec me.r (decideRet o ms mode carry G), none⟩ := by
  intro _ _ h0
  simp only [withDec] at h0
  simp [h0] at hm

theorem dsp_ks_stepMember (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    dsp_KsOk me (stepMember deg revN me os) := by
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first
    | exact dsp_ks_keep _ _
    | exact dsp_ks_exec _
    | exact dsp_ks_oreg _ _ _ _ _
    | exact dsp_ks_ret _ _ _ _ _ _ (by assumption)
    | exact dsp_ks_dfs _ _ _ _ _ (dsp_decideDfs_kind _ _ _ _ _) rfl
    | exact dsp_ks_walk deg revN me os (by simpa using ‹(me.r.stage == 2) = true›)
    | exact dsp_ks_stage_ne _ _ (by simp)

theorem dsp_ks_stepSettled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    dsp_KsOk me (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · exact dsp_ks_role1 _ _ rfl
  · split_ifs
    · exact dsp_ks_dfs _ _ _ _ _ (dsp_decideDfs_kind _ _ _ _ _) rfl
    · exact dsp_ks_role1 _ _ rfl
    · exact dsp_ks_role1 _ _ rfl

theorem dsp_ks_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) : dsp_KsOk me (step deg revN me os) := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · simp only [step, h]; exact dsp_ks_stepSettled deg revN me os
  · simp only [step, h]; exact dsp_ks_stepMember deg revN me os
  · simp only [step, h]; exact dsp_ks_stepMember deg revN me os

theorem dsp_clamp_mode (B : ℕ) (r : Reg) : (Reg.clamp B r).mode = min r.mode B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- **`dsp_KindOk` after one round**, from the certificate at round `t`. -/
theorem dsp_kind_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hK : dsp_KindOk R t) :
    dsp_KindOk R (t + 1) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  intro i hm hs hmo
  by_cases ha : i ∈ R.act t
  · have e := (R.hact t i ha).2
    have hrole : 1 ≤ (viewOf (R.lt t i)).role ∧ (viewOf (R.lt t i)).role ≤ 3 := by
      have := hne i
      have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
      exact ⟨by show 1 ≤ (R.lt t i).mem.data.val; omega,
        by show (R.lt t i).mem.data.val ≤ 3; omega⟩
    have hB := dsp_ks_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hrole.1 hrole.2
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
    unfold IsMember at hm
    rw [hrol] at hm
    rw [hdec] at hs hmo ⊢
    simp only [finish, sh_stage_clamp, dsp_clamp_mode, TC.bs_clamp_dkind] at hs hmo ⊢
    have hs' : out.reg.stage = 4 := by omega
    have hmo' : out.reg.mode = 0 := by omega
    rcases hB hm hs' hmo' with hk | ⟨hro, hst, hk, hmd⟩
    · rcases hk with hk | hk | hk | hk <;> rw [hk] <;> omega
    · have hvr : (viewOf (R.lt t i)).role = (R.lt t i).mem.data.val := rfl
      have hvg : (viewOf (R.lt t i)).r = decode (R.lt t i).reg := rfl
      rw [hvr] at hro
      rw [hvg] at hst hk hmd
      have hmt : IsMember R t i := by unfold IsMember; rw [← hro]; exact hm
      rcases hK i hmt hst (hmd ▸ hmo') with hk' | hk' | hk' | hk' <;> rw [hk, hk'] <;> omega
  · rw [(R.hidle t i ha).2] at hs hmo ⊢
    have hmt : IsMember R t i := by unfold IsMember at hm ⊢; rw [(R.hidle t i ha).2] at hm; exact hm
    exact hK i hmt hs hmo

/-- The certificate and `dsp_KindOk` on every round after a given start phase. -/
theorem dsp_cert_kind {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → (∃ home disc, TC.Cert R t home disc) ∧ dsp_KindOk R t := by
  classical
  have h0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, h0⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex h0
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit1 : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have key : ∀ t, Nat.find hex ≤ t → (∃ home disc, TC.Cert R t home disc) ∧ dsp_KindOk R t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨⟨_, _, TC.cert_init R hroot hpre hinit1⟩, ?_⟩
      intro j _ hs _
      exfalso
      have e : (decode (R.lt (Nat.find hex) j).reg).stage =
          (viewOf (R.lt (Nat.find hex) j)).r.stage := rfl
      rw [e, hinit1.2 j] at hs
      split_ifs at hs
    | succ t ht ih =>
      obtain ⟨⟨home, disc, h⟩, hk⟩ := ih
      exact ⟨⟨_, _, TC.cert_succ R hroot hinit1 ht h⟩, dsp_kind_succ R h hk⟩
  exact fun t ht => key t (le_trans hle ht)

/-! ## Counting at a node, ranks -/

/-- The views at the node of `i` that pass `q`, as the agents at that node passing `q`. -/
theorem dsp_local_coe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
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

/-- The ranks of the labels of a set of agents are `0, ..., card - 1`. -/
theorem dsp_rank_surj {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℕ) (hf : Function.Injective f) :
    ∀ r < S.card, ∃ m ∈ S, (S.filter (fun j => f j < f m)).card = r :=
  MobilityMatters.Survey.Dispersion.Shared.rank_surj S f hf

open Classical in
theorem macroMove_dfsStop_probe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry))
    (howner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1))
    {t : ℕ} (ht : t0 ≤ t)
    (hprior : ∀ s, t0 ≤ s → s ≤ t → ∀ j, IsMember R s j →
      (decode (R.lt s j).reg).stage = 4 →
      (decode (R.lt s j).reg).dkind ≠ 6 ∧
      ((decode (R.lt s j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt s j).reg).dport < D,
          (decode (R.lt s j).reg).dport < R.G.degree (R.pos s j) ∧
            R.G.nbr (R.pos s j) ⟨(decode (R.lt s j).reg).dport, hp⟩ ≠ R.pos s j))
    (i : Fin k) (hmem : IsMember R t i) (hst : (decode (R.lt t i).reg).stage = 3)
    (hmode : (decode (R.lt t i).reg).mode = 0) (o : View)
    (ho : (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).find?
      (fun v => v.lab == (decode (R.lt t i).reg).head && (v.role == 1 || isMem v)) = some o)
    (hcnt : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length = (decode (R.lt t i).reg).gsz) :
    ∀ idx, o.r.ptr ≤ idx → idx < o.r.ptr + (decode (R.lt t i).reg).gsz →
      idx < (probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o.r).length →
      ∃ m ∈ (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem,
        m.r.job = idx + 1 ∧
        ((resolve ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem)
            m).isSome = true →
          TC.Visited R t (TC.mvP R.G (R.pos t i)
            ((probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) o.r).getD idx 0))) := by
  clear hbasic hgroup howner
  intro idx h1 h2 h3
  obtain ⟨⟨home, disc, hC⟩, hK⟩ := dsp_cert_kind R hroot hinit t ht
  -- the owner `a` of the head, at the node of `i`
  have hoMem := List.mem_of_find?_eq_some ho
  have hoP := List.find?_some ho
  obtain ⟨a, -, rfl⟩ : ∃ a, R.pos t a = R.pos t i ∧ viewOf (R.lt t a) = o := by
    rcases List.mem_cons.mp hoMem with rfl | hv
    · exact ⟨i, rfl, rfl⟩
    · have hco : o ∈ (coLights (R.pos t) (R.lt t) i).map viewOf := by
        rw [← TC.osOf_coe]; exact hv
      obtain ⟨mm, hmm, rfl⟩ := Multiset.mem_map.mp hco
      unfold coLights at hmm
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hmm
      exact ⟨a, (Finset.mem_filter.mp (Finset.mem_val.mp ha)).2.2, rfl⟩
  have hvr : (viewOf (R.lt t a)).r = decode (R.lt t a).reg := rfl
  rw [hvr] at h1 h2 h3 ⊢
  have hlab_a : R.lab a = (decode (R.lt t i).reg).head := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hoP
    have := hoP.1
    simpa only [viewOf, ARun.label_eq R t a, Option.getD_some] using this
  have hhome : home a = R.pos t i := by
    obtain ⟨o', ho', _, hh⟩ := hC.mode.1 i hmem hmode
    obtain rfl : o' = a := R.hlab (ho'.trans hlab_a.symm)
    simpa [TC.baseOf, hst] using hh
  -- a member in stage `DEC`: same mode and head, not acknowledged, and `gsz` members in all
  have h4 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 →
      (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = (decode (R.lt t i).reg).head ∧ ¬ TC.Acked R t j ∧
      (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t i).reg).gsz := by
    intro j hj hj4
    have hk6 := (hprior t ht le_rfl j hj hj4).1
    have hsi : (decode (R.lt t i).reg).stage ≠ 4 := by omega
    rcases hC.group.2.2.1 j i hj hmem hj4 hsi hk6 with ⟨hg, hmo, hhd, -⟩ | ⟨h0, -⟩
    · have hmj : (decode (R.lt t j).reg).mode = 0 := hmo.symm.trans hmode
      have hdfs : TC.DfsRec R t j := by
        refine ⟨hj, hj4, hmj, ?_⟩
        rcases hK j hj hj4 hmj with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h hk6
      have hna : ¬ TC.Acked R t j := fun hack => by
        have := (hC.dsync.2 j hdfs hack i hmem hsi).1
        omega
      exact ⟨hmj, hhd.symm, hna, by rw [(hC.count j hdfs).2 hna]; exact hg.symm⟩
    · omega
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t i).reg).gsz := by
    by_cases hex : ∃ j, IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4
    · obtain ⟨j, hj, hj4⟩ := hex
      exact (h4 j hj hj4).2.2.2
    · push Not at hex
      exact hC.group.2.2.2 hex i hmem
  -- the members at the node in stages `3`/`4` are `gsz`, so they are all the members
  have hqi : (fun v : View => [3, 4].contains v.r.stage && isMem v) (viewOf (R.lt t i)) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_, (TC.isMem_viewOf _).mpr hmem⟩
    show ([3, 4] : List ℕ).contains (decode (R.lt t i).reg).stage = true
    rw [hst]; rfl
  have hlen : (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      (fun v : View => [3, 4].contains v.r.stage && isMem v) (viewOf (R.lt t j)) = true)).card =
      (decode (R.lt t i).reg).gsz := by
    rw [← hcnt, List.filter_filter]
    have := congrArg Multiset.card
      (dsp_local_coe R t i (fun v : View => [3, 4].contains v.r.stage && isMem v) hqi)
    rw [Multiset.coe_card, Multiset.card_map, Finset.card_val] at this
    exact this.symm
  have hall : ∀ j, IsMember R t j → R.pos t j = R.pos t i ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4) := by
    have hsub : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
        (fun v : View => [3, 4].contains v.r.stage && isMem v) (viewOf (R.lt t j)) = true) ⊆
        Finset.univ.filter (fun j => IsMember R t j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
      exact (TC.isMem_viewOf _).mp hj.2.2
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hlen])
    intro j hj
    have hj' : j ∈ Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
        (fun v : View => [3, 4].contains v.r.stage && isMem v) (viewOf (R.lt t j)) = true) := by
      rw [heq]; simpa using hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj'
    refine ⟨hj'.1, ?_⟩
    have hc := hj'.2.1
    change ([3, 4] : List ℕ).contains (decode (R.lt t j).reg).stage = true at hc
    simpa using hc
  -- the member of rank `idx - ptr`
  obtain ⟨m, hmS, hrank⟩ := dsp_rank_surj (Finset.univ.filter (fun j => IsMember R t j)) R.lab
    R.hlab (idx - (decode (R.lt t a).reg).ptr) (by omega)
  rw [Finset.filter_filter] at hrank
  have hm : IsMember R t m := (Finset.mem_filter.mp hmS).2
  obtain ⟨hpm, hsm⟩ := hall m hm
  have hmx : (decode (R.lt t m).reg).mode = 0 ∧
      (decode (R.lt t m).reg).head = (decode (R.lt t i).reg).head ∧
      ((decode (R.lt t m).reg).stage = 3 ∨
        ((decode (R.lt t m).reg).stage = 4 ∧ ¬ TC.Acked R t m)) := by
    rcases hsm with h3' | h4'
    · obtain ⟨-, hmo, hhd, -⟩ := hC.group.1 i m hmem hm (by omega) (by omega)
      exact ⟨hmo.symm.trans hmode, (hhd hmode).symm, Or.inl h3'⟩
    · obtain ⟨a1, a2, a3, -⟩ := h4 m hm h4'
      exact ⟨a1, a2, Or.inr ⟨h4', a3⟩⟩
  obtain ⟨hmm, hhm, hs34⟩ := hmx
  have hlam : R.lab a = (decode (R.lt t m).reg).head := hlab_a.trans hhm.symm
  have hsm' : (decode (R.lt t m).reg).stage = 1 ∨ (decode (R.lt t m).reg).stage = 2 ∨
      (decode (R.lt t m).reg).stage = 3 ∨
      ((decode (R.lt t m).reg).stage = 4 ∧ ¬ TC.Acked R t m) := Or.inr (Or.inr hs34)
  have hjob := (hC.jobx m a hm hmm hsm' hlam).1
  rw [hhome, hrank] at hjob
  have hjob' : (decode (R.lt t m).reg).job = idx + 1 := by
    have := hjob (by omega)
    omega
  have hmL : viewOf (R.lt t m) ∈
      (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem := by
    rw [← Multiset.mem_coe, dsp_local_coe R t i isMem ((TC.isMem_viewOf _).mpr hmem)]
    exact Multiset.mem_map.mpr ⟨m, Finset.mem_val.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hpm, (TC.isMem_viewOf _).mpr hm⟩), rfl⟩
  refine ⟨viewOf (R.lt t m), hmL, hjob', fun hres => ?_⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hres
  -- the members at the node are all the members, up to order
  have hS : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ isMem (viewOf (R.lt t j)) = true) =
      Finset.univ.filter (fun j => IsMember R t j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact (TC.isMem_viewOf _).mp h
    · intro h; exact ⟨(hall j h).1, (TC.isMem_viewOf _).mpr h⟩
  have hperm : ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).Perm
      (TC.allMs R t) := by
    apply Multiset.coe_eq_coe.mp
    rw [dsp_local_coe R t i isMem ((TC.isMem_viewOf _).mpr hmem), hS]
    unfold TC.allMs
    rw [← Multiset.map_coe, Finset.coe_toList]
  -- helper anchors are unique (`AnchorsOk`, `HomesOk`)
  have member (v : View)
      (hv : v ∈ (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem) :
      ∃ j, IsMember R t j ∧ v = viewOf (R.lt t j) := by
    obtain ⟨hv, hm⟩ := List.mem_filter.mp hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨i, hmem, rfl⟩
    have hco : v ∈ (coLights (R.pos t) (R.lt t) i).map viewOf := by
      rw [← TC.osOf_coe]; exact hv
    obtain ⟨mm, hmem', rfl⟩ := Multiset.mem_map.mp hco
    unfold coLights at hmem'
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hmem'
    exact ⟨j, (TC.isMem_viewOf _).mp hm, rfl⟩
  have back (v : Fin n) (q : ℕ) (hq : q < R.G.degree v) :
      TC.mvP R.G (TC.mvP R.G v q) (sh_revOf (R.G.rev v) q) = v := by
    have hd := lt_of_lt_of_le hq (R.G.degree_le v)
    let p : Fin D := ⟨q, hd⟩
    simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
    rw [dite_eq_left (R.G.rev v p).isLt]
    exact R.G.rev_spec v p hq
  have anchor (j : Fin k) (hj : (R.lt t j).mem.data.val = 3)
      (hf : 2 ≤ (decode (R.lt t j).reg).fLab) :
      ∃ b, R.lab b + 2 = (decode (R.lt t j).reg).fLab ∧
        TC.mvP R.G (home b) (decode (R.lt t j).reg).aPort = home j := by
    obtain ⟨hq, hr, b, _, hl, hb⟩ := (hC.anchors j (Or.inr hj)).1 hf
    exact ⟨b, hl, by rw [hb, hr]; exact back _ _ hq⟩
  have hA : ∀ u ∈ (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem,
      ∀ w ∈ (viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem,
      u.role = 3 → w.role = 3 → 2 ≤ u.r.fLab → u.r.fLab = w.r.fLab → u.r.aPort = w.r.aPort →
      u = w := by
    intro u hu w hw ru rw' hf he hp
    obtain ⟨j1, _, rfl⟩ := member u hu
    obtain ⟨j2, _, rfl⟩ := member w hw
    obtain ⟨x, hx, hxi⟩ := anchor j1 ru hf
    obtain ⟨y, hy, hyj⟩ := anchor j2 rw' (he ▸ hf)
    change (decode (R.lt t j1).reg).fLab = (decode (R.lt t j2).reg).fLab at he
    change (decode (R.lt t j1).reg).aPort = (decode (R.lt t j2).reg).aPort at hp
    obtain rfl : x = y := R.hlab (by omega)
    rw [hp] at hxi
    rw [hC.homes.1 j1 j2 (Or.inr (Or.inl ru)) (Or.inr (Or.inl rw')) (hxi.symm.trans hyj)]
  rw [TC.resolve_perm hperm hA] at hl
  have hs3 : (decode (R.lt t m).reg).stage = 3 ∨
      ((decode (R.lt t m).reg).stage = 4 ∧ ¬ TC.Acked R t m) := hs34
  obtain ⟨b, hb13, -, hbh⟩ := (hC.probe m a hm hmm hs3 (by omega) hlam).2 l hl
  rw [hhome, hjob', Nat.add_sub_cancel] at hbh
  have hv := hC.homes.2.1 b hb13
  rw [hbh] at hv
  exact hv

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
