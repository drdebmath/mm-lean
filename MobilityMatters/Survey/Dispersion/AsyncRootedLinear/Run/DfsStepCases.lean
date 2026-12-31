module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsMacro
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsPreorder

@[expose] public section

/-!
# Runs of `rootedRule`: the three outcomes of one DFS macro-step (hub task 3608 split)

Between a DFS barrier at `t` (after the start phase) and the next DFS barrier entered at `t'`
the group took exactly one decision of `decideDfs` (Alg. 2/4/5) and executed it:

* **forward** (kind `2`): the designated unsettled agent (minimum label, `dnew`) settled at the
  probed unvisited node: one unsettled agent fewer; it is the owner of the new head, its `par`
  is the old head `+ 1` (written in stage `RET`, kept by `homeOnly`); the old owner's `ptr`
  becomes `i + 1 > ptr` (`i` = least unvisited probed entry, `≥ ptr`), the new owner had and
  keeps `ptr = loop0 = 0`; nothing else changes a pointer;
* **backtrack** (kind `3`): the head moves to `par - 1` of the owner of the old head (settled or
  travelling with the group, never unsettled; `hasPar`), nobody settles, pointers kept (a vacating
  owner keeps its `ptr`/`loop0` as a helper);
* **batch** (kind `1`): the head stays, nobody settles; either `ptr := ptr + G` with
  `G = gsz = memberCount t` (C2), or `loopFound` (`loop0 : 0 → 1`, `ptr := 1`): the gain is at least
  `(2k + 3) - (k + 1) ≥ k ≥ memberCount t` by `dfsBarrier_bounds` (the clamp `kk + D + 8` does not
  bite: `ptr + G ≤ 2k + 1`).

The decision `6` (stop) never leads to a new barrier; a decision with `mode' = 1` (the last
unsettled agent settles) leads to a Retrace barrier, and no DFS barrier follows a Retrace barrier
(no rule sets `mode := 0` again), so neither occurs between `t` and `t'`.

| source | Lean name | status |
|---|---|---|
| (definition) the head of the group at round `t` | `headOf` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 2, 4, 5 (one DFS step), Thm 2 p. 19, for `rootedRule` | `dfsBarrier_cases` | PROVED here (the batch `loopFound` case uses `dfsBarrier_ptr_le` (#3668), which uses `macroInv_run` (#3456); both sorry-free at the 21 Dec build) |

Proof (`DSC.cases_core`, over one barrier interval with the certificate `TC.Cert` at every round):
(A) `DSC.Pre`: until the owner `o` of the head flips its tick nothing changes but the members' own
progress; (B) `DSC.ack_round`/`DSC.after_ack`: the flip is the acknowledgement of the common
record of the whole group, all in `DEC` at `o`'s node; (C) `DSC.Stuck`: a stop record or a record
leaving DFS mode is never followed by a DFS barrier; (D) `DSC.Post`: otherwise the members execute
the record and none leaves stage `0` before `t'` (`DSC.no_advance`), which gives the three outcomes.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
/-- The head of the group at round `t`: the `head` field of some member (`0` without members).
At a DFS barrier all members agree on it (C2, `Run/MacroGroup.lean`). -/
noncomputable def headOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : ℕ :=
  if h : ∃ i, IsMember R t i then (decode (R.lt t (Classical.choose h)).reg).head else 0

theorem DSC.roleFin_two {x : ℕ} (h : (roleFin x).val = 2) : x = 2 := by
  unfold roleFin at h
  split at h
  · simpa using h
  · simp at h

/-- A member that is not a helper writes `loop0` unchanged or `0`. -/
theorem DSC.member_loop0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hr : me.role ≠ 3) :
    (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∨
      (stepMember deg revN me os).reg.loop0 = 0 := by
  unfold stepMember
  dsimp only
  split
  · rw [walk_loop0]; exact Or.inl rfl
  split
  · split
    all_goals (repeat' split)
    all_goals first
      | (rw [execute_loop0]; exact Or.inl rfl)
      | (exact Or.inl rfl)
      | (exact Or.inr rfl)
      | (exfalso; simp_all; done)
      | (left; simp only [push, setS_loop0])
  · split
    · exact Or.inl rfl
    · split
      all_goals (repeat' split)
      all_goals first
        | (rw [execute_loop0]; exact Or.inl rfl)
        | (exact Or.inl rfl)

/-- One activation: an agent that comes out unsettled has `ptr = loop0 = 0`. -/
theorem DSC.step_two (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hme : me.role = 2 → me.r.ptr = 0 ∧ me.r.loop0 = 0)
    (h : (step deg revN me os).role = 2) :
    (step deg revN me os).reg.ptr = 0 ∧ (step deg revN me os).reg.loop0 = 0 := by
  rcases Nat.lt_or_ge me.role 4 with h4 | h4
  · interval_cases hm : me.role
    · revert h
      simp only [step, hm]
      unfold stepInit
      dsimp only
      split <;> simp
    · rw [DP.step_eq1 hm] at h ⊢
      rcases stepSettled_role deg revN me os with h' | h' <;> omega
    · rw [DP.step_eq23 (Or.inl hm)] at h ⊢
      obtain ⟨hp, hl⟩ := hme rfl
      refine ⟨?_, ?_⟩
      · rcases DP.member_ptr deg revN me os with h' | h' | h'
        · rw [h', hp]
        · exact h'
        · omega
      · rcases DSC.member_loop0 deg revN me os (by omega) with h' | h'
        · rw [h', hl]
        · exact h'
    · rw [DP.step_eq23 (Or.inr hm)] at h
      rcases stepMember_role deg revN me os with h' | h' <;> omega
  · have : step deg revN me os = ⟨me.role, me.r, none⟩ := by
      unfold step; split <;> first | omega | rfl
    rw [this] at h ⊢
    simp only at h
    omega

/-- **Unsettled agents carry no pointer**: on every round, an agent of role `2` has
`ptr = 0` and `loop0 = 0` (it starts with an empty register, and only owners write pointers). -/
theorem DSC.unsettled_ptr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, (R.lt t i).mem.data.val = 2 →
      (decode (R.lt t i).reg).ptr = 0 ∧ (decode (R.lt t i).reg).loop0 = 0
  | 0, i, _ => by rw [R.hlt0 i]; simp [rootedInit, decode_encode]
  | t + 1, i, h2 => by
    have ih := DSC.unsettled_ptr R t i
    by_cases h : i ∈ R.act t
    · rw [(R.hact t i h).2] at h2 ⊢
      simp only [rootedRule, decode_encode] at h2 ⊢
      have hs := DSC.step_two (R.G.degree (R.pos t i))
        (fun q => if h : q < D then (R.G.rev (R.pos t i) ⟨q, h⟩).val else 0)
        (viewOf (R.lt t i)) (((coLights (R.pos t) (R.lt t) i).map toKey).sort (· ≤ ·) |>.map fromKey)
        ih (DSC.roleFin_two h2)
      refine ⟨?_, ?_⟩
      · rw [(DP.fin_ptr rfl).1, hs.1]; simp
      · rw [(DP.fin_ptr rfl).2.1, hs.2]; simp
    · rw [(R.hidle t i h).2] at h2 ⊢; exact ih h2

/-! ## Generic facts about one round -/

/-- Certificate from any `InitState`: thin application of the canonical
`cert_of_init` in `Run/DfsMacroUnsettled.lean`. -/
theorem DSC.cert_of_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc :=
  fun t ht => MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.cert_of_init R hroot hinit t ht

theorem DSC.act_reg {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : i ∈ R.act t) :
    decode (R.lt (t + 1) i).reg =
      finish D (teamSize (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)))
        (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
          (sh_osOf (coLights (R.pos t) (R.lt t) i))).reg := by
  have h := congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2
  rw [h, sh_relabel_reg, sh_rule_reg, decode_encode]

theorem DSC.act_role {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : i ∈ R.act t) :
    (R.lt (t + 1) i).mem.data =
      roleFin (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).role := by
  have h := congrArg (fun m : AMem rootedDs D => m.mem.data) (R.hact t i hi).2
  rw [h, sh_relabel_mem, sh_rule_role]

theorem DSC.act_pos {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : i ∈ R.act t) :
    R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D
      (step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i))).move) := by
  rw [(R.hact t i hi).1]
  rfl

theorem DSC.viewOf_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) : (viewOf (R.lt t i)).lab = R.lab i := by
  simp [viewOf, ARun.label_eq R t i]

theorem DSC.viewOf_mem_os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {i j : Fin k} (hne : j ≠ i) (hpos : R.pos t j = R.pos t i) :
    viewOf (R.lt t j) ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) := by
  rw [mem_os]
  refine ⟨R.lt t j, ?_, rfl⟩
  unfold coLights
  exact Multiset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hpos⟩, rfl⟩

/-- A view of the list an agent reads is the view of an agent at its node. -/
theorem DSC.mem_list {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) {v : View} (hv : v ∈ viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)) :
    ∃ a, R.pos t a = R.pos t w ∧ v = viewOf (R.lt t a) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨w, rfl, rfl⟩
  · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t w v hv
    exact ⟨a, hpa, rfl⟩

/-- The owner search of a member finds the agent of the searched label at its node. -/
theorem DSC.find_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (L : ℕ) (P : View → Bool) {ov : View}
    (hf : (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).find?
      (fun v => v.lab == L && P v) = some ov) :
    ∃ a, R.pos t a = R.pos t w ∧ R.lab a = L ∧ ov = viewOf (R.lt t a) ∧ P ov = true := by
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨a, hpa, rfl⟩ := DSC.mem_list R t w hm
  exact ⟨a, hpa, by rw [← DSC.viewOf_lab R t a]; exact hp.1, rfl, hp.2⟩

theorem DSC.find_some {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w a : Fin k) (L : ℕ) (P : View → Bool) (hpa : R.pos t a = R.pos t w) (hla : R.lab a = L)
    (hP : P (viewOf (R.lt t a)) = true) :
    (viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).find?
      (fun v => v.lab == L && P v) ≠ none := by
  intro hn
  rw [List.find?_eq_none] at hn
  have hmem : viewOf (R.lt t a) ∈ viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w) := by
    by_cases haw : a = w
    · subst haw; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (DSC.viewOf_mem_os R t haw hpa)
  have := hn _ hmem
  simp only [Bool.and_eq_true, beq_iff_eq, DSC.viewOf_lab, hla, hP, and_true, not_true] at this

/-- The fields of a written register, capped at `kk + D + 8`. -/
theorem DSC.fin (D kk : ℕ) (r : Reg) :
    (finish D kk r).ptr = min r.ptr (kk + D + 8) ∧ (finish D kk r).loop0 = min r.loop0 (kk + D + 8) ∧
    (finish D kk r).par = min r.par (kk + D + 8) ∧ (finish D kk r).tick = min r.tick (kk + D + 8) ∧
    (finish D kk r).stage = min r.stage (kk + D + 8) ∧ (finish D kk r).mode = min r.mode (kk + D + 8) ∧
    (finish D kk r).head = min r.head (kk + D + 8) ∧ (finish D kk r).gsz = min r.gsz (kk + D + 8) ∧
    (finish D kk r).dkind = min r.dkind (kk + D + 8) ∧ (finish D kk r).dnew = min r.dnew (kk + D + 8) ∧
    (finish D kk r).dhead = min r.dhead (kk + D + 8) ∧ (finish D kk r).dmode = min r.dmode (kk + D + 8) ∧
    (finish D kk r).dtgt = min r.dtgt (kk + D + 8) := by
  cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem DSC.fin_self (D : ℕ) (r : Reg) (h : ∀ x ∈ r.toList, x ≤ r.kk + D + 8) :
    finish D r.kk r = r := by
  unfold finish
  have e : ({ r with kk := r.kk } : Reg) = r := rfl
  rw [e]
  unfold Reg.clamp
  rw [sh_map_min_self _ _ h, Reg.ofList_toList]

theorem DSC.teamSize_eq {me : View} (os : List View) (h : me.role ≠ 0) : teamSize me os = me.r.kk := by
  unfold teamSize
  simp [h]

/-- An activation that returns the agent's own role and register leaves its light unchanged. -/
theorem DSC.keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ} {i : Fin k}
    (hi : i ∈ R.act t) (h0 : (R.lt t i).mem.data.val ≠ 0) (m : Option ℕ)
    (hs : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
        (sh_osOf (coLights (R.pos t) (R.lt t) i)) = ⟨(R.lt t i).mem.data.val, decode (R.lt t i).reg, m⟩) :
    decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg ∧
      (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
      (m = none → R.pos (t + 1) i = R.pos t i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DSC.act_reg R hi, hs, DSC.teamSize_eq _ h0]
    exact DSC.fin_self D _ (sh_run_selfOk R t i)
  · rw [DSC.act_role R hi, hs]
    have : (R.lt t i).mem.data.val < rootedDs := (R.lt t i).mem.data.isLt
    simp [roleFin, this]
  · intro hm
    rw [DSC.act_pos R hi, hs, hm]
    rfl

/-- No agent becomes unsettled after the start phase. -/
theorem DSC.no_new_two {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0) (u : ℕ) (hu : t0 ≤ u) (j : Fin k)
    (h2 : (R.lt (u + 1) j).mem.data.val = 2) : (R.lt u j).mem.data.val = 2 := by
  by_cases ha : j ∈ R.act u
  · obtain ⟨-, h1, h3⟩ := basic_run R hinit u hu j
    have hr := congrArg Fin.val (DSC.act_role R ha)
    rw [h2] at hr
    have hv : (viewOf (R.lt u j)).role = (R.lt u j).mem.data.val := rfl
    by_contra hne
    obtain h | h : (R.lt u j).mem.data.val = 1 ∨ (R.lt u j).mem.data.val = 3 := by omega
    · rw [DP.step_eq1 (by rw [hv, h])] at hr
      rcases stepSettled_role (R.G.degree (R.pos u j)) (sh_revOf (R.G.rev (R.pos u j)))
        (viewOf (R.lt u j)) (sh_osOf (coLights (R.pos u) (R.lt u) j)) with e | e <;>
        rw [e] at hr <;> simp [roleFin, rootedDs] at hr
    · rw [DP.step_eq23 (Or.inr (by rw [hv, h]))] at hr
      rcases stepMember_role (R.G.degree (R.pos u j)) (sh_revOf (R.G.rev (R.pos u j)))
        (viewOf (R.lt u j)) (sh_osOf (coLights (R.pos u) (R.lt u) j)) with e | e <;>
        rw [e] at hr <;> simp [roleFin, rootedDs, hv, h] at hr
  · rw [(R.hidle u j ha).2] at h2; exact h2

theorem DSC.no_new_two_iter {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0) (t : ℕ) (ht : t0 ≤ t) :
    ∀ u, t ≤ u → ∀ j, (R.lt u j).mem.data.val = 2 → (R.lt t j).mem.data.val = 2 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun _ h => h
  | succ u hu ih => exact fun j h => ih j (DSC.no_new_two R hinit u (by omega) j h)

theorem DSC.decRec_eq {r1 r2 : Reg} (h : decRec r1 = decRec r2) :
    r1.dkind = r2.dkind ∧ r1.dport = r2.dport ∧ r1.dnew = r2.dnew ∧ r1.dtgt = r2.dtgt ∧
      r1.dG = r2.dG ∧ r1.dhead = r2.dhead ∧ r1.dmode = r2.dmode ∧ r1.dcarry = r2.dcarry := by
  simpa [decRec] using h
/-! ## The DFS decision, kind by kind -/

theorem DSC.dd_tick (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.tick = 1 - o.r.tick := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DSC.dd_par (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.par = o.r.par := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DSC.dd_k1 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 1) :
    (decideDfs deg revN o ms G).head' = o.lab ∧ (decideDfs deg revN o ms G).new = 0 ∧
      (((decideDfs deg revN o ms G).oreg.ptr = o.r.ptr + G ∧
          (decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 ∧
          o.r.ptr + G < (probeOrder deg revN o.r).length) ∨
        ((decideDfs deg revN o ms G).oreg.ptr = 1 ∧ (decideDfs deg revN o ms G).oreg.loop0 = 1 ∧
          o.r.loop0 = 0)) := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · rename_i hlf
    subst d
    simp only [Bool.and_eq_true, beq_iff_eq] at hlf
    refine ⟨rfl, rfl, Or.inr ⟨?_, ?_, hlf.1⟩⟩ <;> split <;> rfl
  · split at hd
    · split at hd
      · split at hd <;> subst d <;> simp at hk
      · rename_i hlen
        subst d
        exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, by omega⟩⟩
    · subst d; simp at hk

theorem DSC.dd_k2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) :
    (decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 ∧
      (∃ m ∈ ms, 0 < m.r.job ∧ (decideDfs deg revN o ms G).oreg.ptr = m.r.job) ∧
      (decideDfs deg revN o ms G).new = (decideDfs deg revN o ms G).head' + 1 ∧
      ((decideDfs deg revN o ms G).mode' = 0 →
        ∃ m ∈ ms, m.role = 2 ∧ m.lab = (decideDfs deg revN o ms G).head') :=
  DPO.dd_k2 deg revN o ms G hk

theorem DSC.dd_k3 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 3) :
    (decideDfs deg revN o ms G).new = 0 ∧ (decideDfs deg revN o ms G).head' + 1 = o.r.par ∧
      (decideDfs deg revN o ms G).oreg.ptr = o.r.ptr ∧
      (decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 :=
  DPO.dd_k3 deg revN o ms G hk

theorem DSC.dd_k6 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 6) :
    (decideDfs deg revN o ms G).oreg.ptr = o.r.ptr ∧
      (decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d; simp at hk
  · split at hd
    · split at hd
      · split at hd
        · subst d; simp at hk
        · subst d; exact ⟨rfl, rfl⟩
      · subst d; simp at hk
    · subst d; simp at hk
/-! ## One step of a member, stage by stage -/

/-- The fields a member keeps in stages `0`-`2`. -/
def DSC.LowOk (me : View) (out : Out) : Prop :=
  out.role = me.role ∧ out.reg.stage ≠ 4 ∧ out.reg.ptr = me.r.ptr ∧ out.reg.loop0 = me.r.loop0 ∧
    out.reg.par = me.r.par ∧ out.reg.tick = me.r.tick ∧ out.reg.mode = me.r.mode ∧
    out.reg.head = me.r.head ∧ out.reg.gsz = me.r.gsz ∧
    (out.reg.stage = 0 → me.r.stage = 0 ∧ out.move = none)

theorem DSC.push_f (r : Reg) (q : ℕ) :
    (push r q).ptr = r.ptr ∧ (push r q).loop0 = r.loop0 ∧ (push r q).par = r.par ∧
      (push r q).tick = r.tick ∧ (push r q).mode = r.mode ∧ (push r q).head = r.head ∧
      (push r q).gsz = r.gsz ∧ (push r q).stage = r.stage := by
  unfold push setS
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DSC.walk_low (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    DSC.LowOk me (walk deg revN me os) := by
  unfold walk DSC.LowOk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, setS, hst]
  all_goals (split <;> simp [hst])

theorem DSC.mem_low (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage ≤ 2)
    (hm : me.r.mode = 0) : DSC.LowOk me (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact DSC.walk_low deg revN me os h2
  · have hs' : me.r.stage = 0 ∨ me.r.stage = 1 := by omega
    simp only [stepMember, h2, hm, beq_iff_eq, ite_true, ite_false]
    rcases hs' with h0 | h1
    · simp only [h0]
      split
      all_goals first
        | (exfalso; omega)
        | ((try split_ifs) <;> simp [DSC.LowOk, clearScout, h0])
    · simp only [h1]
      split
      all_goals ((try split_ifs) <;> simp [DSC.LowOk, DSC.push_f, h1, hm])
theorem DSC.mem3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 3) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.r.mode = 0 ∧ ∃ ov, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) =
        some ov ∧
      (stepMember deg revN me os).role = me.role ∧ (stepMember deg revN me os).move = none ∧
      (stepMember deg revN me os).reg.stage = 4 ∧
      decRec (stepMember deg revN me os).reg =
        decRec (withDec me.r (decideDfs deg revN ov ((me :: os).filter isMem) me.r.gsz)) ∧
      (stepMember deg revN me os).reg.mode = me.r.mode ∧
      (stepMember deg revN me os).reg.head = me.r.head ∧
      (stepMember deg revN me os).reg.gsz = me.r.gsz ∧
      (((stepMember deg revN me os).reg.ptr = me.r.ptr ∧
          (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∧
          (stepMember deg revN me os).reg.par = me.r.par ∧
          (stepMember deg revN me os).reg.tick = me.r.tick) ∨
        ((decideDfs deg revN ov ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
          me.lab + 1 = (decideDfs deg revN ov ((me :: os).filter isMem) me.r.gsz).new ∧
          (stepMember deg revN me os).reg.ptr = 0 ∧ (stepMember deg revN me os).reg.loop0 = 0))) := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  by_cases hm : me.r.mode = 0
  · have hm' : (me.r.mode == 0) = true := by simp [hm]
    rcases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with _ | ov
    · left
      simp only [stepMember, h2, hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
    · simp only [stepMember, h2, hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
      split
      · split
        · next hd =>
          right
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          exact ⟨hm, ov, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hd.1, hd.2, rfl, rfl⟩⟩
        · right
          exact ⟨hm, ov, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · left; rfl
  · left
    have hm' : (me.r.mode == 0) = false := by simp [hm]
    simp only [stepMember, h2, hm', Bool.false_eq_true, ite_false]; simp only [hs]
    split
    · rfl
    · rfl

theorem DSC.mem4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hm : me.r.mode = 0) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.lab = me.r.head ∧ me.role = 3 ∧ me.r.tick ≠ me.r.dtgt ∧
      stepMember deg revN me os =
        ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩) ∨
    (stepMember deg revN me os = execute me ∧
      ((me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = none ∨
        ∃ ov, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some ov ∧
          ov.r.tick = me.r.dtgt)) := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  have hm' : (me.r.mode == 0) = true := by simp [hm]
  rcases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with _ | ov
  · right; right
    refine ⟨?_, Or.inl hf⟩
    simp only [stepMember, h2, hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
  · simp only [stepMember, h2, hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
    split
    · next hc =>
      right; left
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨hc.1.1.1, hc.1.1.2, hc.2, rfl⟩
    · split
      · next hd =>
        right; right
        exact ⟨rfl, Or.inr ⟨ov, rfl, by simpa using hd⟩⟩
      · left; rfl

theorem DSC.mem0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 0) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.r.mode = 0 ∧ (∃ ov, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) =
        some ov) ∧
      (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length = me.r.gsz) ∨
    (me.r.mode ≠ 0 ∧ (∃ ov ∈ me :: os, ov.role = 1) ∧
      (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length = me.r.gsz) := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  by_cases hm : me.r.mode = 0
  · have hm' : (me.r.mode == 0) = true := by simp [hm]
    rcases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with _ | ov
    · left
      simp only [stepMember, h2, hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
    · simp only [stepMember, h2, hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
      split_ifs with hc
      · right; left
        exact ⟨hm, ⟨ov, rfl⟩, by simpa using hc⟩
      · right; left
        exact ⟨hm, ⟨ov, rfl⟩, by simpa using hc⟩
      · left; rfl
  · have hm' : (me.r.mode == 0) = false := by simp [hm]
    simp only [stepMember, h2, hm', Bool.false_eq_true, ite_false]; simp only [hs]
    split
    · left; rfl
    · rename_i ov hov
      split_ifs with hc
      · right; right
        refine ⟨hm, ⟨ov, ?_, ?_⟩, by simpa using hc⟩
        · have := List.mem_of_find?_eq_some hov
          exact (List.mem_filter.mp this).1
        · have := List.mem_of_find?_eq_some hov
          simpa using (List.mem_filter.mp this).2
      · left; rfl

theorem DSC.exec_cases (me : View) :
    (me.r.dkind = 1 ∧ execute me = ⟨me.role, { clearScout me.r with stage := 0 }, none⟩) ∨
    (me.r.dkind = 6 ∧ execute me = ⟨me.role, me.r, none⟩) ∨
    (me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 = me.r.dnew ∧
      execute me = ⟨1, homeOnly me.r, some me.r.dport⟩) ∨
    (me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 ≠ me.r.dnew ∧
      execute me = ⟨me.role, clearDec (clearScout ({ me.r with stage := 0, gsz := me.r.dG, head := me.r.dhead, mode := me.r.dmode, carry := me.r.dcarry } : Reg)), some me.r.dport⟩) := by
  unfold execute
  simp only [beq_iff_eq]
  split_ifs with h1 h6 hd
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h6, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h6, hd, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h6, hd, rfl⟩))

theorem DSC.settled_cases (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ ∨
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      g0.r.stage = 4 ∧ me.r.tick ≠ g0.r.dtgt ∧
      (stepSettled deg revN me os = ⟨1, (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg, none⟩ ∨
        stepSettled deg revN me os = ⟨3, withDec { clearScout (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg with
            gsz := g0.r.gsz, head := me.lab, mode := 0 } (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz), none⟩) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨g0, hg, hc.2, hc.1.2, Or.inr rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨g0, hg, hc.2, hc.1.2, Or.inl rfl⟩
    · left; rfl
theorem DSC.mem_modeR (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hm : me.r.mode ≠ 0)
    (hk : me.r.stage = 4 → (me.r.dkind = 4 ∨ me.r.dkind = 5 ∨ me.r.dkind = 6) ∧
      ((me.r.dkind = 4 ∨ me.r.dkind = 5) → me.r.dmode ≠ 0)) :
    (stepMember deg revN me os).role = 1 ∨ (stepMember deg revN me os).reg.mode ≠ 0 := by
  by_cases h2 : me.r.stage = 2
  · right
    simp only [stepMember, h2, beq_self_eq_true, ite_true]
    rw [(DSC.walk_low deg revN me os h2).2.2.2.2.2.2.1]; exact hm
  · have h2' : (me.r.stage == 2) = false := by simp [h2]
    have hm' : (me.r.mode == 0) = false := by simp [hm]
    simp only [stepMember, h2', hm', Bool.false_eq_true, ite_false]
    split
    · right; exact hm
    · split
      · split
        · right; simp only [withDec]; exact hm
        · right; exact hm
      · next hs4 =>
        split
        · rcases DSC.exec_cases me with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨h1, h6, _, e⟩ <;> rw [e]
          · right; exact hm
          · right; exact hm
          · left; rfl
          · right
            obtain ⟨hk1, hk2⟩ := hk hs4
            exact hk2 (by omega)
        · right; exact hm
      · right; exact hm

/-- A member of the group seen by a settled agent is a co-located member. -/
theorem DSC.grp_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k)
    (p : View → Bool) {g0 : View}
    (hg : ((sh_osOf (coLights (R.pos t) (R.lt t) j)).filter p).head? = some g0) :
    ∃ a, a ≠ j ∧ R.pos t a = R.pos t j ∧ g0 = viewOf (R.lt t a) ∧ p g0 = true := by
  have hm := List.mem_of_mem_head? hg
  rw [List.mem_filter] at hm
  obtain ⟨a, ha, hpa, rfl⟩ := TC.tk_os_mem R t j g0 hm.1
  exact ⟨a, ha, hpa, rfl, hm.2⟩

/-- **Retrace mode is permanent**: once no member is in DFS mode, no member is ever again. -/
theorem DSC.allRet {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) (s : ℕ) (hs : t0 ≤ s)
    (hall : ∀ j, IsMember R s j → (decode (R.lt s j).reg).mode ≠ 0) :
    ∀ u, s ≤ u → ∀ j, IsMember R u j → (decode (R.lt u j).reg).mode ≠ 0 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact hall
  | succ u hu ih =>
    obtain ⟨home, disc, hc⟩ := DSC.cert_of_init R hroot hinit u (by omega)
    intro j hj
    by_cases ha : j ∈ R.act u
    · obtain ⟨hkk, h1, h3⟩ := basic_run R hinit u (by omega) j
      have hr := congrArg Fin.val (DSC.act_role R ha)
      have hreg := DSC.act_reg R ha
      have hv : (viewOf (R.lt u j)).role = (R.lt u j).mem.data.val := rfl
      have hne0 : (viewOf (R.lt u j)).role ≠ 0 := by omega
      rw [DSC.teamSize_eq _ hne0] at hreg
      have hkk' : (viewOf (R.lt u j)).r.kk = k := hkk
      rw [hkk'] at hreg
      obtain h1' | h23 : (R.lt u j).mem.data.val = 1 ∨
          ((R.lt u j).mem.data.val = 2 ∨ (R.lt u j).mem.data.val = 3) := by omega
      · exfalso
        rw [DP.step_eq1 (by rw [hv, h1'])] at hr
        rcases DSC.settled_cases (R.G.degree (R.pos u j)) (sh_revOf (R.G.rev (R.pos u j)))
          (viewOf (R.lt u j)) (sh_osOf (coLights (R.pos u) (R.lt u) j)) with e | ⟨g0, hg, -⟩
        · rw [e] at hr
          simp [roleFin, rootedDs] at hr
          rcases hj with h | h <;> omega
        · obtain ⟨a, -, -, rfl, hp⟩ := DSC.grp_mem R u j _ hg
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact ih a ((TC.isMem_viewOf _).mp hp.1.1) hp.1.2
      · rw [DP.step_eq23 (by rw [hv]; exact h23)] at hr hreg
        have hmj : (viewOf (R.lt u j)).r.mode ≠ 0 := ih j h23
        have hk := hc.deck j h23
        rcases DSC.mem_modeR (R.G.degree (R.pos u j)) (sh_revOf (R.G.rev (R.pos u j)))
          (viewOf (R.lt u j)) (sh_osOf (coLights (R.pos u) (R.lt u) j)) hmj
          (fun hs4 => ⟨(hk hs4).2.1 hmj, (hk hs4).2.2⟩) with e | e
        · rw [e] at hr
          simp [roleFin, rootedDs] at hr
          rcases hj with h | h <;> omega
        · rw [hreg, (DSC.fin _ _ _).2.2.2.2.2.1]
          omega
    · have e := (R.hidle u j ha).2
      have hj' : IsMember R u j := by unfold IsMember at hj ⊢; rw [e] at hj; exact hj
      rw [e]; exact ih j hj'
/-! ## The fields an activation can change: pointers, parent, tick -/

theorem DSC.exec_f (me : View) :
    (execute me).reg.ptr = me.r.ptr ∧ (execute me).reg.loop0 = me.r.loop0 ∧
      (execute me).reg.par = me.r.par ∧ (execute me).reg.tick = me.r.tick := by
  unfold execute; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem DSC.dd_stage (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.stage = o.r.stage := by
  unfold decideDfs; dsimp only; split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DSC.dd_mode (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode := by
  unfold decideDfs; dsimp only; split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DSC.dd_head (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.head = o.r.head := by
  unfold decideDfs; dsimp only; split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DSC.dd_decRec (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    decRec (decideDfs deg revN o ms G).oreg = decRec o.r := by
  unfold decideDfs; dsimp only; split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem DSC.fin_decRec (D kk : ℕ) (r : Reg) :
    decRec (finish D kk r) = (decRec r).map (fun x => min x (kk + D + 8)) := by
  cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList, decRec]

/-- A kind-`2` decision designates `1` (nobody unsettled) or an unsettled member. -/
theorem DSC.dd_new (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) :
    (decideDfs deg revN o ms G).new = 1 ∨
      ∃ m ∈ ms, m.role = 2 ∧ m.lab + 1 = (decideDfs deg revN o ms G).new := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d; simp at hk
  · split at hd
    · split at hd
      · split at hd <;> subst d <;> simp at hk
      · subst d; simp at hk
    · subst d
      simp only []
      generalize hU : ms.filter (fun m : View => m.role == 2) = U
      rcases U with _ | ⟨u0, us⟩
      · left; simp
      · right
        have hmin := TC.foldl_min_mem ((u0 :: us).map (·.lab)) u0.lab
        have hmemU : ∀ v ∈ u0 :: us, v ∈ ms ∧ v.role = 2 := by
          intro v hv
          rw [← hU, List.mem_filter, beq_iff_eq] at hv
          exact hv
        simp only [List.headD_cons]
        rcases hmin with h | h
        · exact ⟨u0, (hmemU u0 List.mem_cons_self).1, (hmemU u0 List.mem_cons_self).2,
            by rw [h]⟩
        · obtain ⟨v, hv, hvl⟩ := List.mem_map.mp h
          exact ⟨v, (hmemU v hv).1, (hmemU v hv).2, by rw [hvl]⟩

/-- **One step of a settled agent**: unchanged, or an acknowledgement. -/
theorem DSC.settled_f (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    stepSettled deg revN me os = ⟨1, me.r, none⟩ ∨
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      g0.r.stage = 4 ∧ me.r.tick ≠ g0.r.dtgt ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
      (stepSettled deg revN me os = ⟨1, (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg, none⟩ ∨
        stepSettled deg revN me os = ⟨3, withDec { clearScout (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg with
            gsz := g0.r.gsz, head := me.lab, mode := 0 } (decideDfs deg revN me
          (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz), none⟩) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨g0, hg, hc.2, hc.1.2, hc.1.1, Or.inr rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨g0, hg, hc.2, hc.1.2, hc.1.1, Or.inl rfl⟩
    · left; rfl

theorem DSC.mem_other (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hm : me.r.mode = 0)
    (hs : 5 ≤ me.r.stage) : stepMember deg revN me os = ⟨me.role, me.r, none⟩ := by
  have h2 : (me.r.stage == 2) = false := by simp; omega
  have hm' : (me.r.mode == 0) = true := by simp [hm]
  simp only [stepMember, h2, hm', Bool.false_eq_true, ite_false, ite_true]
  split <;> first | rfl | omega

theorem DSC.mem_nz (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hm : me.r.mode ≠ 0)
    (hs : me.r.stage ≠ 2) :
    (stepMember deg revN me os).reg.ptr = me.r.ptr ∧ (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∧
      (stepMember deg revN me os).reg.par = me.r.par ∧ (stepMember deg revN me os).reg.tick = me.r.tick := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  have hm' : (me.r.mode == 0) = false := by simp [hm]
  simp only [stepMember, h2, hm', Bool.false_eq_true, ite_false]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split
    · split_ifs
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · split_ifs
      · exact DSC.exec_f me
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **One step of a member**: pointers, parent and tick kept; or the designee's record in stage
`RET` (its pointers become `0`); or the acknowledgement of an owner travelling with the group. -/
theorem DSC.member_f (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    ((stepMember deg revN me os).reg.ptr = me.r.ptr ∧
      (stepMember deg revN me os).reg.loop0 = me.r.loop0 ∧
      (stepMember deg revN me os).reg.par = me.r.par ∧
      (stepMember deg revN me os).reg.tick = me.r.tick) ∨
    ((stepMember deg revN me os).role = me.role ∧ me.r.stage = 3 ∧ me.r.mode = 0 ∧
      ∃ ov, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some ov ∧
        (decideDfs deg revN ov ((me :: os).filter isMem) me.r.gsz).kind = 2 ∧
        me.lab + 1 = (decideDfs deg revN ov ((me :: os).filter isMem) me.r.gsz).new ∧
        (stepMember deg revN me os).reg.ptr = 0 ∧ (stepMember deg revN me os).reg.loop0 = 0) ∨
    (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧ me.role = 3 ∧ me.r.tick ≠ me.r.dtgt ∧
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
      stepMember deg revN me os =
        ⟨me.role, (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg, none⟩) := by
  by_cases h2 : me.r.stage = 2
  · left
    have := DSC.walk_low deg revN me os h2
    simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact ⟨this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
  by_cases hm : me.r.mode = 0
  swap
  · exact Or.inl (DSC.mem_nz deg revN me os hm h2)
  rcases Nat.lt_or_ge me.r.stage 5 with h5 | h5
  swap
  · left; rw [DSC.mem_other deg revN me os hm h5]; exact ⟨rfl, rfl, rfl, rfl⟩
  by_cases hs1 : me.r.stage ≤ 1
  · left
    have := DSC.mem_low deg revN me os (by omega) hm
    exact ⟨this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
  by_cases hs3 : me.r.stage = 3
  · rcases DSC.mem3 deg revN me os hs3 with e | ⟨-, ov, hf, hrole, -, -, -, -, -, -, hc⟩
    · left; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases hc with ⟨a1, a2, a3, a4⟩ | ⟨k2, kn, p0, l0⟩
      · exact Or.inl ⟨a1, a2, a3, a4⟩
      · exact Or.inr (Or.inl ⟨hrole, hs3, hm, ov, hf, k2, kn, p0, l0⟩)
  have hs4 : me.r.stage = 4 := by omega
  have h2' : (me.r.stage == 2) = false := by simp [hs4]
  have hm' : (me.r.mode == 0) = true := by simp [hm]
  rcases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with _ | ov
  · left
    simp only [stepMember, h2', hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs4]
    exact DSC.exec_f me
  · simp only [stepMember, h2', hm', hf, ite_true, Bool.false_eq_true, ite_false]; simp only [hs4]
    split
    · next hc =>
      right; right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨by trivial, hm, hc.1.1.1, hc.1.1.2, hc.2, by simpa using hc.1.2, rfl⟩
    · split
      · left; exact DSC.exec_f me
      · left; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## One round along the run -/

theorem DSC.wd_par (X : Reg) (a b c : ℕ) (d : Dec) :
    (withDec { clearScout X with gsz := a, head := b, mode := c } d).par = X.par := rfl

theorem DSC.wd_tick (X : Reg) (a b c : ℕ) (d : Dec) :
    (withDec { clearScout X with gsz := a, head := b, mode := c } d).tick = X.tick := rfl

/-- A member that designates itself in stage `RET` is unsettled (a helper's label is never the
minimum label of the unsettled members, and label `0` is the settled root). -/
theorem DSC.desig_two {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (c : Fin k)
    (hm : IsMember R u c) (deg : ℕ) (revN : ℕ → ℕ) (ov : View) (G : ℕ)
    (hk : (decideDfs deg revN ov (TC.msAt R u c) G).kind = 2)
    (hn : R.lab c + 1 = (decideDfs deg revN ov (TC.msAt R u c) G).new) :
    (R.lt u c).mem.data.val = 2 := by
  rcases DSC.dd_new deg revN ov _ G hk with h1 | ⟨m, hm', hr, hl⟩
  · have h0 : R.lab c = 0 := by omega
    have := (hc.root c h0).1
    rcases hm with h | h <;> omega
  · obtain ⟨j, -, -, rfl⟩ := TC.ta_member_at R u c m hm'
    have hlj : R.lab j = R.lab c := by rw [← DSC.viewOf_lab R u j]; omega
    have := R.hlab hlj
    subst this
    exact hr

/-- **The fields of one round**: an agent keeps `ptr`, `loop0` (and, unless unsettled, `tick`; a
settled agent stays settled), or it is the owner acknowledging a DFS record (`tick` flips); its
`par` changes only while it is unsettled. -/
theorem DSC.f_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (c : Fin k) :
    (¬ ((R.lt u c).mem.data.val = 2 ∧ (R.lt (u + 1) c).mem.data.val = 2) →
      (decode (R.lt (u + 1) c).reg).par = (decode (R.lt u c).reg).par) ∧
    (((decode (R.lt (u + 1) c).reg).ptr = (decode (R.lt u c).reg).ptr ∧
        (decode (R.lt (u + 1) c).reg).loop0 = (decode (R.lt u c).reg).loop0 ∧
        ((R.lt u c).mem.data.val ≠ 2 →
          (decode (R.lt (u + 1) c).reg).tick = (decode (R.lt u c).reg).tick) ∧
        ((R.lt u c).mem.data.val = 1 → (R.lt (u + 1) c).mem.data.val = 1)) ∨
      ((decode (R.lt (u + 1) c).reg).tick = 1 - (decode (R.lt u c).reg).tick ∧
        (((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)))) := by
  obtain ⟨hkk, hne, -, -⟩ := hc.basic
  have hbd := TC.rm_bd R hc.basic c
  have bptr : min (decode (R.lt u c).reg).ptr (k + D + 8) = (decode (R.lt u c).reg).ptr :=
    min_eq_left (hbd _ (by simp [Reg.toList]))
  have bloop : min (decode (R.lt u c).reg).loop0 (k + D + 8) = (decode (R.lt u c).reg).loop0 :=
    min_eq_left (hbd _ (by simp [Reg.toList]))
  have bpar : min (decode (R.lt u c).reg).par (k + D + 8) = (decode (R.lt u c).reg).par :=
    min_eq_left (hbd _ (by simp [Reg.toList]))
  have btick : min (decode (R.lt u c).reg).tick (k + D + 8) = (decode (R.lt u c).reg).tick :=
    min_eq_left (hbd _ (by simp [Reg.toList]))
  by_cases hact : c ∈ R.act u
  swap
  · obtain ⟨-, hl⟩ := R.hidle u c hact
    rw [hl]
    exact ⟨fun _ => rfl, Or.inl ⟨rfl, rfl, fun _ => rfl, fun h => h⟩⟩
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R u c hact (hkk c) (hne c)
  have hf := DSC.fin D k out.reg
  rw [hdec, hrol, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  have hr4 : (R.lt u c).mem.data.val < 4 := (R.lt u c).mem.data.isLt
  have hr0 := hne c
  obtain h1 | h23 : (R.lt u c).mem.data.val = 1 ∨
      ((R.lt u c).mem.data.val = 2 ∨ (R.lt u c).mem.data.val = 3) := by omega
  · rw [DP.step_eq1 (show (viewOf (R.lt u c)).role = 1 from h1)] at hout
    rcases DSC.settled_f (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
      (viewOf (R.lt u c)) (sh_osOf (coLights (R.pos u) (R.lt u) c)) with e | ⟨g0, hg, hg4, htk, -, e⟩
    · rw [e] at hout; subst hout
      exact ⟨fun _ => bpar, Or.inl ⟨bptr, bloop, fun _ => btick, fun _ => rfl⟩⟩
    · obtain ⟨g, -, hpg, rfl, hp⟩ := DSC.grp_mem R u c _ hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hpar : out.reg.par = (decode (R.lt u c).reg).par ∧
          out.reg.tick = 1 - (decode (R.lt u c).reg).tick := by
        rw [← hout]
        rcases e with e | e
        · have e1 := congrArg (fun o : Out => o.reg.par) e
          have e2 := congrArg (fun o : Out => o.reg.tick) e
          simp only at e1 e2
          exact ⟨e1.trans (DSC.dd_par _ _ _ _ _), e2.trans (DSC.dd_tick _ _ _ _ _)⟩
        · have e1 := congrArg (fun o : Out => o.reg.par) e
          have e2 := congrArg (fun o : Out => o.reg.tick) e
          simp only at e1 e2
          exact ⟨e1.trans ((DSC.wd_par _ _ _ _ _).trans (DSC.dd_par _ _ _ _ _)),
            e2.trans ((DSC.wd_tick _ _ _ _ _).trans (DSC.dd_tick _ _ _ _ _))⟩
      refine ⟨fun _ => by rw [hpar.1]; exact bpar, Or.inr ⟨by rw [hpar.2]; exact min_eq_left (by omega),
        Or.inl ⟨h1, g, (TC.isMem_viewOf _).mp hp.1.1, hpg, hp.1.2,
          hp.2.trans (DSC.viewOf_lab R u c), hg4, htk⟩⟩⟩
  · rw [DP.step_eq23 (show (viewOf (R.lt u c)).role = 2 ∨ (viewOf (R.lt u c)).role = 3 from h23)]
      at hout
    rcases DSC.member_f (R.G.degree (R.pos u c)) (sh_revOf (R.G.rev (R.pos u c)))
      (viewOf (R.lt u c)) (sh_osOf (coLights (R.pos u) (R.lt u) c)) with
      ⟨e1, e2, e3, e4⟩ | ⟨er, -, -, ov, -, hk2, hn, ep, el⟩ | ⟨hs4, hm0, hlh, -, htk, -, e⟩
    · rw [hout] at e1 e2 e3 e4
      exact ⟨fun _ => by rw [e3]; exact bpar, Or.inl ⟨by rw [e1]; exact bptr, by rw [e2]; exact bloop,
        fun _ => by rw [e4]; exact btick, fun h => by omega⟩⟩
    · rw [hout] at er ep el
      have h2 : (R.lt u c).mem.data.val = 2 :=
        DSC.desig_two hc c h23 _ _ ov _ hk2 (by rw [← DSC.viewOf_lab R u c]; exact hn)
      have hz := DSC.unsettled_ptr R u c h2
      refine ⟨fun hn2 => absurd ⟨h2, by rw [er]; exact h2⟩ hn2,
        Or.inl ⟨by rw [ep, hz.1]; simp, by rw [el, hz.2]; simp, fun h => absurd h2 h, fun h => by omega⟩⟩
    · rw [hout] at e; subst e
      refine ⟨fun _ => by rw [DSC.dd_par]; exact bpar,
        Or.inr ⟨by rw [DSC.dd_tick]; exact min_eq_left (by omega), Or.inr ⟨h23, hs4, hm0, ?_, htk⟩⟩⟩
      exact hlh.symm.trans (DSC.viewOf_lab R u c)

/-- A member in DFS mode whose record (if any) is not acknowledged keeps its role and group fields,
leaves stage `0` only for stage `1` without moving, never returns to stage `0`, keeps a record in
stage `DEC`, and does not move in stages `0`, `RET`, `DEC`. -/
theorem DSC.quiet {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (i : Fin k)
    (hi : IsMember R u i) (h0 : (decode (R.lt u i).reg).mode = 0)
    (hA : (decode (R.lt u i).reg).stage = 4 → ¬ TC.Acked R u i) :
    (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
    (decode (R.lt (u + 1) i).reg).gsz = (decode (R.lt u i).reg).gsz ∧
    (decode (R.lt (u + 1) i).reg).mode = (decode (R.lt u i).reg).mode ∧
    (decode (R.lt (u + 1) i).reg).head = (decode (R.lt u i).reg).head ∧
    ((decode (R.lt u i).reg).stage ≠ 0 → (decode (R.lt (u + 1) i).reg).stage ≠ 0) ∧
    ((decode (R.lt u i).reg).stage = 4 → (decode (R.lt (u + 1) i).reg).stage = 4 ∧
      decRec (decode (R.lt (u + 1) i).reg) = decRec (decode (R.lt u i).reg)) ∧
    ((decode (R.lt u i).reg).stage = 0 ∨ (decode (R.lt u i).reg).stage = 3 ∨
      (decode (R.lt u i).reg).stage = 4 → R.pos (u + 1) i = R.pos u i) := by
  rcases TC.gc_run R hc i hi with ⟨e1, e2, e3, e4, -, e6, e7, e8, -, e10⟩ | ⟨hs, -, hAk, -⟩ |
      ⟨hs3, -, e1, e8, hs4, e2, e3, e4, -⟩ | ⟨-, hm, -⟩
  · refine ⟨e1, e2, e3, e4, fun hs => ?_, fun hs => ⟨e6.mpr hs, e7 hs⟩, fun hs => ?_⟩
    · by_cases h4 : (decode (R.lt u i).reg).stage = 4
      · rw [e6.mpr h4]; omega
      · exact (e10 hs h4).1
    · rcases e8 with e | ⟨-, h12, -⟩
      · exact e
      · omega
  · exact absurd (hAk h0) (hA hs)
  · exact ⟨e1, e2, e3, e4, fun _ => by omega, fun h => by omega, fun _ => e8⟩
  · exact absurd h0 hm

/-- An unsettled agent that settles executes its own acknowledged designation. -/
theorem DSC.leave2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (c : Fin k)
    (h2 : (R.lt u c).mem.data.val = 2) (h2' : (R.lt (u + 1) c).mem.data.val ≠ 2) :
    (decode (R.lt u c).reg).stage = 4 ∧ (decode (R.lt u c).reg).dnew = R.lab c + 1 ∧
      ((decode (R.lt u c).reg).mode = 0 → TC.Acked R u c) := by
  rcases TC.gc_run R hc c (Or.inl h2) with ⟨e1, -⟩ | ⟨hs, -, hAk, -, hcase⟩ |
      ⟨-, -, e1, -⟩ | ⟨-, -, e1, -⟩
  · exact absurd (e1.trans h2) h2'
  · rcases hcase with ⟨-, e1, -⟩ | ⟨-, hd, -⟩ | ⟨-, -, e1, -⟩
    · exact absurd (e1.trans h2) h2'
    · exact ⟨hs, hd, hAk⟩
    · exact absurd (e1.trans h2) h2'
  · exact absurd (e1.trans h2) h2'
  · exact absurd (e1.trans h2) h2'

/-- With an unacknowledged DFS-mode record, every member is in stage `RET` or `DEC`. -/
theorem DSC.all34 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (i : Fin k)
    (hi : IsMember R u i) (h4 : (decode (R.lt u i).reg).stage = 4)
    (h0 : (decode (R.lt u i).reg).mode = 0) (hA : ¬ TC.Acked R u i) :
    ∀ j, IsMember R u j → (decode (R.lt u j).reg).stage = 3 ∨ (decode (R.lt u j).reg).stage = 4 := by
  intro j hj
  rcases (hc.deck i hi h4).1 h0 with hk | hk | hk | hk
  rotate_left 3
  · exact (hc.stop i hi h4 h0 hk j hj).1
  all_goals
    by_contra hj'
    apply hA
    intro o' _ hlo _
    exact hc.sync.2 i o' hi h4 h0 (by omega) ⟨j, hj, by omega, by omega⟩ hlo

open Classical in
/-- Before the acknowledgement of a record the members are its `gsz` members. -/
theorem DSC.card_unacked {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) (g : Fin k)
    (hg : IsMember R u g) (h4 : (decode (R.lt u g).reg).stage = 4)
    (h0 : (decode (R.lt u g).reg).mode = 0) (hA : ¬ TC.Acked R u g) :
    (Finset.univ.filter (fun j => IsMember R u j)).card = (decode (R.lt u g).reg).gsz := by
  rcases (hc.deck g hg h4).1 h0 with hk | hk | hk | hk
  rotate_left 3
  · exact hc.grp.2 g hg h4 h0 hk hA
  all_goals exact (hc.count g ⟨hg, h4, h0, by omega⟩).2 hA

/-! ## Phase 1: before the acknowledgement -/

/-- **Before the acknowledgement** of the decision taken after the DFS barrier `t` (owner `o` of
the head `h`, group size `G0`): roles and pointers as at `t`, the owner's `par` and `tick` as at
`t`; members in DFS mode with head `h` and size `G0`; no record acknowledged; and either the group
is still at the barrier or some member has left stage `ARR`. -/
def DSC.Pre {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t u : ℕ) (o : Fin k)
    (h G0 : ℕ) : Prop :=
  (∀ c, (R.lt u c).mem.data.val = (R.lt t c).mem.data.val) ∧
  (∀ c, (decode (R.lt u c).reg).ptr = (decode (R.lt t c).reg).ptr ∧
    (decode (R.lt u c).reg).loop0 = (decode (R.lt t c).reg).loop0) ∧
  (decode (R.lt u o).reg).par = (decode (R.lt t o).reg).par ∧
  (decode (R.lt u o).reg).tick = (decode (R.lt t o).reg).tick ∧
  (∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 ∧ (decode (R.lt u i).reg).head = h ∧
    (decode (R.lt u i).reg).gsz = G0) ∧
  (∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 → ¬ TC.Acked R u i) ∧
  ((∀ v, t ≤ v → v ≤ u → Barrier R v) ∨ ∃ i, IsMember R u i ∧ (decode (R.lt u i).reg).stage ≠ 0)

/-- An acknowledgement alternative of `DSC.f_run` with every member's head `h = lab o` names `o`. -/
theorem DSC.ack_owner {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {o c : Fin k} {h : ℕ} (hlo : R.lab o = h)
    (hH : ∀ i, IsMember R u i → (decode (R.lt u i).reg).head = h)
    (hcase : ((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)) : c = o := by
  apply R.hlab
  rw [hlo]
  rcases hcase with ⟨-, g, hg, -, -, hgh, -⟩ | ⟨hm, -, -, hch, -⟩
  · rw [← hgh]; exact hH g hg
  · rw [← hch]; exact hH c hm

theorem DSC.pre_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    (htu : t ≤ u) {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc)
    {o : Fin k} {h G0 : ℕ} (hlo : R.lab o = h) (ho : (R.lt t o).mem.data.val ≠ 2)
    (hP : DSC.Pre R t u o h G0)
    (htk : (decode (R.lt (u + 1) o).reg).tick = (decode (R.lt u o).reg).tick) :
    DSC.Pre R t (u + 1) o h G0 := by
  obtain ⟨PA, PB, PC1, PC2, PD, PE, PF⟩ := hP
  have hne := hc.basic.2.1
  have hack : ∀ c, (decode (R.lt (u + 1) c).reg).tick = 1 - (decode (R.lt u c).reg).tick →
      (((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)) → False := by
    intro c ht hcase
    have hco := DSC.ack_owner hlo (fun i hi => (PD i hi).2.1) hcase
    subst hco
    rw [htk] at ht
    generalize (decode (R.lt u c).reg).tick = x at ht
    omega
  have hrole : ∀ c, (R.lt (u + 1) c).mem.data.val = (R.lt u c).mem.data.val := by
    intro c
    have hr4 : (R.lt u c).mem.data.val < 4 := (R.lt u c).mem.data.isLt
    have hr0 := hne c
    by_cases h1 : (R.lt u c).mem.data.val = 1
    · rcases (DSC.f_run R hc c).2 with ⟨-, -, -, e⟩ | ⟨ht, hcase⟩
      · rw [e h1, h1]
      · exact (hack c ht hcase).elim
    · have hm : IsMember R u c := by unfold IsMember; omega
      exact (DSC.quiet hc c hm (PD c hm).1 (PE c hm)).1
  have hmem : ∀ i, IsMember R (u + 1) i ↔ IsMember R u i := by
    intro i; unfold IsMember; rw [hrole i]
  have hD : ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode = 0 ∧
      (decode (R.lt (u + 1) i).reg).head = h ∧ (decode (R.lt (u + 1) i).reg).gsz = G0 := by
    intro i hi
    have hm := (hmem i).mp hi
    obtain ⟨-, e2, e3, e4, -⟩ := DSC.quiet hc i hm (PD i hm).1 (PE i hm)
    obtain ⟨d1, d2, d3⟩ := PD i hm
    exact ⟨e3.trans d1, e4.trans d2, e2.trans d3⟩
  refine ⟨fun c => (hrole c).trans (PA c), fun c => ?_, ?_, htk.trans PC2, hD, ?_, ?_⟩
  · rcases (DSC.f_run R hc c).2 with ⟨e1, e2, -, -⟩ | ⟨ht, hcase⟩
    · exact ⟨e1.trans (PB c).1, e2.trans (PB c).2⟩
    · exact (hack c ht hcase).elim
  · rw [← PC1]
    exact (DSC.f_run R hc o).1 (fun ⟨h2, _⟩ => ho ((PA o).symm.trans h2))
  · intro i hi' h4'
    rcases TC.st_orig4 R hc i hi' h4' with ⟨h1, h3⟩ | ⟨hmi, hs4, hrec⟩ | ⟨hmi, -, hs3⟩ | ⟨hmi, hm0, -⟩
    · rw [hrole i] at h3; omega
    · have hnA := PE i hmi hs4
      unfold TC.Acked at hnA
      push Not at hnA
      obtain ⟨o', hpo', hlo', hro', htk'⟩ := hnA
      have e : o' = o := R.hlab (hlo'.trans ((PD i hmi).2.1.trans hlo.symm))
      subst e
      have hq := DSC.quiet hc i hmi (PD i hmi).1 (PE i hmi)
      have hpi : R.pos (u + 1) i = R.pos u i := hq.2.2.2.2.2.2 (Or.inr (Or.inr hs4))
      have hpo : R.pos (u + 1) o' = R.pos u o' := by
        rcases hro' with h1 | hmo
        · exact (TC.st_srun R hc o' h1).1
        · have h34 := DSC.all34 hc i hmi hs4 (PD i hmi).1 (PE i hmi hs4) o' hmo
          exact (DSC.quiet hc o' hmo (PD o' hmo).1 (PE o' hmo)).2.2.2.2.2.2
            (Or.inr h34)
      apply TC.ta_notAcked R (u + 1) i o' (by rw [hpo, hpi, hpo'])
        (by rw [hlo]; exact ((hD i hi').2.1).symm)
      · rcases hro' with h1 | hmo
        · left; rw [hrole o']; exact h1
        · right; exact (hmem o').mpr hmo
      · rw [htk, (TC.rg_decRec hrec).2.2.2.1]; exact htk'
    · exact (TC.st_fresh R hc i hmi (PD i hmi).1 hs3 h4').1
    · exact absurd (PD i hmi).1 hm0
  · rcases PF with hall | ⟨i, hi, hs⟩
    · by_cases hex : ∃ i, IsMember R (u + 1) i ∧ (decode (R.lt (u + 1) i).reg).stage ≠ 0
      · exact Or.inr hex
      · left
        push Not at hex
        intro v hv1 hv2
        rcases Nat.lt_or_ge v (u + 1) with hlt | hge
        · exact hall v hv1 (by omega)
        · have hv : v = u + 1 := by omega
          subst hv
          obtain ⟨⟨i0, hi0⟩, hb2⟩ := hall u htu le_rfl
          refine ⟨⟨i0, (hmem i0).mpr hi0⟩, fun i j hi hj => ⟨?_, hex i hi⟩⟩
          have hiu := (hmem i).mp hi
          have hju := (hmem j).mp hj
          have pi := (DSC.quiet hc i hiu (PD i hiu).1 (PE i hiu)).2.2.2.2.2.2
            (Or.inl (hb2 i i hiu hiu).2)
          have pj := (DSC.quiet hc j hju (PD j hju).1 (PE j hju)).2.2.2.2.2.2
            (Or.inl (hb2 j j hju hju).2)
          rw [pi, pj]
          exact (hb2 i j hiu hju).1
    · exact Or.inr ⟨i, (hmem i).mpr hi, (DSC.quiet hc i hi (PD i hi).1 (PE i hi)).2.2.2.2.1 hs⟩

theorem DSC.pre_init {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R t home disc) (hb : Barrier R t)
    {i0 : Fin k} (hi0 : IsMember R t i0) (hm0 : (decode (R.lt t i0).reg).mode = 0) (o : Fin k) :
    DSC.Pre R t t o (decode (R.lt t i0).reg).head (decode (R.lt t i0).reg).gsz := by
  refine ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, fun i hi => ?_, fun i hi h4 => ?_,
    Or.inl (fun v h1 h2 => by have : v = t := by omega
                              subst this; exact hb)⟩
  · have hs := (hb.2 i i0 hi hi0).2
    have hs0 := (hb.2 i0 i0 hi0 hi0).2
    obtain ⟨e1, e2, e3, -⟩ := hc.group.1 i i0 hi hi0 (by omega) (by omega)
    exact ⟨e2.trans hm0, e3 (e2.trans hm0), e1⟩
  · have := (hb.2 i i hi hi).2; omega

theorem DSC.pre_iter {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {t : ℕ}
    (ht : t0 ≤ t) {o : Fin k} {h G0 : ℕ} (hlo : R.lab o = h) (ho : (R.lt t o).mem.data.val ≠ 2)
    (hP0 : DSC.Pre R t t o h G0) :
    ∀ u, t ≤ u → (∀ v, t ≤ v → v < u →
      (decode (R.lt (v + 1) o).reg).tick = (decode (R.lt v o).reg).tick) → DSC.Pre R t u o h G0 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun _ => hP0
  | succ u hu ih =>
    intro htk
    obtain ⟨home, disc, hc⟩ := DSC.cert_of_init R hroot hinit u (by omega)
    exact DSC.pre_step hu hc hlo ho (ih (fun v h1 h2 => htk v h1 (by omega))) (htk u hu (by omega))

/-! ## Phase 2: the acknowledgement round -/

theorem DSC.role13 {x : ℕ} (h4 : x < 4) (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 ∨ x = 3 := by omega

theorem DSC.le_B1 (x k D : ℕ) : 1 - x ≤ k + D + 8 := by omega

theorem DSC.le_Bc (c k D : ℕ) (hc : c ≤ 8) : c ≤ k + D + 8 := by omega

theorem DSC.q_ext (v : View) (lab : ℕ)
    (hq : (v.r.stage == 4 && (isMem v && v.r.mode == 0 && v.r.head == lab)) = true) :
    isMem v = true ∧ v.r.stage = 4 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hq; exact ⟨hq.2.1.1, hq.1⟩

theorem DSC.dr_wd (r1 r2 : Reg) (d : Dec) : decRec (withDec r1 d) = decRec (withDec r2 d) := rfl

/-- An acknowledgement alternative of `DSC.f_run` names `o` when every DFS-mode member in stage
`DEC` has head `h = lab o`. -/
theorem DSC.ack_owner4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {o c : Fin k} {h : ℕ} (hlo : R.lab o = h)
    (hH : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
      (decode (R.lt u i).reg).mode = 0 → (decode (R.lt u i).reg).head = h)
    (hcase : ((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)) : c = o := by
  apply R.hlab
  rw [hlo]
  rcases hcase with ⟨-, g, hg, -, hm, hgh, hs, -⟩ | ⟨hm, hs, hm0, hch, -⟩
  · rw [← hgh]; exact hH g hg hs hm
  · rw [← hch]; exact hH c hm hs hm0


open Classical in
/-- **The acknowledgement round**: the owner `o` of the head flips its tick only by acknowledging
the decision of the whole group, all in `DEC` at its node; its pointers become those of the
decision, and it stays settled or (as a helper) holds the record in `DEC`. -/
theorem DSC.ack_round {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {a : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R a home disc) {o : Fin k}
    {h G0 : ℕ} (hlo : R.lab o = h) (ho : (R.lt a o).mem.data.val ≠ 2)
    (hD : ∀ i, IsMember R a i → (decode (R.lt a i).reg).mode = 0 ∧
      (decode (R.lt a i).reg).head = h ∧ (decode (R.lt a i).reg).gsz = G0)
    (hE : ∀ i, IsMember R a i → (decode (R.lt a i).reg).stage = 4 → ¬ TC.Acked R a i)
    (hflip : (decode (R.lt (a + 1) o).reg).tick ≠ (decode (R.lt a o).reg).tick) :
    ∃ w, IsMember R a w ∧ R.pos a w = R.pos a o ∧
      (∀ j, IsMember R a j → R.pos a j = R.pos a w ∧ (decode (R.lt a j).reg).stage = 4 ∧
        decode (R.lt a j).reg = withDec (decode (R.lt a j).reg)
          (decideDfs (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
            (viewOf (R.lt a o)) (TC.msAt R a w) G0)) ∧
      (decode (R.lt (a + 1) o).reg).ptr = min (decideDfs (R.G.degree (R.pos a w))
          (sh_revOf (R.G.rev (R.pos a w))) (viewOf (R.lt a o)) (TC.msAt R a w) G0).oreg.ptr
          (k + D + 8) ∧
      (decode (R.lt (a + 1) o).reg).loop0 = min (decideDfs (R.G.degree (R.pos a w))
          (sh_revOf (R.G.rev (R.pos a w))) (viewOf (R.lt a o)) (TC.msAt R a w) G0).oreg.loop0
          (k + D + 8) ∧
      (decode (R.lt (a + 1) o).reg).tick = 1 - (decode (R.lt a o).reg).tick ∧
      R.pos (a + 1) o = R.pos a o ∧
      ((R.lt (a + 1) o).mem.data.val = 1 ∨ ((R.lt (a + 1) o).mem.data.val = 3 ∧
        (decode (R.lt (a + 1) o).reg).stage = 4 ∧ (decode (R.lt (a + 1) o).reg).mode = 0 ∧
        (decode (R.lt (a + 1) o).reg).head = h ∧
        decRec (decode (R.lt (a + 1) o).reg) = decRec (decode (R.lt a w).reg))) := by
  obtain ⟨hkk, hne, -, -⟩ := hc.basic
  have hbd := TC.rm_bd R hc.basic o
  have hlk : R.lab o < k := R.hlabk o
  have btick : min (decode (R.lt a o).reg).tick (k + D + 8) = (decode (R.lt a o).reg).tick :=
    min_eq_left (hbd _ (by simp [Reg.toList]))
  by_cases hact : o ∈ R.act a
  swap
  · exact absurd (by rw [(R.hidle a o hact).2]) hflip
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R a o hact (hkk o) (hne o)
  have hf := DSC.fin D k out.reg
  have hr4 : (R.lt a o).mem.data.val < 4 := (R.lt a o).mem.data.isLt
  have hr0 := hne o
  have hlv : (viewOf (R.lt a o)).lab = R.lab o := DSC.viewOf_lab R a o
  -- a member `w` at the owner's node with every member there in `DEC`: the records agree
  have hrecs : ∀ w, IsMember R a w → R.pos a w = R.pos a o → home o = R.pos a w →
      (∀ j, IsMember R a j → R.pos a j = R.pos a w ∧ (decode (R.lt a j).reg).stage = 4) →
      ∀ j, IsMember R a j → decode (R.lt a j).reg = withDec (decode (R.lt a j).reg)
          (decideDfs (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
            (viewOf (R.lt a o)) (TC.msAt R a w) G0) := by
    intro w hw hpw hhome hall j hj
    obtain ⟨hpj, hj4⟩ := hall j hj
    have hok := TC.st_msOk2 R hc w o hhome (fun y hy hpy =>
      ⟨(hD y hy).1, hlo.trans (hD y hy).2.1.symm, Or.inr ⟨(hall y hy).2, hE y hy (hall y hy).2⟩⟩)
    have hperm : (TC.msAt R a w).Perm (TC.msAt R a j) :=
      (TC.ta_perm_all R a w hw (fun y hy => (hall y hy).1)).trans
        (TC.ta_perm_all R a j hj (fun y hy => ((hall y hy).1.trans hpj.symm))).symm
    have hdeq := TC.decideDfs_perm (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
      (viewOf (R.lt a o)) G0 hperm hok
    -- the record of `j` (M2): its owner `o` has not acknowledged
    have hAj := hE j hj hj4
    have htkj : (decode (R.lt a o).reg).tick ≠ (decode (R.lt a j).reg).dtgt := by
      intro e
      apply hAj
      intro o' hpo' hlo' hro'
      have : o' = o := R.hlab (hlo'.trans ((hD j hj).2.1.trans hlo.symm))
      subst this
      exact e
    have hrec := hc.recd.2 j o hj hj4 (hD j hj).1 (hpw.symm.trans hpj.symm)
      (hlo.trans (hD j hj).2.1.symm)
      (by rcases Nat.lt_or_ge (R.lt a o).mem.data.val 2 with h1 | h1
          · left; omega
          · right; unfold IsMember; omega) htkj
    refine hrec.trans ?_
    rw [(hD j hj).2.2, hpj, hdeq]
  have hhomeOf : ∀ w, IsMember R a w → (decode (R.lt a w).reg).stage = 4 → home o = R.pos a w := by
    intro w hw hw4
    obtain ⟨o', ho1, -, ho3⟩ := hc.mode.1 w hw (hD w hw).1
    have : o' = o := R.hlab (ho1.trans ((hD w hw).2.1.trans hlo.symm))
    subst this
    rw [ho3]
    unfold TC.baseOf
    rw [ite_eq_right (by rw [hw4]; decide)]
  have hBh : min h (k + D + 8) = h := min_eq_left (by rw [← hlo]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _) |>.trans' hlk.le)
  obtain h1 | h3 := DSC.role13 hr4 hr0 ho
  · -- a settled owner
    rw [DP.step_eq1 (show (viewOf (R.lt a o)).role = 1 from h1)] at hout
    rcases DSC.settled_f (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (sh_osOf (coLights (R.pos a) (R.lt a) o)) with
      e | ⟨g0, hg, hg4, -, hlen, e⟩
    · exfalso; apply hflip
      rw [e] at hout; subst hout
      rw [hdec, hf.2.2.2.1]; exact btick
    obtain ⟨g, -, hpg, rfl, hp⟩ := DSC.grp_mem R a o _ hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hgM : IsMember R a g := (TC.isMem_viewOf _).mp hp.1.1
    have hgs : (viewOf (R.lt a g)).r.gsz = G0 := (hD g hgM).2.2
    have hcard := DSC.card_unacked hc g hgM hg4 (hD g hgM).1 (hE g hgM hg4)
    rw [List.filter_filter, TC.st_len_os] at hlen
    have hall0 := TC.st_sub_all R a _ (fun b hb =>
      (TC.isMem_viewOf _).mp (DSC.q_ext _ _ (Finset.mem_filter.mp hb).2.2.2).1)
      (le_of_eq (hcard.trans hlen.symm))
    have hall : ∀ j, IsMember R a j → R.pos a j = R.pos a g ∧ (decode (R.lt a j).reg).stage = 4 := by
      intro j hj
      have hj' := (Finset.mem_filter.mp (hall0 j hj)).2
      exact ⟨hj'.2.1.trans hpg.symm, (DSC.q_ext _ _ hj'.2.2).2⟩
    have hhome := hhomeOf g hgM hg4
    have hR := hrecs g hgM hpg hhome hall
    have hok := TC.st_msOk2 R hc g o hhome (fun y hy hpy =>
      ⟨(hD y hy).1, hlo.trans (hD y hy).2.1.symm, Or.inr ⟨(hall y hy).2, hE y hy (hall y hy).2⟩⟩)
    have hag : decideDfs (R.G.degree (R.pos a g)) (sh_revOf (R.G.rev (R.pos a g))) (viewOf (R.lt a o))
        ((sh_osOf (coLights (R.pos a) (R.lt a) o)).filter
          (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt a o)).lab)) G0 =
        decideDfs (R.G.degree (R.pos a g)) (sh_revOf (R.G.rev (R.pos a g))) (viewOf (R.lt a o))
          (TC.msAt R a g) G0 :=
      TC.ack_agree R a g o hpg.symm hgM h1
        (fun j _ hj => ⟨(hD j hj).1, (hD j hj).2.1.trans hlo.symm⟩) _ _ G0 hok
    rw [hgs, ← hpg, hag] at e
    rw [← hpg] at hout
    have htk1 := DSC.dd_tick (R.G.degree (R.pos a g)) (sh_revOf (R.G.rev (R.pos a g)))
      (viewOf (R.lt a o)) (TC.msAt R a g) G0
    have hpos1 := (TC.st_srun R hc o h1).1
    refine ⟨g, hgM, hpg, fun j hj => ⟨(hall j hj).1, (hall j hj).2, hR j hj⟩, ?_⟩
    have hRg := hR g hgM
    generalize decideDfs (R.G.degree (R.pos a g)) (sh_revOf (R.G.rev (R.pos a g)))
      (viewOf (R.lt a o)) (TC.msAt R a g) G0 = d at e htk1 hRg ⊢
    rcases e with e | e
    · rw [e] at hout; subst hout
      rw [hdec, hrol, hf.1, hf.2.1, hf.2.2.2.1, htk1]
      exact ⟨rfl, rfl, min_eq_left (DSC.le_B1 _ _ _), hpos1, Or.inl rfl⟩
    · rw [e] at hout; subst hout
      rw [hdec, hrol, hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
        DSC.fin_decRec, DSC.wd_tick, htk1]
      refine ⟨rfl, rfl, min_eq_left (DSC.le_B1 _ _ _), hpos1, Or.inr ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
      · show min (viewOf (R.lt a o)).lab (k + D + 8) = h
        rw [hlv, hlo, hBh]
      · rw [DSC.dr_wd _ (decode (R.lt a g).reg) d, ← hRg]
        exact (TC.st_clamp R hc g).symm
  · -- a helper owner, travelling with the group
    have hoM : IsMember R a o := Or.inr h3
    rw [DP.step_eq23 (show (viewOf (R.lt a o)).role = 2 ∨ (viewOf (R.lt a o)).role = 3 from
      Or.inr h3)] at hout
    rcases DSC.member_f (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (sh_osOf (coLights (R.pos a) (R.lt a) o)) with
      ⟨-, -, -, e4⟩ | ⟨-, -, -, ov, -, hk2, hn, -, -⟩ | ⟨hs4, -, -, -, -, hlen, e⟩
    · exfalso; apply hflip
      rw [hout] at e4
      rw [hdec, hf.2.2.2.1, e4]; exact btick
    · exfalso
      have := DSC.desig_two hc o hoM _ _ ov _ hk2 (by rw [← hlv]; exact hn)
      rw [this] at h3; exact absurd h3 (by decide)
    have hgs : (viewOf (R.lt a o)).r.gsz = G0 := (hD o hoM).2.2
    have hcard := DSC.card_unacked hc o hoM hs4 (hD o hoM).1 (hE o hoM hs4)
    have hall := TC.ta_allDec R a o G0 hoM hs4 (hcard.trans hgs) (hlen.trans hgs)
    have hhome := hhomeOf o hoM hs4
    have hR := hrecs o hoM rfl hhome hall
    have hpos1 := (DSC.quiet hc o hoM (hD o hoM).1 (fun _ => hE o hoM hs4)).2.2.2.2.2.2
      (Or.inr (Or.inr hs4))
    rw [hgs] at e
    change stepMember _ _ _ _ = ⟨_, (decideDfs (R.G.degree (R.pos a o))
      (sh_revOf (R.G.rev (R.pos a o))) (viewOf (R.lt a o)) (TC.msAt R a o) G0).oreg, none⟩ at e
    have htk1 := DSC.dd_tick (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (TC.msAt R a o) G0
    have hst1 := DSC.dd_stage (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (TC.msAt R a o) G0
    have hmd1 := DSC.dd_mode (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (TC.msAt R a o) G0
    have hhd1 := DSC.dd_head (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (TC.msAt R a o) G0
    have hdr1 := DSC.dd_decRec (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (TC.msAt R a o) G0
    refine ⟨o, hoM, rfl, fun j hj => ⟨(hall j hj).1, (hall j hj).2, hR j hj⟩, ?_⟩
    generalize decideDfs (R.G.degree (R.pos a o)) (sh_revOf (R.G.rev (R.pos a o)))
      (viewOf (R.lt a o)) (TC.msAt R a o) G0 = d at e htk1 hst1 hmd1 hhd1 hdr1 ⊢
    rw [e] at hout; subst hout
    rw [hdec, hrol, hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
      DSC.fin_decRec, htk1, hst1, hmd1, hhd1, hdr1]
    refine ⟨rfl, rfl, min_eq_left (DSC.le_B1 _ _ _), hpos1, Or.inr ⟨h3, ?_, ?_, ?_, ?_⟩⟩
    · show min (viewOf (R.lt a o)).r.stage (k + D + 8) = 4
      rw [hs4]; exact min_eq_left (DSC.le_Bc 4 k D (by norm_num))
    · show min (decode (R.lt a o).reg).mode (k + D + 8) = 0
      rw [(hD o hoM).1]; exact min_eq_left (Nat.zero_le _)
    · show min (decode (R.lt a o).reg).head (k + D + 8) = h
      rw [(hD o hoM).2.1, hBh]
    · exact (TC.st_clamp R hc o).symm

/-! ## Phase 3: right after the acknowledgement -/

theorem DSC.role_cases {x : ℕ} (h4 : x < 4) (h0 : x ≠ 0) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

/-- **Right after the acknowledgement**: every member holds the common record in `DEC` at the
owner's node, the owner's tick is the record's target, and no other agent changed role or
pointers. -/
theorem DSC.after_ack {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {a : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R a home disc) {o : Fin k}
    {h G0 : ℕ} (hlo : R.lab o = h)
    (hD : ∀ i, IsMember R a i → (decode (R.lt a i).reg).mode = 0 ∧
      (decode (R.lt a i).reg).head = h ∧ (decode (R.lt a i).reg).gsz = G0)
    (hE : ∀ i, IsMember R a i → (decode (R.lt a i).reg).stage = 4 → ¬ TC.Acked R a i)
    {w : Fin k} {d : Dec}
    (hall : ∀ j, IsMember R a j → R.pos a j = R.pos a w ∧ (decode (R.lt a j).reg).stage = 4 ∧
      decode (R.lt a j).reg = withDec (decode (R.lt a j).reg) d)
    (hw : IsMember R a w) (hpw : R.pos a w = R.pos a o)
    (htk : (decode (R.lt (a + 1) o).reg).tick = d.oreg.tick)
    (hpo : R.pos (a + 1) o = R.pos a o)
    (ho' : (R.lt (a + 1) o).mem.data.val = 1 ∨ ((R.lt (a + 1) o).mem.data.val = 3 ∧
        (decode (R.lt (a + 1) o).reg).stage = 4 ∧ (decode (R.lt (a + 1) o).reg).mode = 0 ∧
        (decode (R.lt (a + 1) o).reg).head = h ∧
        decRec (decode (R.lt (a + 1) o).reg) = decRec (decode (R.lt a w).reg))) :
    (∀ j, IsMember R (a + 1) j → (decode (R.lt (a + 1) j).reg).stage = 4 ∧
      decRec (decode (R.lt (a + 1) j).reg) = decRec (decode (R.lt a w).reg) ∧
      (decode (R.lt (a + 1) j).reg).mode = 0 ∧ (decode (R.lt (a + 1) j).reg).head = h ∧
      R.pos (a + 1) j = R.pos a o) ∧
    (decode (R.lt (a + 1) o).reg).tick = (decode (R.lt a w).reg).dtgt ∧
    (R.lt (a + 1) o).mem.data.val ≠ 2 ∧
    (∀ c, c ≠ o → (R.lt (a + 1) c).mem.data.val = (R.lt a c).mem.data.val ∧
      (decode (R.lt (a + 1) c).reg).ptr = (decode (R.lt a c).reg).ptr ∧
      (decode (R.lt (a + 1) c).reg).loop0 = (decode (R.lt a c).reg).loop0) := by
  have hne := hc.basic.2.1
  have hdw : (decode (R.lt a w).reg).dtgt = d.oreg.tick := by
    have e := congrArg Reg.dtgt (hall w hw).2.2
    exact e
  have hH : ∀ i, IsMember R a i → (decode (R.lt a i).reg).stage = 4 →
      (decode (R.lt a i).reg).mode = 0 → (decode (R.lt a i).reg).head = h :=
    fun i hi _ _ => (hD i hi).2.1
  have hother : ∀ c, c ≠ o → (R.lt (a + 1) c).mem.data.val = (R.lt a c).mem.data.val ∧
      (decode (R.lt (a + 1) c).reg).ptr = (decode (R.lt a c).reg).ptr ∧
      (decode (R.lt (a + 1) c).reg).loop0 = (decode (R.lt a c).reg).loop0 := by
    intro c hco
    rcases (DSC.f_run R hc c).2 with ⟨e1, e2, -, e4⟩ | ⟨-, hcase⟩
    · refine ⟨?_, e1, e2⟩
      have hr4 : (R.lt a c).mem.data.val < 4 := (R.lt a c).mem.data.isLt
      rcases DSC.role_cases hr4 (hne c) with h1 | h23
      · rw [e4 h1, h1]
      · have hm : IsMember R a c := h23
        exact (DSC.quiet hc c hm (hD c hm).1 (hE c hm)).1
    · exact absurd (DSC.ack_owner4 hlo hH hcase) hco
  have hrec : ∀ j, IsMember R a j →
      decRec (decode (R.lt a j).reg) = decRec (decode (R.lt a w).reg) := by
    intro j hj
    exact (congrArg decRec (hall j hj).2.2).trans
      ((DSC.dr_wd _ _ d).trans (congrArg decRec (hall w hw).2.2).symm)
  refine ⟨fun j hj => ?_, htk.trans hdw.symm, ?_, hother⟩
  · by_cases hjo : j = o
    · subst hjo
      rcases ho' with h1 | ⟨-, e1, e2, e3, e5⟩
      · exfalso; rcases hj with h | h <;> rw [h1] at h <;> exact absurd h (by decide)
      · exact ⟨e1, e5, e2, e3, hpo⟩
    · have hja : IsMember R a j := by
        unfold IsMember at hj ⊢; rw [← (hother j hjo).1]; exact hj
      obtain ⟨hpj, hj4, -⟩ := hall j hja
      obtain ⟨-, -, e3, e4, -, e6, e7⟩ := DSC.quiet hc j hja (hD j hja).1 (hE j hja)
      exact ⟨(e6 hj4).1, (e6 hj4).2.trans (hrec j hja), e3.trans (hD j hja).1,
        e4.trans (hD j hja).2.1, (e7 (Or.inr (Or.inr hj4))).trans (hpj.trans hpw)⟩
  · rcases ho' with h1 | ⟨h3, -⟩
    · rw [h1]; decide
    · rw [h3]; decide

/-! ## Phase 4a: a record that is never executed -/

/-- The invariant of a stop record or a record that leaves DFS mode: the owner keeps the
acknowledged tick, and every DFS-mode member holds the record in `DEC`. -/
def DSC.Stuck {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (o : Fin k)
    (h : ℕ) (r0 : Reg) : Prop :=
  (decode (R.lt u o).reg).tick = r0.dtgt ∧ (R.lt u o).mem.data.val ≠ 2 ∧
  ∀ j, IsMember R u j → (decode (R.lt u j).reg).mode = 0 →
    (decode (R.lt u j).reg).stage = 4 ∧ decRec (decode (R.lt u j).reg) = decRec r0 ∧
      (decode (R.lt u j).reg).head = h

theorem DSC.stuck_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t0 : ℕ} (hinit : InitState R t0) {u : ℕ} (hu : t0 ≤ u)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) {o : Fin k}
    {h : ℕ} {r0 : Reg} (hlo : R.lab o = h)
    (hr0 : r0.dkind = 6 ∨ (r0.dkind ≠ 1 ∧ r0.dmode ≠ 0))
    (hS : DSC.Stuck R u o h r0) : DSC.Stuck R (u + 1) o h r0 := by
  obtain ⟨S1, S2, S3⟩ := hS
  have hne := hc.basic.2.1
  have hH : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
      (decode (R.lt u i).reg).mode = 0 → (decode (R.lt u i).reg).head = h :=
    fun i hi _ hm => (S3 i hi hm).2.2
  -- nobody acknowledges
  have hnoack : ∀ c, (((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)) → False := by
    intro c hcase
    have hco := DSC.ack_owner4 hlo hH hcase
    subst hco
    rcases hcase with ⟨-, g, hg, -, hgm, -, -, htk⟩ | ⟨hm, -, hm0, -, htk⟩
    · exact htk (S1.trans (TC.rg_decRec (S3 g hg hgm).2.1).2.2.2.1.symm)
    · exact htk (S1.trans (TC.rg_decRec (S3 c hm hm0).2.1).2.2.2.1.symm)
  have hrole : ∀ c, (R.lt (u + 1) c).mem.data.val = 2 ∨ (R.lt (u + 1) c).mem.data.val = 3 →
      (R.lt u c).mem.data.val = 2 ∨ (R.lt u c).mem.data.val = 3 := by
    intro c hc'
    have hr4 : (R.lt u c).mem.data.val < 4 := (R.lt u c).mem.data.isLt
    rcases DSC.role_cases hr4 (hne c) with h1 | h23
    · rcases (DSC.f_run R hc c).2 with ⟨-, -, -, e4⟩ | ⟨-, hcase⟩
      · rcases hc' with h | h <;> rw [e4 h1] at h <;> exact absurd h (by decide)
      · exact (hnoack c hcase).elim
    · exact h23
  refine ⟨?_, fun h2 => S2 (DSC.no_new_two R hinit u hu o h2), fun j hj hm0 => ?_⟩
  · rcases (DSC.f_run R hc o).2 with ⟨-, -, e3, -⟩ | ⟨-, hcase⟩
    · exact (e3 S2).trans S1
    · exact (hnoack o hcase).elim
  · have hju := hrole j hj
    rcases TC.gc_run R hc j hju with ⟨e1, e2, e3, e4, -, e6, e7, -⟩ | ⟨hs4, hk6, hAk, -, hcase⟩ |
        ⟨hs3, hm, -⟩ | ⟨-, hm, -, -, -, -, e3, -⟩
    · rw [e3] at hm0
      obtain ⟨q1, q2, q3⟩ := S3 j hju hm0
      exact ⟨e6.mpr q1, (e7 q1).trans q2, e4.trans q3⟩
    · exfalso
      by_cases hmu : (decode (R.lt u j).reg).mode = 0
      · obtain ⟨-, q2, -⟩ := S3 j hju hmu
        have hk := TC.rg_decRec q2
        rcases hcase with ⟨hk1, -⟩ | ⟨-, -, hr1, -⟩ | ⟨-, -, -, -, -, -, hmd, -⟩
        · rcases hr0 with h6 | ⟨h1, -⟩
          · rw [hk.1, h6] at hk1; exact absurd hk1 (by decide)
          · exact h1 (hk.1.symm.trans hk1)
        · rcases hj with h | h <;> rw [hr1] at h <;> exact absurd h (by decide)
        · rw [hmd, hk.2.2.2.2.2.2.1] at hm0
          rcases hr0 with h6 | ⟨-, hdm⟩
          · rw [hk.1, h6] at hk6; exact hk6 rfl
          · exact hdm hm0
      · rcases hcase with ⟨-, -, -, -, -, hmd, -⟩ | ⟨-, -, hr1, -⟩ |
            ⟨-, -, -, -, -, -, hmd, -⟩
        · exact hmu (hmd ▸ hm0)
        · rcases hj with h | h <;> rw [hr1] at h <;> exact absurd h (by decide)
        · rw [hmd] at hm0
          have hk := (hc.deck j hju hs4).2.1 hmu
          have hd := (hc.deck j hju hs4).2.2
          rcases hk with hk | hk | hk
          · exact hd (Or.inl hk) hm0
          · exact hd (Or.inr hk) hm0
          · exact hk6 hk
    · exfalso
      have := (S3 j hju hm).1
      rw [hs3] at this; exact absurd this (by decide)
    · exfalso; rw [e3] at hm0; exact hm hm0

/-! ## Phase 4b: executing the record -/

theorem DSC.ne_of {x a b : ℕ} (h1 : x = a) (h2 : x = b) (hab : a ≠ b) : False :=
  hab (h1.symm.trans h2)

/-- **During the execution** of the acknowledged record `r0` (from the barrier `s` on): pointers
as at `s`; the owner keeps the acknowledged tick; unsettled agents other than the designee stay
unsettled; a settled designee has `par = h + 1`; every member still holds the record (in `DEC`
at `x`) or has executed it (in stage `0` at `y` with the new group fields). -/
def DSC.Post {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (s u : ℕ) (o : Fin k)
    (h : ℕ) (r0 : Reg) (x y : Fin n) : Prop :=
  (∀ c, (decode (R.lt u c).reg).ptr = (decode (R.lt s c).reg).ptr ∧
    (decode (R.lt u c).reg).loop0 = (decode (R.lt s c).reg).loop0) ∧
  (decode (R.lt u o).reg).tick = r0.dtgt ∧ (R.lt u o).mem.data.val ≠ 2 ∧
  (∀ c, R.lab c + 1 ≠ r0.dnew → (R.lt s c).mem.data.val = 2 → (R.lt u c).mem.data.val = 2) ∧
  (∀ c, R.lab c + 1 = r0.dnew → (R.lt u c).mem.data.val ≠ 2 →
    (decode (R.lt u c).reg).par = h + 1) ∧
  (∀ i, IsMember R u i →
    ((decode (R.lt u i).reg).stage = 4 ∧ decRec (decode (R.lt u i).reg) = decRec r0 ∧
      (decode (R.lt u i).reg).mode = 0 ∧ (decode (R.lt u i).reg).head = h ∧ R.pos u i = x) ∨
    ((decode (R.lt u i).reg).stage = 0 ∧ R.lab i + 1 ≠ r0.dnew ∧
      (decode (R.lt u i).reg).gsz = r0.dG ∧ (decode (R.lt u i).reg).mode = 0 ∧
      (decode (R.lt u i).reg).head = r0.dhead ∧ R.pos u i = y))

open Classical in
/-- **No member leaves stage `0` before the next barrier**: with a holder left, the executed
members at `y` are the `dG` members outside `DEC`, so every holder is the designee; the owner
the advancing member found is then the designee itself, standing at its own (unvisited) home,
which is the visited home of `o`. Without a holder the group is at a barrier. -/
theorem DSC.no_advance {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) {o : Fin k}
    {h : ℕ} {r0 : Reg} {x y : Fin n} (hlo : R.lab o = h)
    (hdn : r0.dkind ≠ 2 → r0.dnew = 0) (hdn2 : r0.dkind = 2 → r0.dnew = r0.dhead + 1)
    (hy : r0.dkind ≠ 1 → y = TC.mvP R.G x r0.dport)
    (hK : r0.dkind = 1 ∨ r0.dkind = 2 ∨ r0.dkind = 3)
    (hnb : ¬ Barrier R u)
    (P2 : (decode (R.lt u o).reg).tick = r0.dtgt ∧ (R.lt u o).mem.data.val ≠ 2)
    (P6 : ∀ i, IsMember R u i →
      ((decode (R.lt u i).reg).stage = 4 ∧ decRec (decode (R.lt u i).reg) = decRec r0 ∧
        (decode (R.lt u i).reg).mode = 0 ∧ (decode (R.lt u i).reg).head = h ∧ R.pos u i = x) ∨
      ((decode (R.lt u i).reg).stage = 0 ∧ R.lab i + 1 ≠ r0.dnew ∧
        (decode (R.lt u i).reg).gsz = r0.dG ∧ (decode (R.lt u i).reg).mode = 0 ∧
        (decode (R.lt u i).reg).head = r0.dhead ∧ R.pos u i = y))
    (i : Fin k) (hi : IsMember R u i) (hi0 : (decode (R.lt u i).reg).stage = 0)
    (a' : Fin k) (hpa : R.pos u a' = R.pos u i) (hla : R.lab a' = (decode (R.lt u i).reg).head)
    (hcard : (Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧ IsMember R u j ∧
        ((decode (R.lt u j).reg).stage = 0 ∨ (decode (R.lt u j).reg).stage = 1))).card =
      (decode (R.lt u i).reg).gsz) : False := by
  -- the executed members
  have hex : ∀ b, IsMember R u b → (decode (R.lt u b).reg).stage ≠ 4 →
      (decode (R.lt u b).reg).stage = 0 ∧ R.pos u b = y ∧ R.lab b + 1 ≠ r0.dnew ∧
      (decode (R.lt u b).reg).gsz = r0.dG ∧ (decode (R.lt u b).reg).head = r0.dhead := by
    intro b hb h4
    rcases P6 b hb with ⟨hs, -⟩ | ⟨hs, hl, hg, -, hh, hp⟩
    · exact absurd hs h4
    · exact ⟨hs, hp, hl, hg, hh⟩
  obtain ⟨-, hpi, -, hgi, hhi⟩ := hex i hi (by rw [hi0]; decide)
  by_cases hhold : ∃ j, IsMember R u j ∧ (decode (R.lt u j).reg).stage = 4
  swap
  · push Not at hhold
    apply hnb
    refine ⟨⟨i, hi⟩, fun p q hp hq => ?_⟩
    obtain ⟨hp0, hpp, -⟩ := hex p hp (hhold p hp)
    obtain ⟨-, hqp, -⟩ := hex q hq (hhold q hq)
    exact ⟨hpp.trans hqp.symm, hp0⟩
  obtain ⟨j, hj, hj4⟩ := hhold
  obtain ⟨-, hjr, hjm, hjh, hjx⟩ := (P6 j hj).resolve_right (fun hh => by
    rw [hh.1] at hj4; exact absurd hj4 (by decide))
  have hk := TC.rg_decRec hjr
  have hDfs : TC.DfsRec R u j := ⟨hj, hj4, hjm, by rw [hk.1]; exact hK⟩
  have hAck : TC.Acked R u j := by
    intro o' _ hlo' _
    have : o' = o := R.hlab (hlo'.trans (hjh.trans hlo.symm))
    subst this
    rw [hk.2.2.2.1]; exact P2.1
  have hcnt := (hc.count j hDfs).1 hAck
  have hBC : (Finset.univ.filter (fun b => IsMember R u b ∧ (decode (R.lt u b).reg).stage ≠ 4)) =
      (Finset.univ.filter (fun b => R.pos u b = R.pos u i ∧ IsMember R u b ∧
        ((decode (R.lt u b).reg).stage = 0 ∨ (decode (R.lt u b).reg).stage = 1))) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb, hb4⟩
      obtain ⟨hb0, hbp, -⟩ := hex b hb hb4
      exact ⟨hbp.trans hpi.symm, hb, Or.inl hb0⟩
    · rintro ⟨-, hb, hb01⟩
      refine ⟨hb, fun h4 => ?_⟩
      rcases hb01 with h0 | h1
      · rw [h0] at h4; exact absurd h4 (by decide)
      · rw [h1] at h4; exact absurd h4 (by decide)
  rw [hBC, hcard, hgi, hk.2.2.2.2.1] at hcnt
  have hA0 : (Finset.univ.filter (fun b => IsMember R u b ∧ (decode (R.lt u b).reg).stage = 4 ∧
      (decode (R.lt u b).reg).dnew ≠ R.lab b + 1)).card = 0 := by
    generalize (Finset.univ.filter (fun b => IsMember R u b ∧ (decode (R.lt u b).reg).stage = 4 ∧
      (decode (R.lt u b).reg).dnew ≠ R.lab b + 1)).card = m at hcnt
    generalize r0.dG = g at hcnt
    omega
  have hjd : (decode (R.lt u j).reg).dnew = R.lab j + 1 := by
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun b => IsMember R u b ∧
        (decode (R.lt u b).reg).stage = 4 ∧ (decode (R.lt u b).reg).dnew ≠ R.lab b + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj4, hne⟩
    rw [Finset.card_eq_zero] at hA0
    rw [hA0] at hmem
    exact Finset.notMem_empty _ hmem
  rw [hk.2.2.1] at hjd
  have hK2 : r0.dkind = 2 := by
    by_contra h2
    rw [hdn h2] at hjd
    exact Nat.succ_ne_zero _ hjd.symm
  have hlj : R.lab j = r0.dhead := by
    have := (hdn2 hK2).symm.trans hjd
    exact (Nat.succ_injective this).symm
  have haj : a' = j := R.hlab (hla.trans (hhi.trans hlj.symm))
  subst haj
  have hyx : y = x := hpi.symm.trans (hpa.symm.trans hjx)
  have hy' := hy (by rw [hK2]; decide)
  -- `j` is designated forward: its home is unvisited
  have hDF : TC.DesigF R u a' := ⟨hj, hj4, by rw [hk.1]; exact hK2, by rw [hk.2.2.1]; exact hjd⟩
  have hnv := hc.homes.2.2.2 a' hDF
  have hhome := hc.tree.2.1 a' ⟨hj, hj4, by rw [hk.2.2.1]; exact hjd,
    Or.inl (by rw [hk.1]; exact hK2)⟩
  rw [hjx, hk.2.1, ← hy', hyx] at hhome
  -- the home of `o` is `x`, visited
  obtain ⟨o', ho1, -, ho3⟩ := hc.mode.1 a' hj hjm
  have : o' = o := R.hlab (ho1.trans (hjh.trans hlo.symm))
  subst this
  have hbase : TC.baseOf R u a' = x := by
    unfold TC.baseOf
    rw [ite_eq_right (by rw [hj4]; decide)]
    exact hjx
  have hr4 : (R.lt u o').mem.data.val < 4 := (R.lt u o').mem.data.isLt
  have hvis := hc.homes.2.1 o' (by
    rcases DSC.role_cases hr4 (hc.basic.2.1 o') with h1 | h2 | h3
    · exact Or.inl h1
    · exact absurd h2 P2.2
    · exact Or.inr h3)
  rw [ho3, hbase] at hvis
  rw [hhome] at hnv
  exact hnv hvis

theorem DSC.post_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t0 : ℕ} (hinit : InitState R t0) {u : ℕ} (hu : t0 ≤ u)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) {s : ℕ} {o : Fin k}
    {h : ℕ} {r0 : Reg} {x y : Fin n} (hlo : R.lab o = h)
    (hdn : r0.dkind ≠ 2 → r0.dnew = 0) (hdn2 : r0.dkind = 2 → r0.dnew = r0.dhead + 1)
    (hy : r0.dkind ≠ 1 → y = TC.mvP R.G x r0.dport) (hy1 : r0.dkind = 1 → y = x)
    (hK : r0.dkind = 1 ∨ r0.dkind = 2 ∨ r0.dkind = 3) (hdm : r0.dmode = 0)
    (hnb : ¬ Barrier R u) (hP : DSC.Post R s u o h r0 x y) : DSC.Post R s (u + 1) o h r0 x y := by
  obtain ⟨P1, T1, T2, P3, P4, P6⟩ := hP
  have hne := hc.basic.2.1
  have hhold : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
      decRec (decode (R.lt u i).reg) = decRec r0 ∧ (decode (R.lt u i).reg).mode = 0 ∧
        (decode (R.lt u i).reg).head = h ∧ R.pos u i = x := by
    intro i hi h4
    rcases P6 i hi with ⟨-, q⟩ | ⟨h0, -⟩
    · exact q
    · rw [h0] at h4; exact absurd h4 (by decide)
  have hH : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
      (decode (R.lt u i).reg).mode = 0 → (decode (R.lt u i).reg).head = h :=
    fun i hi h4 _ => (hhold i hi h4).2.2.1
  have hnoack : ∀ c, (((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)) → False := by
    intro c hcase
    have hco := DSC.ack_owner4 hlo hH hcase
    subst hco
    rcases hcase with ⟨-, g, hg, -, -, -, hg4, htk⟩ | ⟨hm, hm4, -, -, htk⟩
    · exact htk (T1.trans (TC.rg_decRec (hhold g hg hg4).1).2.2.2.1.symm)
    · exact htk (T1.trans (TC.rg_decRec (hhold c hm hm4).1).2.2.2.1.symm)
  have hkeep : ∀ c, (decode (R.lt (u + 1) c).reg).ptr = (decode (R.lt u c).reg).ptr ∧
      (decode (R.lt (u + 1) c).reg).loop0 = (decode (R.lt u c).reg).loop0 ∧
      ((R.lt u c).mem.data.val ≠ 2 →
        (decode (R.lt (u + 1) c).reg).tick = (decode (R.lt u c).reg).tick) ∧
      ((R.lt u c).mem.data.val = 1 → (R.lt (u + 1) c).mem.data.val = 1) := by
    intro c
    rcases (DSC.f_run R hc c).2 with e | ⟨-, hcase⟩
    · exact e
    · exact (hnoack c hcase).elim
  have hrole : ∀ c, IsMember R (u + 1) c → IsMember R u c := by
    intro c hc'
    have hr4 : (R.lt u c).mem.data.val < 4 := (R.lt u c).mem.data.isLt
    rcases DSC.role_cases hr4 (hne c) with h1 | h23
    · rcases hc' with h | h <;> rw [(hkeep c).2.2.2 h1] at h <;> exact absurd h (by decide)
    · exact h23
  refine ⟨fun c => ⟨(hkeep c).1.trans (P1 c).1, (hkeep c).2.1.trans (P1 c).2⟩,
    ((hkeep o).2.2.1 T2).trans T1, fun h2 => T2 (DSC.no_new_two R hinit u hu o h2),
    fun c hl hs2 => ?_, fun c hl hn2 => ?_, fun i hi => ?_⟩
  · -- an unsettled agent other than the designee stays unsettled
    have h2 := P3 c hl hs2
    by_contra hn
    obtain ⟨h4, hd, -⟩ := DSC.leave2 hc c h2 hn
    have hk := TC.rg_decRec (hhold c (Or.inl h2) h4).1
    exact hl (hk.2.2.1 ▸ hd).symm
  · -- the settled designee recorded its parent
    have hpar := (DSC.f_run R hc c).1 (fun hh => hn2 hh.2)
    rw [hpar]
    by_cases h2 : (R.lt u c).mem.data.val = 2
    · obtain ⟨h4, hd, -⟩ := DSC.leave2 hc c h2 hn2
      obtain ⟨hr, -, hhc, -⟩ := hhold c (Or.inl h2) h4
      have hk := TC.rg_decRec hr
      have hK2 : r0.dkind = 2 := by
        by_contra hk2
        rw [hdn hk2] at hl
        exact Nat.succ_ne_zero _ hl
      have hm1 := (hc.recd.1 c ⟨Or.inl h2, h4, by rw [hk.1]; exact hK2, hd⟩).1
      rw [hm1, hhc]
    · exact P4 c hl h2
  · -- the members
    have hiu := hrole i hi
    rcases P6 i hiu with ⟨hs4, hr, hm, hh, hp⟩ | ⟨hs0, hl, hg, hm, hh, hp⟩
    · have hk := TC.rg_decRec hr
      rcases TC.gc_run R hc i hiu with ⟨-, -, e3, e4, -, e6, e7, e8, -⟩ |
          ⟨-, -, -, -, hcase⟩ | ⟨hs3, -⟩ | ⟨hs0, -⟩
      · left
        refine ⟨e6.mpr hs4, (e7 hs4).trans hr, e3.trans hm, e4.trans hh, ?_⟩
        rcases e8 with e | ⟨-, h12, -⟩
        · exact e.trans hp
        · exfalso
          rcases h12 with h1 | h2
          · exact DSC.ne_of hs4 h1 (by decide)
          · exact DSC.ne_of hs4 h2 (by decide)
      · right
        have hsh := hc.shape.2.2.2.1 i hiu hs4
        rcases hcase with ⟨hk1, -, hp', hs0', hg', hm', hh', -⟩ | ⟨-, -, hr1, -⟩ |
            ⟨hk1, hdn', -, hp', hs0', hg', hm', hh', -⟩
        · obtain ⟨-, hdG, -, hdH, -⟩ := hsh hk1
          have hK1 : r0.dkind = 1 := hk.1 ▸ hk1
          refine ⟨hs0', ?_, ?_, hm'.trans hm, ?_, ?_⟩
          · rw [hdn (by rw [hK1]; decide)]; exact Nat.succ_ne_zero _
          · rw [hg', ← hdG, hk.2.2.2.2.1]
          · rw [hh', ← hdH, hk.2.2.2.2.2.1]
          · rw [hp', hp, hy1 hK1]
        · exfalso
          rcases hi with h | h <;> rw [hr1] at h <;> exact absurd h (by decide)
        · refine ⟨hs0', fun e => hdn' (by rw [hk.2.2.1]; exact e.symm), by rw [hg', hk.2.2.2.2.1],
            by rw [hm', hk.2.2.2.2.2.2.1, hdm], by rw [hh', hk.2.2.2.2.2.1], ?_⟩
          rw [hp', hp, hk.2.1, hy (by rw [← hk.1]; exact hk1)]
      · exfalso; exact DSC.ne_of hs4 hs3 (by decide)
      · exfalso; exact DSC.ne_of hs4 hs0 (by decide)
    · rcases TC.gc_run R hc i hiu with ⟨-, e2, e3, e4, -, -, -, e8, e9, -⟩ |
          ⟨hs4, -⟩ | ⟨hs3, -⟩ | ⟨-, hm0, -⟩
      · rcases e9 hs0 with h0 | ⟨-, -, ⟨a', hpa, hla, -⟩, hcard⟩
        · right
          refine ⟨h0, hl, e2.trans hg, e3.trans hm, e4.trans hh, ?_⟩
          rcases e8 with e | ⟨-, h12, -⟩
          · exact e.trans hp
          · exfalso
            rcases h12 with h1 | h2
            · exact DSC.ne_of hs0 h1 (by decide)
            · exact DSC.ne_of hs0 h2 (by decide)
        · exact (DSC.no_advance hc hlo hdn hdn2 hy hK hnb ⟨T1, T2⟩ P6 i hiu hs0 a' hpa hla
            hcard).elim
      · exfalso; exact DSC.ne_of hs0 hs4 (by decide)
      · exfalso; exact DSC.ne_of hs0 hs3 (by decide)
      · exfalso; exact hm0 hm

/-! ## Counting lemmas and the interval facts -/

theorem DSC.card_split {k : ℕ} (P Q : Fin k → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred (fun c => P c ∧ Q c)] (j : Fin k) (hj : P j ∧ ¬ Q j)
    (huniq : ∀ c, P c → ¬ Q c → c = j) :
    (Finset.univ.filter (fun c => P c ∧ Q c)).card + 1 = (Finset.univ.filter P).card := by
  have e : Finset.univ.filter P = insert j (Finset.univ.filter (fun c => P c ∧ Q c)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hc
      by_cases hq : Q c
      · exact Or.inr ⟨hc, hq⟩
      · exact Or.inl (huniq c hc hq)
    · rintro (rfl | ⟨hc, -⟩)
      · exact hj.1
      · exact hc
  rw [e, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  exact fun _ => hj.2

theorem DSC.sum_le {k : ℕ} (f g : Fin k → ℕ) (o : Fin k) (X : ℕ) (hfg : ∀ c, c ≠ o → f c = g c)
    (ho : f o + X ≤ g o) :
    Finset.univ.sum f + X ≤ Finset.univ.sum g := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ o), ← Finset.add_sum_erase _ g (Finset.mem_univ o)]
  have : ∑ x ∈ Finset.univ.erase o, f x = ∑ x ∈ Finset.univ.erase o, g x :=
    Finset.sum_congr rfl (fun c hc => hfg c (Finset.ne_of_mem_erase hc))
  rw [this]
  omega

/-- **No barrier is entered strictly inside the interval** (the DFS barriers by `hnone`, a
Retrace barrier because Retrace mode is permanent and `t'` is a DFS barrier). -/
theorem DSC.no_entry {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    {t t' : ℕ} (ht : t0 ≤ t) (hb' : DfsBarrier R t')
    (hnone : ∀ u, t ≤ u → u + 1 < t' → ¬ (¬ Barrier R u ∧ DfsBarrier R (u + 1)))
    (v : ℕ) (hv : t ≤ v) (hv' : v + 1 < t') (hn : ¬ Barrier R v) : ¬ Barrier R (v + 1) := by
  intro hB
  by_cases hm : ∃ i, IsMember R (v + 1) i ∧ (decode (R.lt (v + 1) i).reg).mode = 0
  · exact hnone v hv hv' ⟨hn, hB, hm⟩
  · push Not at hm
    obtain ⟨i, hi, hi0⟩ := hb'.2
    exact DSC.allRet R hroot hinit (v + 1) (by omega) hm t' (by omega) i hi hi0

theorem DSC.no_barrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    {t t' : ℕ} (ht : t0 ≤ t) (hb' : DfsBarrier R t')
    (hnone : ∀ u, t ≤ u → u + 1 < t' → ¬ (¬ Barrier R u ∧ DfsBarrier R (u + 1)))
    (s : ℕ) (hs : t ≤ s) (hn : ¬ Barrier R s) : ∀ v, s ≤ v → v < t' → ¬ Barrier R v := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => exact fun _ => hn
  | succ v hv ih =>
    intro hv'
    exact DSC.no_entry R hroot hinit ht hb' hnone v (by omega) hv' (ih (by omega))

/-! ## The proof of `dfsBarrier_cases` -/

theorem DSC.minB (p k D : ℕ) (hp : min p (k + D + 8) ≤ k + 1) : min p (k + D + 8) = p := by
  rcases le_total p (k + D + 8) with h | h
  · exact min_eq_left h
  · rw [min_eq_right h] at hp; omega

theorem DSC.w_k1b (p G k : ℕ) (hp : p ≤ k + 1) (hG : G ≤ k) :
    p + (2 * k + 3) * 0 + G ≤ 1 + (2 * k + 3) * 1 := by omega

theorem DSC.le_kD (k D : ℕ) : D ≤ k + D + 8 := by omega

theorem DSC.w_le (p p' l c X : ℕ) (h : p + X ≤ p') : p + c * l + X ≤ p' + c * l := by omega

theorem DSC.cases_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    {t t' : ℕ} (ht : t0 ≤ t) (htt : t < t') (hb : DfsBarrier R t) (hb' : DfsBarrier R t')
    (hent : ¬ Barrier R (t' - 1))
    (hnone : ∀ u, t ≤ u → u + 1 < t' → ¬ (¬ Barrier R u ∧ DfsBarrier R (u + 1))) :
    (unsettledCount R t' + 1 = unsettledCount R t ∧ ptrWeight R t ≤ ptrWeight R t' ∧
        ∃ o, R.lab o = headOf R t' ∧ (R.lt t' o).mem.data.val ≠ 2 ∧
          (decode (R.lt t' o).reg).par = headOf R t + 1) ∨
      (unsettledCount R t' = unsettledCount R t ∧ ptrWeight R t ≤ ptrWeight R t' ∧
        ∃ o, R.lab o = headOf R t ∧ (R.lt t o).mem.data.val ≠ 2 ∧
          (decode (R.lt t o).reg).par = headOf R t' + 1) ∨
      (unsettledCount R t' = unsettledCount R t ∧ headOf R t' = headOf R t ∧
        ptrWeight R t + memberCount R t ≤ ptrWeight R t') := by
  classical
  have hbB := hb.1
  obtain ⟨i0, hi0, hm0⟩ := hb.2
  obtain ⟨homeT, discT, hcT⟩ := DSC.cert_of_init R hroot hinit t ht
  obtain ⟨o, hlo, hto, -⟩ := hcT.mode.1 i0 hi0 hm0
  have ho_t : (R.lt t o).mem.data.val ≠ 2 := by
    rcases hto with h1 | h3 | hdf
    · rw [h1]; decide
    · rw [h3]; decide
    · exfalso
      exact DSC.ne_of (hbB.2 o o hdf.1 hdf.1).2 hdf.2.1 (by decide)
  have hP0 := DSC.pre_init hcT hbB hi0 hm0 o
  generalize hhd : (decode (R.lt t i0).reg).head = h at hlo hP0
  generalize hGd : (decode (R.lt t i0).reg).gsz = G0 at hP0
  have hlo' : R.lab o = h := hlo
  -- the first round in which the owner flips its tick
  have hex : ∃ m, t + m < t' ∧
      (decode (R.lt (t + m + 1) o).reg).tick ≠ (decode (R.lt (t + m) o).reg).tick := by
    by_contra hno
    push Not at hno
    have hPt' := DSC.pre_iter R hroot hinit ht hlo' ho_t hP0 t' htt.le (fun v h1 h2 => by
      have := hno (v - t) (by omega)
      rwa [show t + (v - t) = v by omega] at this)
    obtain ⟨-, -, -, -, -, -, PF⟩ := hPt'
    rcases PF with hall | ⟨i, hi, hs⟩
    · exact hent (hall (t' - 1) (by omega) (by omega))
    · exact hs (hb'.1.2 i i hi hi).2
  have hspec := Nat.find_spec hex
  have hmin : ∀ v, t ≤ v → v < t + Nat.find hex →
      (decode (R.lt (v + 1) o).reg).tick = (decode (R.lt v o).reg).tick := by
    intro v h1 h2
    have := Nat.find_min hex (show v - t < Nat.find hex by omega)
    push Not at this
    rw [show t + (v - t) = v by omega] at this
    exact this (by omega)
  generalize Nat.find hex = m at hspec hmin
  obtain ⟨ha, hflip⟩ := hspec
  have hta : t ≤ t + m := Nat.le_add_right _ _
  generalize t + m = a at ha hflip hmin hta
  have hPa := DSC.pre_iter R hroot hinit ht hlo' ho_t hP0 a hta hmin
  obtain ⟨PA, PB, PC1, PC2, PD, PE, -⟩ := hPa
  obtain ⟨homeA, discA, hcA⟩ := DSC.cert_of_init R hroot hinit a (by omega)
  have ho_a : (R.lt a o).mem.data.val ≠ 2 := by rw [PA o]; exact ho_t
  obtain ⟨w, hw, hpw, hall, hptr, hloop, htk, hpo, ho'⟩ :=
    DSC.ack_round hcA hlo' ho_a PD PE hflip
  have F1 := DSC.dd_tick (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G0
  have F3 := DSC.dd_k1 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G0
  have F4 := DSC.dd_k2 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G0
  have F5 := DSC.dd_k3 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G0
  have hmsm := TC.ta_member_at R a w
  generalize decideDfs (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G0 = d at hall hptr hloop F1 F3 F4 F5
  obtain ⟨AA1, AA2, AA3, AA4⟩ := DSC.after_ack hcA hlo' PD PE hall hw hpw (htk.trans F1.symm) hpo ho'
  have e := (hall w hw).2.2
  have hkd : (decode (R.lt a w).reg).dkind = d.kind := congrArg Reg.dkind e
  have hnd : (decode (R.lt a w).reg).dnew = d.new := congrArg Reg.dnew e
  have hhd' : (decode (R.lt a w).reg).dhead = d.head' := congrArg Reg.dhead e
  have hmd : (decode (R.lt a w).reg).dmode = d.mode' := congrArg Reg.dmode e
  have hw4 := (hall w hw).2.1
  have hwm := (PD w hw).1
  have hkind := (hcA.deck w hw hw4).1 hwm
  have hsh5 := hcA.shape.2.2.2.2.1 w hw hw4 hwm
  have hnbs : ¬ Barrier R (a + 1) := fun hB => by
    obtain ⟨⟨i, hi⟩, hb2⟩ := hB
    exact DSC.ne_of (AA1 i hi).1 (hb2 i i hi hi).2 (by decide)
  have hnb := DSC.no_barrier R hroot hinit ht hb' hnone (a + 1) (by omega) hnbs
  by_cases hst : (decode (R.lt a w).reg).dkind = 6 ∨
      ((decode (R.lt a w).reg).dkind ≠ 1 ∧ (decode (R.lt a w).reg).dmode ≠ 0)
  · exfalso
    have hS : ∀ u, a + 1 ≤ u → u ≤ t' → DSC.Stuck R u o h (decode (R.lt a w).reg) := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => ⟨AA2, AA3, fun j hj _ => ⟨(AA1 j hj).1, (AA1 j hj).2.1, (AA1 j hj).2.2.2.1⟩⟩
      | succ u hu ih =>
        intro hu'
        obtain ⟨hm', dc', hcU⟩ := DSC.cert_of_init R hroot hinit u (by omega)
        exact DSC.stuck_step hinit (by omega) hcU hlo' hst (ih (by omega))
    obtain ⟨-, -, S3⟩ := hS t' (by omega) le_rfl
    obtain ⟨i, hi, hi0⟩ := hb'.2
    exact DSC.ne_of (S3 i hi hi0).1 (hb'.1.2 i i hi hi).2 (by decide)
  push Not at hst
  obtain ⟨hn6, hst⟩ := hst
  have hK : (decode (R.lt a w).reg).dkind = 1 ∨ (decode (R.lt a w).reg).dkind = 2 ∨
      (decode (R.lt a w).reg).dkind = 3 := by
    rcases hkind with h1 | h2 | h3 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exact absurd h6 hn6
  have hdm : (decode (R.lt a w).reg).dmode = 0 := by
    by_cases h1 : (decode (R.lt a w).reg).dkind = 1
    · exact hsh5.2.2 (by rw [h1]; decide)
    · exact hst h1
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
  -- the designee of a forward move
  have hdes : (decode (R.lt a w).reg).dkind = 2 → ∃ j, (R.lt a j).mem.data.val = 2 ∧
      R.lab j + 1 = (decode (R.lt a w).reg).dnew := by
    intro h2
    obtain ⟨mv, hmv, hr2, hl⟩ := (F4 (hkd.symm.trans h2)).2.2.2 (hmd.symm.trans hdm)
    obtain ⟨j, -, -, rfl⟩ := hmsm mv hmv
    refine ⟨j, hr2, ?_⟩
    rw [hdn2 h2, hhd', ← hl, DSC.viewOf_lab R a j]
  obtain ⟨y, hy, hy1⟩ : ∃ y : Fin n, ((decode (R.lt a w).reg).dkind ≠ 1 →
      y = TC.mvP R.G (R.pos a o) (decode (R.lt a w).reg).dport) ∧
      ((decode (R.lt a w).reg).dkind = 1 → y = R.pos a o) :=
    ⟨if (decode (R.lt a w).reg).dkind = 1 then R.pos a o
      else TC.mvP R.G (R.pos a o) (decode (R.lt a w).reg).dport,
      fun h1 => ite_eq_right h1, fun h1 => ite_eq_left h1⟩
  have hPI : DSC.Post R (a + 1) (a + 1) o h (decode (R.lt a w).reg) (R.pos a o) y := by
    refine ⟨fun c => ⟨rfl, rfl⟩, AA2, AA3, fun c _ h2 => h2, fun c hl hn2 => ?_,
      fun i hi => Or.inl ⟨(AA1 i hi).1, (AA1 i hi).2.1, (AA1 i hi).2.2.1, (AA1 i hi).2.2.2.1,
        (AA1 i hi).2.2.2.2⟩⟩
    exfalso
    by_cases h2 : (decode (R.lt a w).reg).dkind = 2
    · obtain ⟨j, hj2, hjl⟩ := hdes h2
      have hcj : c = j := R.hlab (Nat.succ_injective (hl.trans hjl.symm))
      subst hcj
      have hco : c ≠ o := fun e => ho_a (e ▸ hj2)
      exact hn2 ((AA4 c hco).1.trans hj2)
    · rw [hdn h2] at hl; exact Nat.succ_ne_zero _ hl
  have hPost : ∀ u, a + 1 ≤ u → u ≤ t' →
      DSC.Post R (a + 1) u o h (decode (R.lt a w).reg) (R.pos a o) y := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => hPI
    | succ u hu ih =>
      intro hu'
      obtain ⟨hm', dc', hcU⟩ := DSC.cert_of_init R hroot hinit u (by omega)
      exact DSC.post_step hinit (by omega) hcU hlo' hdn hdn2 hy hy1 hK hdm
        (hnb u hu (by omega)) (ih (by omega))
  obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6⟩ := hPost t' (by omega) le_rfl
  have hX : ∀ i, IsMember R t' i → (decode (R.lt t' i).reg).stage = 0 ∧
      R.lab i + 1 ≠ (decode (R.lt a w).reg).dnew ∧
      (decode (R.lt t' i).reg).gsz = (decode (R.lt a w).reg).dG ∧
      (decode (R.lt t' i).reg).mode = 0 ∧
      (decode (R.lt t' i).reg).head = (decode (R.lt a w).reg).dhead ∧ R.pos t' i = y :=
    fun i hi => (Q6 i hi).resolve_left (fun hh => DSC.ne_of hh.1 (hb'.1.2 i i hi hi).2 (by decide))
  have hHt' : headOf R t' = (decode (R.lt a w).reg).dhead := by
    have hexm : ∃ i, IsMember R t' i := hb'.1.1
    unfold headOf
    rw [dite_eq_left hexm]
    exact (hX _ (Classical.choose_spec hexm)).2.2.2.2.1
  have hHt : headOf R t = h := by
    unfold headOf
    rw [dite_eq_left hbB.1]
    exact (hP0.2.2.2.2.1 _ (Classical.choose_spec hbB.1)).2.1
  -- roles at `t'`
  have hR1 : ∀ c, (R.lt t' c).mem.data.val = 2 ↔
      ((R.lt t c).mem.data.val = 2 ∧ R.lab c + 1 ≠ (decode (R.lt a w).reg).dnew) := by
    intro c
    constructor
    · intro h2'
      have hs2 := DSC.no_new_two_iter R hinit (a + 1) (by omega) t' (by omega) c h2'
      have hco : c ≠ o := fun e => AA3 (e ▸ hs2)
      refine ⟨(PA c).symm.trans ((AA4 c hco).1.symm.trans hs2), fun hl => ?_⟩
      exact (hX c (Or.inl h2')).2.1 hl
    · rintro ⟨ht2, hl⟩
      have ha2 : (R.lt a c).mem.data.val = 2 := (PA c).trans ht2
      have hco : c ≠ o := fun e => ho_a (e ▸ ha2)
      exact Q4 c hl ((AA4 c hco).1.trans ha2)
  have hU : unsettledCount R t' = (Finset.univ.filter (fun c => (R.lt t c).mem.data.val = 2 ∧
      R.lab c + 1 ≠ (decode (R.lt a w).reg).dnew)).card := by
    unfold unsettledCount
    exact congrArg Finset.card (Finset.filter_congr (fun c _ => hR1 c))
  -- pointers
  have hpo' : (decode (R.lt t' o).reg).ptr = min d.oreg.ptr (k + D + 8) :=
    (Q1 o).1.trans hptr
  have hlo0' : (decode (R.lt t' o).reg).loop0 = min d.oreg.loop0 (k + D + 8) :=
    (Q1 o).2.trans hloop
  have hpt : (viewOf (R.lt a o)).r.ptr = (decode (R.lt t o).reg).ptr := (PB o).1
  have hlt : (viewOf (R.lt a o)).r.loop0 = (decode (R.lt t o).reg).loop0 := (PB o).2
  have hfg : ∀ c, c ≠ o → (decode (R.lt t c).reg).ptr + (2 * k + 3) * (decode (R.lt t c).reg).loop0 =
      (decode (R.lt t' c).reg).ptr + (2 * k + 3) * (decode (R.lt t' c).reg).loop0 := by
    intro c hco
    rw [(Q1 c).1, (Q1 c).2, (AA4 c hco).2.1, (AA4 c hco).2.2, (PB c).1, (PB c).2]
  have hbdo : ∀ x ∈ (decode (R.lt t o).reg).toList, x ≤ k + D + 8 := TC.rm_bd R hcT.basic o
  have hloopB : min (decode (R.lt t o).reg).loop0 (k + D + 8) = (decode (R.lt t o).reg).loop0 :=
    min_eq_left (hbdo _ (by simp [Reg.toList]))
  have hptrB : min (decode (R.lt t o).reg).ptr (k + D + 8) = (decode (R.lt t o).reg).ptr :=
    min_eq_left (hbdo _ (by simp [Reg.toList]))
  have hW : ∀ X, (decode (R.lt t o).reg).ptr + (2 * k + 3) * (decode (R.lt t o).reg).loop0 + X ≤
      (decode (R.lt t' o).reg).ptr + (2 * k + 3) * (decode (R.lt t' o).reg).loop0 →
      ptrWeight R t + X ≤ ptrWeight R t' := by
    intro X hX'
    unfold ptrWeight
    exact DSC.sum_le _ _ o X hfg hX'
  have hU0 : (decode (R.lt a w).reg).dkind ≠ 2 → unsettledCount R t' = unsettledCount R t := by
    intro h2
    rw [hU]
    unfold unsettledCount
    exact congrArg Finset.card (Finset.filter_congr (fun c _ => by
      rw [hdn h2]; exact ⟨fun hh => hh.1, fun hh => ⟨hh, Nat.succ_ne_zero _⟩⟩))
  have hmc : memberCount R t = G0 := by
    unfold memberCount
    rw [← hGd]
    exact hcT.group.2.2.2 (fun i hi h4 => DSC.ne_of (hbB.2 i i hi hi).2 h4 (by decide)) i0 hi0
  have hGk : G0 ≤ k := by
    rw [← hmc]
    unfold memberCount
    exact (Finset.card_le_univ _).trans (by simp)
  rcases hK with hK1 | hK2 | hK3
  · -- batch
    right; right
    obtain ⟨-, -, hpk⟩ := F3 (hkd.symm.trans hK1)
    have hdh : (decode (R.lt a w).reg).dhead = h :=
      (hcA.shape.2.2.2.1 w hw hw4 hK1).2.2.2.1.trans (PD w hw).2.1
    refine ⟨hU0 (by rw [hK1]; decide), by rw [hHt', hHt, hdh], ?_⟩
    rw [hmc]
    apply hW
    rw [hpo', hlo0']
    rcases hpk with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · have hlt3 : (viewOf (R.lt a o)).r.ptr + G0 ≤ k + D + 8 :=
        le_of_lt (lt_of_lt_of_le e3 ((TC.js_po_le _ _ _).trans
          ((R.G.degree_le _).trans (DSC.le_kD k D))))
      have hB1 : min d.oreg.ptr (k + D + 8) = d.oreg.ptr :=
        (congrArg (fun x => min x (k + D + 8)) e1).trans ((min_eq_left hlt3).trans e1.symm)
      rw [hB1, e1, e2, hpt, hlt, hloopB]
      exact Nat.le_of_eq (by ring)
    · have hl0 : (decode (R.lt t o).reg).loop0 = 0 := hlt.symm.trans e3
      rw [e1, e2, hl0, min_eq_left (DSC.le_Bc 1 k D (by norm_num))]
      exact DSC.w_k1b _ _ _ (dfsBarrier_ptr_le R hroot hinit t ht hb.1 hb.2 o) hGk
  · -- forward
    left
    obtain ⟨j, hj2, hjl⟩ := hdes hK2
    refine ⟨?_, ?_, j, ?_, fun h2 => ((hR1 j).mp h2).2 hjl, ?_⟩
    · rw [hU]
      unfold unsettledCount
      exact DSC.card_split (fun c => (R.lt t c).mem.data.val = 2)
        (fun c => R.lab c + 1 ≠ (decode (R.lt a w).reg).dnew) j
        ⟨(PA j).symm.trans hj2, fun hh => hh hjl⟩
        (fun c _ hq => R.hlab (Nat.succ_injective ((not_not.mp hq).trans hjl.symm)))
    · apply hW 0
      rw [hpo', hlo0']
      obtain ⟨hl2, ⟨mv, hmv, hjob, hpj⟩, -⟩ := F4 (hkd.symm.trans hK2)
      obtain ⟨j', hj', -, rfl⟩ := hmsm mv hmv
      have hj4 := (hall j' hj').2.1
      obtain ⟨J1, J2⟩ := hcA.jobx j' o hj' (PD j' hj').1
        (Or.inr (Or.inr (Or.inr ⟨hj4, PE j' hj' hj4⟩))) (hlo'.trans (PD j' hj').2.1.symm)
      have hle : (decode (R.lt a o).reg).ptr ≤ (decode (R.lt a j').reg).job := by
        by_cases hlt' : (decode (R.lt a o).reg).ptr +
            (Finset.univ.filter (fun j => IsMember R a j ∧ R.lab j < R.lab j')).card <
            (probeOrder (R.G.degree (homeA o)) (sh_revOf (R.G.rev (homeA o)))
              (decode (R.lt a o).reg)).length
        · rw [J1 hlt']; exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
        · have := J2 (not_lt.mp hlt')
          exact absurd this (Nat.pos_iff_ne_zero.mp hjob)
      rw [hpj, hl2, hlt, hloopB]
      apply DSC.w_le
      rw [Nat.add_zero]
      exact le_min (hpt ▸ hle) (hbdo _ (by simp [Reg.toList]))
    · rw [hHt']
      exact Nat.succ_injective (hjl.trans (hdn2 hK2))
    · rw [hHt]
      exact Q5 j hjl (fun h2 => ((hR1 j).mp h2).2 hjl)
  · -- backtrack
    right; left
    obtain ⟨-, hpar, hp3, hl3⟩ := F5 (hkd.symm.trans hK3)
    refine ⟨hU0 (by rw [hK3]; decide), ?_, o, by rw [hHt]; exact hlo', ho_t, ?_⟩
    · apply hW 0
      rw [hpo', hlo0', hp3, hl3, hpt, hlt, hloopB, hptrB]
      exact Nat.le_of_eq (by ring)
    · rw [hHt', hhd', hpar]
      exact PC1.symm
/-- **The three outcomes of one DFS macro-step**: forward (one unsettled agent fewer; the owner
of the new head is settled with `par` = old head `+ 1`), backtrack (the owner of the old head has
`par` = new head `+ 1`), or batch (same head, pointer weight grows by the group size). -/
theorem dfsBarrier_cases {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    {t t' : ℕ} (ht : t0 ≤ t) (htt : t < t') (hb : DfsBarrier R t) (hb' : DfsBarrier R t')
    (hent : ¬ Barrier R (t' - 1))
    (hnone : ∀ u, t ≤ u → u + 1 < t' → ¬ (¬ Barrier R u ∧ DfsBarrier R (u + 1))) :
    (unsettledCount R t' + 1 = unsettledCount R t ∧ ptrWeight R t ≤ ptrWeight R t' ∧
        ∃ o, R.lab o = headOf R t' ∧ (R.lt t' o).mem.data.val ≠ 2 ∧
          (decode (R.lt t' o).reg).par = headOf R t + 1) ∨
      (unsettledCount R t' = unsettledCount R t ∧ ptrWeight R t ≤ ptrWeight R t' ∧
        ∃ o, R.lab o = headOf R t ∧ (R.lt t o).mem.data.val ≠ 2 ∧
          (decode (R.lt t o).reg).par = headOf R t' + 1) ∨
      (unsettledCount R t' = unsettledCount R t ∧ headOf R t' = headOf R t ∧
        ptrWeight R t + memberCount R t ≤ ptrWeight R t') := by
  exact DSC.cases_core R hroot hinit ht htt hb hb' hent hnone

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
