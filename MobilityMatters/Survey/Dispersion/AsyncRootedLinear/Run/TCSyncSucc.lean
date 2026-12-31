module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeHead
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRecM2
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeRecJ

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clauses `SyncOk`, `DecSyncOk` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: Agree, the acknowledgement, and S3/S4 (#3751).  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 28 clauses
after the fourth extension ruling of 14 Dec 23:43 on #3722 (clauses 21-28 added; earlier: 16 clauses after
the restub ruling of 14 Dec); the hypothesis `h` now carries all of them).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `SyncOk` holds at round `t + 1` | `TC.sync_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DecSyncOk` holds at round `t + 1` | `TC.dsync_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `StopOk` holds at round `t + 1` (clause added 14 Dec 23:43) | `TC.stop_succ` | PROVED (from `TC.Cert` at round `t`) |
| (helpers) one step of a DFS-mode member in stage `3`/`4` (`TC.StM`, `TC.st_mem`), of a settled agent (`TC.st_settled`), along the run (`TC.st_run`, `TC.st_srun`), the group count (`TC.st_count`), the owner's tick (`TC.st_tick`) | `TC.st_*` | PROVED |

Proof of `TC.stop_succ`.  A DFS-mode stop record at `t + 1` is either kept from `t` (then `StopOk`
at `t` gives the group) or decided in round `t` by a member in stage `3` that saw all `gsz` members
in stages `3`/`4` (the count comes from `GroupOk`, `DecCountOk` or `GrpNode`; a Retrace record or an
acknowledged DFS record beside a stage-`3` member is excluded by `RetGrpOk` and `DecSyncOk` S4).  In
both cases every member at `t` is in stage `3`/`4`, DFS mode, with one head `h`; no member executes
in round `t` (an executing member has an acknowledged record of kind `≠ 6`: `Agree` or S4), so every
member at `t + 1` is again in stage `3`/`4` with head `h` (a vacating owner has head its own label,
which is `h`).  If some member is still in stage `3` at `t + 1`, the owner of `h` keeps its tick in
round `t` (an acknowledgement needs all members in `DEC`), so the record is not acknowledged at
`t + 1`: for a kept record by `StopOk` at `t`, for a fresh one since `dtgt = 1 - tick`.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Pure facts on one step -/

theorem TC.st_oreg_tick (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.tick = 1 - o.r.tick := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

set_option maxHeartbeats 1000000 in
theorem TC.st_vac (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).vac = true →
      (decideDfs deg revN o ms G).kind = 2 ∨ (decideDfs deg revN o ms G).kind = 3 := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

theorem TC.st_filter2 (l : List View) (p q : View → Bool) :
    ((l.filter p).filter q).length = (l.filter (fun v => p v && q v)).length := by
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

theorem TC.st_c34 {s : ℕ} (h : ([3, 4] : List ℕ).contains s = true) : s = 3 ∨ s = 4 := by
  simp at h; omega

theorem TC.st_c4 {s : ℕ} (h : ([4] : List ℕ).contains s = true) : s = 4 := by
  simp at h; omega

/-- One step of a settled agent: no move; the tick changes only by an acknowledgement, which needs
`gsz` members of its group in stage `DEC`; a vacating owner becomes a helper of its own group. -/
theorem TC.st_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).move = none ∧
    ((stepSettled deg revN me os).reg.tick = me.r.tick ∨
      ∃ g ∈ os, isMem g = true ∧ g.r.stage = 4 ∧
        ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
          (fun v => v.r.stage == 4)).length = g.r.gsz) ∧
    ((stepSettled deg revN me os).role = 3 →
      ∃ g ∈ os, isMem g = true ∧ g.r.mode = 0 ∧ g.r.head = me.lab ∧
        (stepSettled deg revN me os).reg.stage = 4 ∧ (stepSettled deg revN me os).reg.mode = 0 ∧
        (stepSettled deg revN me os).reg.head = me.lab ∧
        ((stepSettled deg revN me os).reg.dkind = 2 ∨ (stepSettled deg revN me os).reg.dkind = 3)) := by
  unfold stepSettled
  simp only []
  split
  · exact ⟨rfl, Or.inl rfl, fun h => by simp at h⟩
  · rename_i g0 hg0
    have hg : g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab) :=
      List.mem_of_mem_head? hg0
    obtain ⟨hgo, hgp⟩ := List.mem_filter.mp hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hgp
    obtain ⟨⟨hgm, hgmo⟩, hgh⟩ := hgp
    split_ifs with hc hv
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨rfl, Or.inr ⟨g0, hgo, hgm, hc.2, hc.1.1⟩, fun _ =>
        ⟨g0, hgo, hgm, hgmo, hgh, rfl, rfl, rfl, TC.st_vac _ _ _ _ _ hv⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨rfl, Or.inr ⟨g0, hgo, hgm, hc.2, hc.1.1⟩, fun h => by simp at h⟩
    · exact ⟨rfl, Or.inl rfl, fun h => by simp at h⟩

/-- **One step of a DFS-mode member in stage `3` or `4`**: it executes an acknowledged record of
kind `≠ 6`, or it stays in stage `3`/`4` at its node with its role, mode and head; a stage-`3`
member keeps its tick or decides afresh (from all `gsz` members in stages `3`/`4`); a stage-`4`
member keeps its record and its tick, unless it is the travelling owner acknowledging. -/
def TC.StM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  (me.r.stage = 4 ∧ me.r.dkind ≠ 6 ∧ (out.role = 1 ∨ out.reg.stage = 0) ∧
    ((∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧ o.r.tick = me.r.dtgt) ∨
      (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true)))) ∨
  (out.role = me.role ∧ out.move = none ∧ out.reg.mode = me.r.mode ∧ out.reg.head = me.r.head ∧
    (out.reg.stage = 3 ∨ out.reg.stage = 4) ∧
    (out.reg.stage = 3 → me.r.stage = 3 ∧ out.reg.tick = me.r.tick) ∧
    (me.r.stage = 4 → out.reg.stage = 4 ∧ out.reg.dkind = me.r.dkind ∧ out.reg.dtgt = me.r.dtgt ∧
      (out.reg.tick = me.r.tick ∨ (me.lab = me.r.head ∧ me.role = 3 ∧
        (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz))) ∧
    (me.r.stage = 3 → out.reg.stage = 4 → ∃ o ∈ me :: os, o.lab = me.r.head ∧
      (o.role == 1 || isMem o) = true ∧
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      out.reg.dkind = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind ∧
      out.reg.dtgt = 1 - o.r.tick ∧
      (out.reg.tick = me.r.tick ∨ me.lab = 0 ∨
        ∃ v ∈ (me :: os).filter isMem, v.role = 2 ∧ v.lab = me.lab)))

theorem TC.st_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hown : (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧
        o.r.tick = me.r.dtgt) ∨
      (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true))) :
    TC.StM deg revN me os (execute me) := by
  unfold execute
  simp only []
  split_ifs with h1 h6 hd
  · simp only [beq_iff_eq] at h1
    exact Or.inl ⟨hs, by omega, Or.inr rfl, hown⟩
  · simp only [beq_iff_eq] at h6
    refine Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr hs, fun h => ?_, fun _ => ⟨hs, rfl, rfl, Or.inl rfl⟩,
      fun h => ?_⟩
    · exfalso
      have h' : me.r.stage = 3 := h
      omega
    · exfalso; omega
  · exact Or.inl ⟨hs, by simpa using h6, Or.inl rfl, hown⟩
  · exact Or.inl ⟨hs, by simpa using h6, Or.inr rfl, hown⟩

theorem TC.st_ack (deg deg' : ℕ) (revN revN' : ℕ → ℕ) (me : View) (os ms : List View) (G : ℕ)
    (hs : me.r.stage = 4) (hc : me.lab = me.r.head ∧ me.role = 3 ∧
        (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz) :
    TC.StM deg revN me os ⟨me.role, (decideDfs deg' revN' me ms G).oreg, none⟩ := by
  have hd := sh_decRec_oreg deg' revN' me ms G
  simp only [decRec, List.cons.injEq] at hd
  have hst := TC.bs_decideDfs_oreg_stage deg' revN' me ms G
  refine Or.inr ⟨rfl, rfl, TC.mh_oreg_mode _ _ _ _ _, TC.mh_oreg_head _ _ _ _ _,
    Or.inr (hst.trans hs), fun h => ?_, fun _ => ⟨hst.trans hs, hd.1, hd.2.2.2.1, Or.inr hc⟩,
    fun h => ?_⟩
  · exfalso
    have h' : (decideDfs deg' revN' me ms G).oreg.stage = 3 := h
    omega
  · exfalso; omega

theorem TC.st_ackc (me : View) (os : List View)
    (h : (me.lab == me.r.head && me.role == 3 &&
      ((((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length == me.r.gsz) &&
      me.r.tick != me.r.dtgt) = true) :
    me.lab = me.r.head ∧ me.role = 3 ∧
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem TC.st_keep4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4) :
    TC.StM deg revN me os ⟨me.role, me.r, none⟩ := by
  refine Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr hs, fun h => ?_, fun _ => ⟨hs, rfl, rfl, Or.inl rfl⟩,
    fun h => ?_⟩
  · exfalso
    have h' : me.r.stage = 3 := h
    omega
  · exfalso; omega

theorem TC.st_keep3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 3) :
    TC.StM deg revN me os ⟨me.role, me.r, none⟩ := by
  refine Or.inr ⟨rfl, rfl, rfl, rfl, Or.inl hs, fun _ => ⟨hs, rfl⟩, fun h => ?_, fun _ h => ?_⟩
  · exfalso; omega
  · exfalso
    have h' : me.r.stage = 4 := h
    omega

theorem TC.st_desig (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G lab : ℕ)
    (hd : ((decideDfs deg revN o ms G).kind == 2 && lab + 1 == (decideDfs deg revN o ms G).new) =
      true) :
    lab = 0 ∨ ∃ v ∈ ms, v.role = 2 ∧ v.lab = lab := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨y, hy, hy'⟩ := TC.ds_decideDfs_new deg revN o ms G hd.1
  have : lab = y := by omega
  subst this
  exact hy'

theorem TC.st_dec3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (o : View)
    (hS : me.r.stage = 3)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o)
    (hc : ((((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length ==
      me.r.gsz) = true)
    (r' : Reg) (hr4 : r'.stage = 4) (hmode : r'.mode = me.r.mode) (hhead : r'.head = me.r.head)
    (hk : r'.dkind = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind)
    (htg : r'.dtgt = (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).oreg.tick)
    (htk : r'.tick = me.r.tick ∨ me.lab = 0 ∨
      ∃ v ∈ (me :: os).filter isMem, v.role = 2 ∧ v.lab = me.lab) :
    TC.StM deg revN me os ⟨me.role, r', none⟩ := by
  obtain ⟨hm, hl, hb⟩ := TC.mh_find_some hf
  refine Or.inr ⟨rfl, rfl, hmode, hhead, Or.inr hr4, fun h => ?_, fun h => ?_,
    fun _ _ => ⟨o, hm, hl, hb, beq_iff_eq.mp hc, hk, htg.trans (TC.st_oreg_tick _ _ _ _ _), htk⟩⟩
  · exfalso
    have h' : r'.stage = 3 := h
    omega
  · exfalso; omega

set_option maxHeartbeats 2000000 in
/-- Every step of a DFS-mode member in stage `3` or `4` has the shape `TC.StM`. -/
theorem TC.st_mem (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h0 : me.r.mode = 0)
    (hs : me.r.stage = 3 ∨ me.r.stage = 4) :
    TC.StM deg revN me os (stepMember deg revN me os) := by
  rcases hs with hS | hS
  all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
  all_goals split
  all_goals (try split_ifs)
  all_goals first
    | (exfalso; omega)
    | exact TC.st_dec3 deg revN me os _ hS ‹_› ‹_› _ rfl rfl rfl rfl rfl
        (Or.inr (TC.st_desig _ _ _ _ _ _ ‹_›))
    | exact TC.st_dec3 deg revN me os _ hS ‹_› ‹_› _ rfl rfl rfl rfl rfl (Or.inl rfl)
    | exact TC.st_ack _ _ _ _ me os _ _ hS (TC.st_ackc me os ‹_›)
    | exact TC.st_exec _ _ _ _ hS (Or.inl (TC.mh_own_some ‹_› ‹_›))
    | exact TC.st_exec _ _ _ _ hS (Or.inr (TC.mh_find_none ‹_›))
    | exact TC.st_keep3 deg revN me os hS
    | exact TC.st_keep4 deg revN me os hS

/-- A DFS-mode member outside stages `2`-`4` does not enter stage `DEC`; neither does a scout. -/
theorem TC.st_src (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h0 : me.r.mode = 0)
    (h3 : me.r.stage ≠ 3) (h4 : me.r.stage ≠ 4) : (stepMember deg revN me os).reg.stage ≠ 4 := by
  by_cases h2 : me.r.stage = 2
  · have hw := TC.mh_walk deg revN me os h2
    have e : stepMember deg revN me os = walk deg revN me os := by
      simp only [stepMember, h2, beq_self_eq_true, ite_true]
    rw [e]
    rcases hw.2.2 with ⟨-, he⟩ | ⟨-, -, -, hs⟩ | ⟨q, -, -, -, hs, -⟩
    · rw [he, h2]; omega
    · rcases hs with hs | ⟨hs, -⟩ <;> rw [hs] <;> omega
    · rw [hs]; omega
  · have h2' : (me.r.stage == 2) = false := by simpa using h2
    simp only [stepMember, h2', h0, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
    split
    all_goals (try split_ifs)
    all_goals simp_all

/-! ## Lists and counts at a node -/

theorem TC.st_local_coe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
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

theorem TC.st_cnt_ms {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (q : View → Bool) (hq : q (viewOf (R.lt t w)) = true) :
    ((viewOf (R.lt t w) :: sh_osOf (coLights (R.pos t) (R.lt t) w)).filter q).length =
      (Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧ q (viewOf (R.lt t j)) = true)).card := by
  rw [← Multiset.coe_card, TC.st_local_coe R t w q hq, Multiset.card_map, Finset.card_val]

theorem TC.st_len_os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (q : View → Bool) :
    ((sh_osOf (coLights (R.pos t) (R.lt t) w)).filter q).length =
      (Finset.univ.filter (fun b => b ≠ w ∧ R.pos t b = R.pos t w ∧
        q (viewOf (R.lt t b)) = true)).card := by
  rw [← Multiset.coe_card, TC.coe_filter, TC.osOf_coe, TC.coLights_filter, Multiset.card_map,
    Finset.card_val]

open Classical in
/-- A set of members as large as all members contains every member. -/
theorem TC.st_sub_all {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (S : Finset (Fin k)) (hS : ∀ b ∈ S, IsMember R t b)
    (hc : (Finset.univ.filter (fun j => IsMember R t j)).card ≤ S.card) :
    ∀ b, IsMember R t b → b ∈ S := by
  have hsub : S ⊆ Finset.univ.filter (fun j => IsMember R t j) := fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hS b hb
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  intro b hb
  have : b ∈ Finset.univ.filter (fun j => IsMember R t j) := by simp [hb]
  rwa [← heq] at this

/-! ## One round along the run -/

theorem TC.st_fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.tick = min r.tick (k + D + 8) ∧ r'.dtgt = min r.dtgt (k + D + 8) := by
  subst h; cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

open Classical in
/-- **One round of a settled agent**: it stays; it is settled or a vacating helper of its own group
(stage `DEC`, kind `2`/`3`); its tick changes only when `gsz` members are in stage `DEC`. -/
theorem TC.st_srun {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) :
    R.pos (t + 1) a = R.pos t a ∧
    ((R.lt (t + 1) a).mem.data.val = 1 ∨ (R.lt (t + 1) a).mem.data.val = 3) ∧
    ((decode (R.lt (t + 1) a).reg).tick = (decode (R.lt t a).reg).tick ∨
      ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4 ∧ ∃ S : Finset (Fin k),
        S.card = (decode (R.lt t g).reg).gsz ∧
        ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4) ∧
    ((R.lt (t + 1) a).mem.data.val = 3 → ∃ g, IsMember R t g ∧
      (decode (R.lt t g).reg).mode = 0 ∧ (decode (R.lt t g).reg).head = R.lab a ∧
      (decode (R.lt (t + 1) a).reg).stage = 4 ∧ (decode (R.lt (t + 1) a).reg).mode = 0 ∧
      (decode (R.lt (t + 1) a).reg).head = R.lab a ∧
      ((decode (R.lt (t + 1) a).reg).dkind = 2 ∨ (decode (R.lt (t + 1) a).reg).dkind = 3)) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t a).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t a
    rw [hkk a] at this
    exact this
  by_cases hact : a ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t a hact
    refine ⟨hp, Or.inl (by rw [hl]; exact ha1), Or.inl (by rw [hl]), fun h3 => ?_⟩
    exfalso
    rw [hl] at h3
    omega
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t a hact (hkk a) (hne a)
  have hstep : stepSettled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t a)).role = 1 from ha1]
  have hlabi : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
  have hR := TC.bs_stepSettled_role (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
    (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a))
  obtain ⟨hmv, htk, h3⟩ := TC.st_settled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
    (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a))
  rw [hstep] at hmv htk h3 hR
  obtain ⟨-, -, -, -, -, e_head, e_stage, e_dkind, -, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, -⟩ := TC.mh_fin hdec
  obtain ⟨e_tick, -⟩ := TC.st_fin hdec
  refine ⟨by rw [hpos, hmv]; rfl, by rw [hrol]; exact hR, ?_, ?_⟩
  · rcases htk with htk | ⟨g, hg, hgm, hg4, hlen⟩
    · left
      have b_tick : (decode (R.lt t a).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
      rw [e_tick, htk]
      exact min_eq_left b_tick
    · right
      obtain ⟨b, -, -, rfl⟩ := TC.tk_os_mem R t a g hg
      rw [TC.st_filter2, TC.st_len_os] at hlen
      refine ⟨b, (TC.isMem_viewOf _).mp hgm, hg4, _, hlen, fun c hc => ?_⟩
      · have hc' := (Finset.mem_filter.mp hc).2.2.2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc'
        exact ⟨(TC.isMem_viewOf _).mp hc'.1.1.1, hc'.2⟩
  · intro h3'
    rw [hrol] at h3'
    obtain ⟨g, hg, hgm, hgmo, hgh, hst, hmo, hhd, hk⟩ := h3 h3'
    obtain ⟨b, -, hbp, rfl⟩ := TC.tk_os_mem R t a g hg
    have hlk := R.hlabk a
    refine ⟨b, (TC.isMem_viewOf _).mp hgm, hgmo, hgh.trans hlabi, ?_, ?_, ?_, ?_⟩
    · rw [e_stage, hst]; omega
    · rw [e_mode, hmo]; omega
    · rw [e_head, hhd, hlabi]; omega
    · rw [e_dkind]; rcases hk with e | e <;> rw [e] <;> omega

/-- **One round of a DFS-mode member in stage `3` or `4`**, along the run (`TC.StM` read on the
lights). -/
def TC.StR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) : Prop :=
  ((decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 6 ∧ TC.Acked R t i ∧
    ((R.lt (t + 1) i).mem.data.val = 1 ∨ (decode (R.lt (t + 1) i).reg).stage = 0)) ∨
  ((R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i ∧
    (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
    ((decode (R.lt (t + 1) i).reg).stage = 3 ∨ (decode (R.lt (t + 1) i).reg).stage = 4) ∧
    ((decode (R.lt (t + 1) i).reg).stage = 3 → (decode (R.lt t i).reg).stage = 3 ∧
      (decode (R.lt (t + 1) i).reg).tick = (decode (R.lt t i).reg).tick) ∧
    ((decode (R.lt t i).reg).stage = 4 → (decode (R.lt (t + 1) i).reg).stage = 4 ∧
      (decode (R.lt (t + 1) i).reg).dkind = (decode (R.lt t i).reg).dkind ∧
      (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t i).reg).dtgt ∧
      ((decode (R.lt (t + 1) i).reg).tick = (decode (R.lt t i).reg).tick ∨
        (R.lab i = (decode (R.lt t i).reg).head ∧ ∃ S : Finset (Fin k),
          S.card = (decode (R.lt t i).reg).gsz ∧
          ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4))) ∧
    ((decode (R.lt t i).reg).stage = 3 → (decode (R.lt (t + 1) i).reg).stage = 4 → ∃ a,
      R.pos t a = R.pos t i ∧ R.lab a = (decode (R.lt t i).reg).head ∧
      ((R.lt t a).mem.data.val = 1 ∨ IsMember R t a) ∧
      (∃ S : Finset (Fin k), S.card = (decode (R.lt t i).reg).gsz ∧
        ∀ b ∈ S, IsMember R t b ∧ R.pos t b = R.pos t i ∧
          ((decode (R.lt t b).reg).stage = 3 ∨ (decode (R.lt t b).reg).stage = 4)) ∧
      (decode (R.lt (t + 1) i).reg).dtgt = 1 - (decode (R.lt t a).reg).tick ∧
      ((decode (R.lt (t + 1) i).reg).tick = (decode (R.lt t i).reg).tick ∨ R.lab i = 0 ∨
        (R.lt t i).mem.data.val = 2)))

set_option maxHeartbeats 1000000 in
open Classical in
theorem TC.st_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm : IsMember R t i) (h0 : (decode (R.lt t i).reg).mode = 0)
    (hs : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4) :
    TC.StR R t i := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t i
    rw [hkk i] at this
    exact this
  by_cases hact : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i hact
    right
    rw [hl]
    refine ⟨rfl, hp, rfl, rfl, hs, fun h3 => ⟨h3, rfl⟩, fun h4 => ⟨h4, rfl, rfl, Or.inl rfl⟩,
      fun h3 h4 => ?_⟩
    exfalso; omega
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i hact (hkk i) (hne i)
  have eV : viewOf (R.lt t i) = ⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩ := by
    simp [viewOf, ARun.label_eq R t i]
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hm with h' | h'
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h']
  have hM := TC.st_mem (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) h0 hs
  rw [hstep] at hM
  obtain ⟨-, -, -, -, -, e_head, e_stage, e_dkind, -, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, -⟩ := TC.mh_fin hdec
  obtain ⟨e_tick, e_dtgt⟩ := TC.st_fin hdec
  have b_head : (decode (R.lt t i).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have b_mode : (decode (R.lt t i).reg).mode ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have b_tick : (decode (R.lt t i).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have b_dkind : (decode (R.lt t i).reg).dkind ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have b_dtgt : (decode (R.lt t i).reg).dtgt ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by rw [eV]
  have agentOf : ∀ v ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i),
      ∃ a, R.pos t a = R.pos t i ∧ v = viewOf (R.lt t a) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨i, rfl, rfl⟩
    · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t i v hv
      exact ⟨a, hpa, rfl⟩
  have labOf : ∀ a, (viewOf (R.lt t a)).lab = R.lab a := fun a => by
    simp [viewOf, ARun.label_eq R t a]
  rcases hM with ⟨h4, hk6, hro, hown⟩ |
    ⟨hro, hmv, hmo, hhd, hst, hs3, hs4, hfr⟩
  · left
    refine ⟨h4, hk6, ?_, ?_⟩
    · intro o hpo hlo hro'
      have hvo : viewOf (R.lt t o) ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i) := by
        by_cases hoi : o = i
        · subst hoi; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (TC.mh_mem_os R t hoi hpo)
      have hpred : ((viewOf (R.lt t o)).role == 1 || isMem (viewOf (R.lt t o))) = true := by
        rcases hro' with h1 | h1
        · simp [viewOf, h1]
        · simp only [Bool.or_eq_true, beq_iff_eq]; right; exact (TC.isMem_viewOf _).mpr h1
      rcases hown with ⟨w, hw, hwl, -, hwt⟩ | hnone
      · obtain ⟨a, -, rfl⟩ := agentOf w hw
        have : a = o := R.hlab (by rw [← labOf a, hwl, hlo]; rfl)
        subst this
        exact hwt
      · exact absurd ⟨by rw [labOf]; exact hlo, hpred⟩ (hnone _ hvo)
    · rcases hro with h1 | h0'
      · left; rw [hrol, h1]
      · right; rw [e_stage, h0']; omega
  right
  have hst' : (decode (R.lt (t + 1) i).reg).stage = out.reg.stage := by
    rw [e_stage]; rcases hst with e | e <;> rw [e] <;> omega
  refine ⟨by rw [hrol, hro]; rfl, by rw [hpos, hmv]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e_mode, hmo]; exact min_eq_left b_mode
  · rw [e_head, hhd]; exact min_eq_left b_head
  · rw [hst']; exact hst
  · intro h3
    rw [hst'] at h3
    obtain ⟨h3', htk⟩ := hs3 h3
    exact ⟨h3', by rw [e_tick, htk]; exact min_eq_left b_tick⟩
  · intro h4
    obtain ⟨ho4, hok, hot, htk⟩ := hs4 h4
    refine ⟨by rw [hst']; exact ho4, by rw [e_dkind, hok]; exact min_eq_left b_dkind,
      by rw [e_dtgt, hot]; exact min_eq_left b_dtgt, ?_⟩
    rcases htk with htk | ⟨hl, -, hlen⟩
    · left; rw [e_tick, htk]; exact min_eq_left b_tick
    · right
      rw [TC.st_filter2, TC.st_cnt_ms R t i _ (by
          simp only [Bool.and_eq_true]
          exact ⟨(TC.isMem_viewOf _).mpr hm, by simp [viewOf, h4]⟩)] at hlen
      refine ⟨by rw [← hlabi]; exact hl, _, hlen, fun b hb => ?_⟩
      · have hb' := (Finset.mem_filter.mp hb).2.2
        simp only [Bool.and_eq_true] at hb'
        exact ⟨(TC.isMem_viewOf _).mp hb'.1, TC.st_c4 hb'.2⟩
  · intro h3 h4
    rw [hst'] at h4
    obtain ⟨o, ho, hol, hop, hlen, -, hot, htk⟩ := hfr h3 h4
    obtain ⟨a, hpa, rfl⟩ := agentOf o ho
    rw [TC.st_filter2, TC.st_cnt_ms R t i _ (by
        simp only [Bool.and_eq_true]
        exact ⟨(TC.isMem_viewOf _).mpr hm, by simp [viewOf, h3]⟩)] at hlen
    refine ⟨a, hpa, by rw [← labOf a]; exact hol, ?_, ⟨_, hlen, fun b hb => ?_⟩, ?_, ?_⟩
    · simp only [Bool.or_eq_true, beq_iff_eq] at hop
      rcases hop with h1 | h1
      · left; exact h1
      · right; exact (TC.isMem_viewOf _).mp h1
    · have hb' := Finset.mem_filter.mp hb
      have hb2 := hb'.2.2
      simp only [Bool.and_eq_true] at hb2
      exact ⟨(TC.isMem_viewOf _).mp hb2.1, hb'.2.1, TC.st_c34 hb2.2⟩
    · rw [e_dtgt, hot]
      have : 1 - (viewOf (R.lt t a)).r.tick ≤ 1 := by omega
      exact min_eq_left (by omega)
    · rcases htk with htk | h0l | ⟨v, hv, hv2, hvl⟩
      · left; rw [e_tick, htk]; exact min_eq_left b_tick
      · right; left; rw [← hlabi]; exact h0l
      · right; right
        obtain ⟨hv', -⟩ := List.mem_filter.mp hv
        rcases List.mem_cons.mp hv' with rfl | hvo
        · exact hv2
        · exact absurd hvl (TC.bs_os_lab R t i v hvo)

/-! ## The group around a stop record -/

open Classical in
/-- With a member outside stages `0` and `DEC` and all members in DFS mode, every member in stage
`DEC` counts the members (`DecCountOk`, `GrpNode`; an acknowledged record is excluded by S4 and
`StopOk`). -/
theorem TC.st_count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (x : Fin k) (hx : IsMember R t x) (hx4 : (decode (R.lt t x).reg).stage ≠ 4)
    (hx0 : (decode (R.lt t x).reg).stage ≠ 0)
    (g : Fin k) (hg : IsMember R t g) (hg4 : (decode (R.lt t g).reg).stage = 4)
    (hg0 : (decode (R.lt t g).reg).mode = 0) :
    (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t g).reg).gsz := by
  rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
  rotate_left 3
  · by_cases hA : TC.Acked R t g
    · exact absurd ((h.stop g hg hg4 hg0 hk x hx).2.2.2 hA) hx4
    · exact h.grp.2 g hg hg4 hg0 hk hA
  all_goals
    have hdr : TC.DfsRec R t g := ⟨hg, hg4, hg0, by omega⟩
    by_cases hA : TC.Acked R t g
    · exact absurd ((h.dsync.2 g hdr hA x hx hx4).1) hx0
    · exact (h.count g hdr).2 hA

open Classical in
/-- **The owner keeps its tick**: while a member `x` is in stage `3` and every member is in stage
`3`/`4` in DFS mode with no acknowledged record of kind `≠ 6`, an agent of label `head x` (settled or
a member) stays, stays settled or a member, and keeps its tick. -/
theorem TC.st_tick {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (x : Fin k) (hx : IsMember R t x) (hx3 : (decode (R.lt t x).reg).stage = 3)
    (hH1 : ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0)
    (hH3 : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).dkind ≠ 6 → ¬ TC.Acked R t g)
    (a : Fin k) (hla : R.lab a = (decode (R.lt t x).reg).head)
    (ha : (R.lt t a).mem.data.val = 1 ∨ IsMember R t a) :
    R.pos (t + 1) a = R.pos t a ∧
      ((R.lt (t + 1) a).mem.data.val = 1 ∨ IsMember R (t + 1) a) ∧
      (decode (R.lt (t + 1) a).reg).tick = (decode (R.lt t a).reg).tick := by
  have noFull : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 → ∀ S : Finset (Fin k),
      S.card = (decode (R.lt t g).reg).gsz →
      (∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4) → False := by
    intro g hg hg4 S hS hSm
    have hc := TC.st_count R h x hx (by omega) (by omega) g hg hg4 (hH1 g hg).2
    have := TC.st_sub_all R t S (fun b hb => (hSm b hb).1) (by omega) x hx
    have := (hSm x this).2
    omega
  rcases ha with ha1 | ham
  · obtain ⟨hp, hr, htk, -⟩ := TC.st_srun R h a ha1
    refine ⟨hp, ?_, ?_⟩
    · rcases hr with hr | hr
      · left; exact hr
      · right; right; exact hr
    · rcases htk with htk | ⟨g, hg, hg4, S, hS, hSm⟩
      · exact htk
      · exact (noFull g hg hg4 S hS hSm).elim
  · obtain ⟨hs, h0⟩ := hH1 a ham
    rcases TC.st_run R h a ham h0 hs with ⟨h4, hk6, hA, -⟩ |
      ⟨hro, hp, -, -, hst, hs3, hs4, hfr⟩
    · exact absurd hA (hH3 a ham h4 hk6)
    refine ⟨hp, Or.inr (by unfold IsMember; rw [hro]; exact ham), ?_⟩
    rcases hs with ha3 | ha4
    · rcases hst with h3' | h4'
      · exact (hs3 h3').2
      · obtain ⟨-, -, -, -, -, -, htk⟩ := hfr ha3 h4'
        rcases htk with htk | h0l | h2
        · exact htk
        · exfalso
          have := (h.root a h0l).1
          rcases ham with e | e <;> omega
        · exfalso
          have hro' := h.mode.2.1 x hx (hH1 x hx).2 (by omega) a hla
          omega
    · obtain ⟨-, -, -, htk⟩ := hs4 ha4
      rcases htk with htk | ⟨-, S, hS, hSm⟩
      · exact htk
      · exact (noFull a ham ha4 S hS hSm).elim

/-! ## Helpers for `DecSyncOk` S4 -/

theorem TC.st_fin3 {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.gsz = min r.gsz (k + D + 8) ∧ r'.carry = min r.carry (k + D + 8) ∧
    r'.mode = min r.mode (k + D + 8) ∧ r'.head = min r.head (k + D + 8) ∧
    r'.stage = min r.stage (k + D + 8) ∧ r'.dkind = min r.dkind (k + D + 8) ∧
    r'.dport = min r.dport (k + D + 8) ∧ r'.dnew = min r.dnew (k + D + 8) ∧
    r'.dtgt = min r.dtgt (k + D + 8) ∧ r'.dG = min r.dG (k + D + 8) ∧
    r'.dhead = min r.dhead (k + D + 8) ∧ r'.dmode = min r.dmode (k + D + 8) ∧
    r'.dcarry = min r.dcarry (k + D + 8) := by
  subst h; cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.st_exf (me : View) :
    (execute me).reg = me.r ∨ (execute me).role = 1 ∨
    ((execute me).reg.stage = 0 ∧ me.r.dkind = 1 ∧ (execute me).reg.gsz = me.r.gsz ∧
      (execute me).reg.mode = me.r.mode ∧ (execute me).reg.head = me.r.head ∧
      (execute me).reg.carry = me.r.carry) ∨
    ((execute me).reg.stage = 0 ∧ (execute me).reg.gsz = me.r.dG ∧
      (execute me).reg.mode = me.r.dmode ∧ (execute me).reg.head = me.r.dhead ∧
      (execute me).reg.carry = me.r.dcarry) := by
  unfold execute
  dsimp only
  split_ifs with h1 h6 hd
  · simp only [beq_iff_eq] at h1
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, rfl, rfl, rfl, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))

set_option maxHeartbeats 1000000 in
theorem TC.st_ex4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hS : me.r.stage = 4)
    (h0 : me.r.mode = 0) :
    stepMember deg revN me os = execute me ∨ (stepMember deg revN me os).reg.stage = 4 := by
  simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]
  split
  all_goals (try split_ifs)
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr hS
    | exact Or.inr ((TC.bs_decideDfs_oreg_stage _ _ _ _ _).trans hS)
    | (exfalso; omega)

set_option maxHeartbeats 1000000 in
theorem TC.st_st0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hS : me.r.stage = 0) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨ (stepMember deg revN me os).reg.stage = 4 ∨
    (me.r.mode = 0 ∧ ∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧
      (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length =
        me.r.gsz) := by
  by_cases h0 : me.r.mode = 0
  · rcases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with
      _ | o
    · left
      simp only [stepMember, hS, h0, hf, beq_self_eq_true, ite_true, Nat.reduceBEq,
        Bool.false_eq_true, ite_false]
    · obtain ⟨hm, hl, hb⟩ := TC.mh_find_some hf
      by_cases hc : (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length =
          me.r.gsz
      · exact Or.inr (Or.inr ⟨h0, o, hm, hl, hb, hc⟩)
      · left
        simp only [stepMember, hS, h0, hf, beq_self_eq_true, ite_true, Nat.reduceBEq,
          Bool.false_eq_true, ite_false, beq_iff_eq, hc]
  · have h0' : (me.r.mode == 0) = false := by simpa using h0
    simp only [stepMember, hS, h0', Nat.reduceBEq, Bool.false_eq_true, ite_false]
    split
    all_goals (try split)
    all_goals (try split_ifs)
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | (exfalso; omega)

theorem TC.st_svac (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : (stepSettled deg revN me os).role = 3) :
    ∃ g ∈ os, isMem g = true ∧ g.r.mode = 0 ∧ g.r.head = me.lab ∧ g.r.stage = 4 ∧
      me.r.tick ≠ g.r.dtgt ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
          (fun v => v.r.stage == 4)).length = g.r.gsz := by
  revert h3
  unfold stepSettled
  simp only []
  split
  · intro h; simp at h
  · rename_i g0 hg0
    have hg : g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab) :=
      List.mem_of_mem_head? hg0
    obtain ⟨hgo, hgp⟩ := List.mem_filter.mp hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hgp
    obtain ⟨⟨hgm, hgmo⟩, hgh⟩ := hgp
    split_ifs with hc hv
    · intro _
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hgo, hgm, hgmo, hgh, hc.2, hc.1.2, hc.1.1⟩
    · intro h; simp at h
    · intro h; simp at h

open Classical in
/-- A settled agent that becomes a helper saw `gsz` members of its group in stage `DEC` at its node,
with a record it had not acknowledged. -/
theorem TC.st_vrun {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) (ha3 : (R.lt (t + 1) a).mem.data.val = 3) :
    ∃ g, IsMember R t g ∧ R.pos t g = R.pos t a ∧ (decode (R.lt t g).reg).mode = 0 ∧
      (decode (R.lt t g).reg).head = R.lab a ∧ (decode (R.lt t g).reg).stage = 4 ∧
      (decode (R.lt t a).reg).tick ≠ (decode (R.lt t g).reg).dtgt ∧
      ∃ S : Finset (Fin k), S.card = (decode (R.lt t g).reg).gsz ∧
        ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4 ∧ R.pos t b = R.pos t a := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_cases hact : a ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t a hact
    rw [hl] at ha3; omega
  obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t a hact (hkk a) (hne a)
  have hstep : stepSettled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t a)).role = 1 from ha1]
  have hlabi : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
  rw [hrol] at ha3
  obtain ⟨g, hg, hgm, hgmo, hgh, hg4, htk, hlen⟩ :=
    TC.st_svac _ _ _ _ (by rw [hstep]; exact ha3)
  obtain ⟨b, -, hbp, rfl⟩ := TC.tk_os_mem R t a g hg
  rw [TC.st_filter2, TC.st_len_os] at hlen
  refine ⟨b, (TC.isMem_viewOf _).mp hgm, hbp, hgmo, hgh.trans hlabi, hg4, htk, _, hlen,
    fun c hc => ?_⟩
  have hc1 := (Finset.mem_filter.mp hc).2
  have hc' := hc1.2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hc'
  exact ⟨(TC.isMem_viewOf _).mp hc'.1.1.1, hc'.2, hc1.2.1⟩

/-- A member in stage `DEC` that is still in stage `DEC` one round later keeps its record. -/
theorem TC.st_rec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm : IsMember R t i) (h4 : (decode (R.lt t i).reg).stage = 4)
    (hm' : IsMember R (t + 1) i) (h4' : (decode (R.lt (t + 1) i).reg).stage = 4) :
    decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t i).reg) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t i
    rw [hkk i] at this
    exact this
  by_cases hact : i ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t i hact
    rw [hl]
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t i hact (hkk i) (hne i)
  have hd := sh_step_dec (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hm (by simp [viewOf, h4])
  rw [hout] at hd
  obtain ⟨-, -, -, -, e_stage, e_dkind, e_dport, e_dnew, e_dtgt, e_dG, e_dhead, e_dmode,
    e_dcarry⟩ := TC.st_fin3 hdec
  have hm1 : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := hm'
  have ev : (viewOf (R.lt t i)).r = decode (R.lt t i).reg := by simp [viewOf]
  rcases hd with hr | hs | hd
  · rw [hrol] at hm1; omega
  · rw [e_stage, hs] at h4'; omega
  · rw [ev] at hd
    simp only [decRec, List.cons.injEq, and_true] at hd ⊢
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
    have b1 : (decode (R.lt t i).reg).dkind ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b2 : (decode (R.lt t i).reg).dport ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b3 : (decode (R.lt t i).reg).dnew ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b4 : (decode (R.lt t i).reg).dtgt ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b5 : (decode (R.lt t i).reg).dG ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b6 : (decode (R.lt t i).reg).dhead ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b7 : (decode (R.lt t i).reg).dmode ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have b8 : (decode (R.lt t i).reg).dcarry ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- With every member in stage `DEC` in DFS mode and no acknowledged record of kind `≠ 6`, every
member one round later is in stage `DEC`. -/
theorem TC.st_alldec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hall : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 ∧
      (decode (R.lt t b).reg).mode = 0 ∧ ((decode (R.lt t b).reg).dkind ≠ 6 → ¬ TC.Acked R t b))
    (j : Fin k) (hj : IsMember R (t + 1) j) : (decode (R.lt (t + 1) j).reg).stage = 4 := by
  obtain ⟨-, hne, -, -⟩ := h.basic
  by_cases hr1 : (R.lt t j).mem.data.val = 1
  · obtain ⟨-, hr, -, h3⟩ := TC.st_srun R h j hr1
    have hj' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
    obtain ⟨-, -, -, -, hst, -⟩ := h3 (by omega)
    exact hst
  have hjm : IsMember R t j := by
    have := hne j
    have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
    unfold IsMember; omega
  obtain ⟨h4, h0, hA⟩ := hall j hjm
  rcases TC.st_run R h j hjm h0 (Or.inr h4) with ⟨-, hk6, hA', -⟩ | ⟨-, -, -, -, -, -, hs4, -⟩
  · exact absurd hA' (hA hk6)
  · exact (hs4 h4).1

open Classical in
/-- Before a fresh decision in round `t`: every member is in stage `3`/`4` in DFS mode with one head,
and no record in stage `DEC` is acknowledged. -/
theorem TC.st_fresh0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (j : Fin k) (hjm : IsMember R t j) (hj0t : (decode (R.lt t j).reg).mode = 0)
    (hj3 : (decode (R.lt t j).reg).stage = 3) (hj4 : (decode (R.lt (t + 1) j).reg).stage = 4) :
    (∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 ∧
      (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head) ∧
    (∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 → ¬ TC.Acked R t g) := by
  rcases TC.st_run R h j hjm hj0t (Or.inl hj3) with ⟨h4, -⟩ |
    ⟨-, hjp, -, hjhd, -, -, -, hjfr⟩
  · omega
  have hH1 : ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 ∧
      (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head := by
    obtain ⟨a, -, -, -, ⟨S, hS, hSm⟩, -, -⟩ := hjfr hj3 hj4
    have viaCount : (Finset.univ.filter (fun b => IsMember R t b)).card =
        (decode (R.lt t j).reg).gsz →
        (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage ≠ 4 →
          (decode (R.lt t b).reg).mode = 0 ∧
          (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head) →
        (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 →
          (decode (R.lt t b).reg).mode = 0 ∧
          (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head) →
        ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
          (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 ∧
          (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head := by
      intro hc hn hd b hb
      have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
      have hs34 := (hSm b hbS).2.2
      refine ⟨hs34, ?_⟩
      by_cases hb4 : (decode (R.lt t b).reg).stage = 4
      · exact hd b hb hb4
      · exact hn b hb hb4
    have nonDec : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage ≠ 4 →
        (decode (R.lt t b).reg).mode = 0 ∧
        (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head := by
      intro b hb hb4
      obtain ⟨-, hmo, hhd, -⟩ := h.group.1 b j hb hjm hb4 (by omega)
      exact ⟨hmo.trans hj0t, hhd (hmo.trans hj0t)⟩
    by_cases hD : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4
    · obtain ⟨g, hg, hg4⟩ := hD
      by_cases hg0 : (decode (R.lt t g).reg).mode = 0
      · rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
        rotate_left 3
        · intro b hb
          obtain ⟨hs, hmo, hhd, -⟩ := h.stop g hg hg4 hg0 hk b hb
          obtain ⟨-, -, hjh, -⟩ := h.stop g hg hg4 hg0 hk j hjm
          exact ⟨hs, hmo, hhd.trans hjh.symm⟩
        all_goals
          have hk6 : (decode (R.lt t g).reg).dkind ≠ 6 := by omega
          rcases h.group.2.2.1 g j hg hjm hg4 (by omega) hk6 with
            ⟨hgs, hgm, hgh, -⟩ | ⟨hj0', -⟩
          · have hc := TC.st_count R h j hjm (by omega) (by omega) g hg hg4 hg0
            refine viaCount (by rw [hc, hgs]) nonDec (fun b hb hb4 => ?_)
            obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b g hb hg hb4 hg4
            exact ⟨hbm.trans hg0, hbh.trans hgh.symm⟩
          · exfalso; omega
      · exfalso
        have hk := (h.deck g hg hg4).2.1 hg0
        rcases (h.retg g hg hg4 hg0 hk).2.1 j hjm (by omega) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    · push_neg at hD
      have hc := h.group.2.2.2 (fun b hb => hD b hb) j hjm
      exact viaCount hc nonDec (fun b hb hb4 => absurd hb4 (hD b hb))
  have hH3 : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).dkind ≠ 6 → ¬ TC.Acked R t g := by
    intro g hg hg4 hk6 hA
    obtain ⟨-, hg0, -⟩ := hH1 g hg
    have hk : (decode (R.lt t g).reg).dkind = 1 ∨ (decode (R.lt t g).reg).dkind = 2 ∨
        (decode (R.lt t g).reg).dkind = 3 := by
      rcases (h.deck g hg hg4).1 hg0 with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd e hk6
    have hdr : TC.DfsRec R t g := ⟨hg, hg4, hg0, hk⟩
    have := (h.dsync.2 g hdr hA j hjm (by omega)).1
    omega
  refine ⟨hH1, fun g hg hg4 hA => ?_⟩
  by_cases hk6 : (decode (R.lt t g).reg).dkind = 6
  · obtain ⟨-, hg0, -⟩ := hH1 g hg
    have := (h.stop g hg hg4 hg0 hk6 j hjm).2.2.2 hA
    omega
  · exact hH3 g hg hg4 hk6 hA

open Classical in
/-- A record decided afresh in round `t` is not acknowledged at `t + 1`. -/
theorem TC.st_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (j : Fin k) (hjm : IsMember R t j) (hj0t : (decode (R.lt t j).reg).mode = 0)
    (hj3 : (decode (R.lt t j).reg).stage = 3) (hj4 : (decode (R.lt (t + 1) j).reg).stage = 4) :
    ¬ TC.Acked R (t + 1) j ∧ ∀ b, IsMember R (t + 1) b →
      (decode (R.lt (t + 1) b).reg).stage = 3 ∨ (decode (R.lt (t + 1) b).reg).stage = 4 := by
  rcases TC.st_run R h j hjm hj0t (Or.inl hj3) with ⟨h4, -⟩ |
    ⟨-, hjp, -, hjhd, -, -, -, hjfr⟩
  · omega
  obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h j hjm hj0t hj3 hj4
  have hH1' : ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 :=
    fun b hb => ⟨(hH1 b hb).1, (hH1 b hb).2.1⟩
  refine ⟨fun hA => ?_, fun b hb => ?_⟩
  · obtain ⟨a, hpa, hla, ha, -, hdt, -⟩ := hjfr hj3 hj4
    obtain ⟨hpa', hra, hta⟩ := TC.st_tick R h j hjm hj3 hH1' (fun g hg hg4 _ => hH3 g hg hg4) a hla ha
    have := hA a (by rw [hpa', hjp, hpa]) (by rw [hjhd, hla]) hra
    rw [hta, hdt] at this
    omega
  · obtain ⟨-, hne, -, -⟩ := h.basic
    by_cases hr1 : (R.lt t b).mem.data.val = 1
    · obtain ⟨-, hr, -, h3⟩ := TC.st_srun R h b hr1
      have hb' : (R.lt (t + 1) b).mem.data.val = 2 ∨ (R.lt (t + 1) b).mem.data.val = 3 := hb
      obtain ⟨-, -, -, -, hst, -⟩ := h3 (by omega)
      exact Or.inr hst
    have hbm : IsMember R t b := by
      have := hne b
      have hlt : (R.lt t b).mem.data.val < 4 := (R.lt t b).mem.data.isLt
      unfold IsMember; omega
    obtain ⟨hs, h0⟩ := hH1' b hbm
    rcases TC.st_run R h b hbm h0 hs with ⟨h4, hk6, hA, -⟩ | ⟨-, -, -, -, hst, -⟩
    · exact absurd hA (hH3 b hbm h4)
    · exact hst

open Classical in
/-- A vacating owner `a`: every member at `t` is in stage `DEC` with head `lab a`. -/
theorem TC.st_vall {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) (ha3 : (R.lt (t + 1) a).mem.data.val = 3) :
    (∃ g, IsMember R t g) ∧ ∀ b, IsMember R t b →
      (decode (R.lt t b).reg).stage = 4 ∧ (decode (R.lt t b).reg).head = R.lab a := by
  obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, S, hS, hSm⟩ := TC.st_vrun R h a ha1 ha3
  have hnA : ¬ TC.Acked R t g := fun hA' => htk (hA' a hgp.symm hgh.symm (Or.inl ha1))
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
    rotate_left 3
    · exact h.grp.2 g hg hg4 hg0 hk hnA
    all_goals exact (h.count g ⟨hg, hg4, hg0, by omega⟩).2 hnA
  refine ⟨⟨g, hg⟩, fun b hb => ?_⟩
  have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
  obtain ⟨-, hb4, -⟩ := hSm b hbS
  obtain ⟨-, -, hbh, -⟩ := h.group.2.1 b g hb hg hb4 hg4
  exact ⟨hb4, hbh.trans hgh⟩

/-- **Where a `DEC` member at `t + 1` comes from**: a vacating owner, a kept record, a fresh DFS
decision (stage `3`), or a fresh Retrace decision (stage `0`, mode `≠ 0`). -/
theorem TC.st_orig4 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R (t + 1) x) (hx4 : (decode (R.lt (t + 1) x).reg).stage = 4) :
    ((R.lt t x).mem.data.val = 1 ∧ (R.lt (t + 1) x).mem.data.val = 3) ∨
    (IsMember R t x ∧ (decode (R.lt t x).reg).stage = 4 ∧
      decRec (decode (R.lt (t + 1) x).reg) = decRec (decode (R.lt t x).reg)) ∨
    (IsMember R t x ∧ (decode (R.lt t x).reg).mode = 0 ∧ (decode (R.lt t x).reg).stage = 3) ∨
    (IsMember R t x ∧ (decode (R.lt t x).reg).mode ≠ 0 ∧ (decode (R.lt t x).reg).stage = 0) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hx' : (R.lt (t + 1) x).mem.data.val = 2 ∨ (R.lt (t + 1) x).mem.data.val = 3 := hx
  by_cases hr1 : (R.lt t x).mem.data.val = 1
  · left; exact ⟨hr1, by obtain ⟨-, hr, -, -⟩ := TC.st_srun R h x hr1; omega⟩
  have hxm : IsMember R t x := by
    have := hne x
    have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
    unfold IsMember; omega
  right
  by_cases h4 : (decode (R.lt t x).reg).stage = 4
  · left; exact ⟨hxm, h4, TC.st_rec R h x hxm h4 hx hx4⟩
  right
  by_cases h0 : (decode (R.lt t x).reg).mode = 0
  · by_cases h3 : (decode (R.lt t x).reg).stage = 3
    · left; exact ⟨hxm, h0, h3⟩
    exfalso
    by_cases hact : x ∈ R.act t
    · obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t x hact (hkk x) (hne x)
      have hstep : stepMember (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
          (viewOf (R.lt t x)) (sh_osOf (coLights (R.pos t) (R.lt t) x)) = out := by
        rw [← hout]
        rcases hxm with h' | h'
        · simp only [step, show (viewOf (R.lt t x)).role = 2 from h']
        · simp only [step, show (viewOf (R.lt t x)).role = 3 from h']
      have hn4 := TC.st_src (R.G.degree (R.pos t x)) (sh_revOf (R.G.rev (R.pos t x)))
        (viewOf (R.lt t x)) (sh_osOf (coLights (R.pos t) (R.lt t) x)) h0 h3 h4
      rw [hstep] at hn4
      obtain ⟨-, -, -, -, -, -, e_stage, -, -, -⟩ := TC.tk_fin hdec
      rw [e_stage] at hx4
      omega
    · obtain ⟨-, hl⟩ := R.hidle t x hact
      rw [hl] at hx4
      exact h4 hx4
  · right
    refine ⟨hxm, h0, ?_⟩
    rcases h.shape.2.2.2.2.2.1 x hxm h0 with e | e
    · exact e
    · exact absurd e h4

theorem TC.st_extk (me : View) : (execute me).reg.tick = me.r.tick := by
  unfold execute
  dsimp only
  split_ifs <;> rfl

theorem TC.st_stk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).reg.tick = me.r.tick ∨
      ∃ g ∈ os, isMem g = true ∧ g.r.stage = 4 ∧ me.r.tick ≠ g.r.dtgt := by
  unfold stepSettled
  simp only []
  split
  · exact Or.inl rfl
  · rename_i g0 hg0
    have hg : g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab) :=
      List.mem_of_mem_head? hg0
    obtain ⟨hgo, hgp⟩ := List.mem_filter.mp hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hgp
    split_ifs with hc hv
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨g0, hgo, hgp.1.1, hc.2, hc.1.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact Or.inr ⟨g0, hgo, hgp.1.1, hc.2, hc.1.2⟩
    · exact Or.inl rfl

set_option maxHeartbeats 1000000 in
theorem TC.st_tk0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hS : me.r.stage = 0) :
    (stepMember deg revN me os).reg.tick = me.r.tick := by
  unfold stepMember
  simp only [hS, Nat.reduceBEq, Bool.false_eq_true, ite_false]
  split_ifs
  all_goals (try split)
  all_goals (try split_ifs)
  all_goals first
    | rfl
    | (exfalso; omega)
    | (simp_all; done)

set_option maxHeartbeats 1000000 in
theorem TC.st_tk4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hS : me.r.stage = 4)
    (h0 : me.r.mode = 0) :
    (stepMember deg revN me os).reg.tick = me.r.tick ∨ me.r.tick ≠ me.r.dtgt := by
  simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]
  split
  all_goals (try split_ifs with hc)
  all_goals first
    | exact Or.inl (TC.st_extk me)
    | exact Or.inl rfl
    | (right
       simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
       exact hc.2)
    | (exfalso; omega)

/-- One round keeps the tick of an agent that is settled or a member in stage `0` or a DFS-mode
member in stage `DEC`, unless (settled) a member in `DEC` at its node has another `dtgt`, or (member)
its own `dtgt` differs from its tick. -/
theorem TC.st_tkrun {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o : Fin k)
    (ho : (R.lt t o).mem.data.val = 1 ∨ (IsMember R t o ∧ ((decode (R.lt t o).reg).stage = 0 ∨
      ((decode (R.lt t o).reg).stage = 4 ∧ (decode (R.lt t o).reg).mode = 0)))) :
    (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick ∨
      (∃ g, IsMember R t g ∧ R.pos t g = R.pos t o ∧ (decode (R.lt t g).reg).stage = 4 ∧
        (decode (R.lt t o).reg).tick ≠ (decode (R.lt t g).reg).dtgt) ∨
      (IsMember R t o ∧ (decode (R.lt t o).reg).stage = 4 ∧
        (decode (R.lt t o).reg).tick ≠ (decode (R.lt t o).reg).dtgt) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t o).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t o
    rw [hkk o] at this
    exact this
  have btk : (decode (R.lt t o).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  by_cases hact : o ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t o hact
    left; rw [hl]
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t o hact (hkk o) (hne o)
  obtain ⟨e_tick, -⟩ := TC.st_fin hdec
  rcases ho with ho1 | ⟨hom, hs⟩
  · have hstep : stepSettled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t o)).role = 1 from ho1]
    rcases TC.st_stk (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) with htk | ⟨g, hg, hgm, hg4, hne'⟩
    · left; rw [e_tick, ← hstep, htk]; exact min_eq_left btk
    · right; left
      obtain ⟨b, -, hbp, rfl⟩ := TC.tk_os_mem R t o g hg
      exact ⟨b, (TC.isMem_viewOf _).mp hgm, hbp, hg4, hne'⟩
  · have hstep : stepMember (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) = out := by
      rw [← hout]
      rcases hom with h' | h'
      · simp only [step, show (viewOf (R.lt t o)).role = 2 from h']
      · simp only [step, show (viewOf (R.lt t o)).role = 3 from h']
    rcases hs with h0 | ⟨h4, hm0⟩
    · have := TC.st_tk0 (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) (by simp [viewOf, h0])
      left; rw [e_tick, ← hstep, this]; exact min_eq_left btk
    · rcases TC.st_tk4 (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
          (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) (by simp [viewOf, h4])
          (by simp [viewOf, hm0]) with htk | htk
      · left; rw [e_tick, ← hstep, htk]; exact min_eq_left btk
      · right; right; exact ⟨hom, h4, htk⟩

/-! ## The record of a vacating owner -/

open Classical in
/-- The members `i` reads are order-free when every member at its node is in DFS mode with head
`lab o`, in stage `3` or in stage `DEC` not yet acknowledged (`TC.rm_msOk` without the frame). -/
theorem TC.st_msOk2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i o : Fin k)
    (hhome : home o = R.pos t i)
    (hall : ∀ y, IsMember R t y → R.pos t y = R.pos t i →
      (decode (R.lt t y).reg).mode = 0 ∧ R.lab o = (decode (R.lt t y).reg).head ∧
      ((decode (R.lt t y).reg).stage = 3 ∨
        ((decode (R.lt t y).reg).stage = 4 ∧ ¬ TC.Acked R t y))) :
    TC.MsOk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t o))
      (TC.msAt R t i) := by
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
    obtain ⟨y, hy, hpy, rfl⟩ := TC.rm_member_at R t i a ha
    obtain ⟨hmy, hly, hsy⟩ := hall y hy hpy
    show (decode (R.lt t y).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
      (sh_revOf (R.G.rev (R.pos t i))) (decode (R.lt t o).reg)).length
    rw [← hhome]
    rcases hsy with h3 | ⟨h4, hnA⟩
    · by_cases hj : 0 < (decode (R.lt t y).reg).job
      · exact h.jobs.2 y o hy hmy (Or.inr (Or.inr h3)) hj hly
      · omega
    · obtain ⟨jx1, jx2⟩ := h.jobx y o hy hmy (Or.inr (Or.inr (Or.inr ⟨h4, hnA⟩))) hly
      by_cases hlt : (decode (R.lt t o).reg).ptr +
          (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab y)).card <
          (probeOrder (R.G.degree (home o)) (sh_revOf (R.G.rev (home o)))
            (decode (R.lt t o).reg)).length
      · have := jx1 hlt; omega
      · have := jx2 (Nat.le_of_not_lt hlt); omega

/-- The record a vacating owner writes is the DFS decision over its group. -/
theorem TC.st_svreg (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : (stepSettled deg revN me os).role = 3) :
    ∃ g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab),
      decRec (stepSettled deg revN me os).reg = TC.dpj (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz) := by
  revert h3
  unfold stepSettled
  simp only []
  split
  · intro h; simp at h
  · rename_i g0 hg0
    have hg := List.mem_of_mem_head? hg0
    split_ifs with hc hv
    · intro _
      exact ⟨g0, hg, by simp [withDec, decRec, TC.dpj]⟩
    · intro h; simp at h
    · intro h; simp at h

open Classical in
/-- **A vacating owner** writes the record every member in stage `DEC` holds (`RecOk` M2 for the
members, `TC.ack_agree` for the order of the group). -/
theorem TC.st_vrec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) (ha3 : (R.lt (t + 1) a).mem.data.val = 3)
    (b : Fin k) (hb : IsMember R t b) (hb4 : (decode (R.lt t b).reg).stage = 4) :
    decRec (decode (R.lt (t + 1) a).reg) = decRec (decode (R.lt t b).reg) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, -⟩ := TC.st_vrun R h a ha1 ha3
  obtain ⟨-, hV⟩ := TC.st_vall R h a ha1 ha3
  have hagr : ∀ y, IsMember R t y →
      decRec (decode (R.lt t y).reg) = decRec (decode (R.lt t g).reg) :=
    fun y hy => h.sync.1 y g hy (hV y hy).1 hg hg4
  have hmem : ∀ y, IsMember R t y → (decode (R.lt t y).reg).mode = 0 ∧
      (decode (R.lt t y).reg).head = R.lab a ∧
      (decode (R.lt t y).reg).gsz = (decode (R.lt t g).reg).gsz ∧
      (decode (R.lt t a).reg).tick ≠ (decode (R.lt t y).reg).dtgt := by
    intro y hy
    obtain ⟨hgs, hmo, -, -⟩ := h.group.2.1 y g hy hg (hV y hy).1 hg4
    have e := hagr y hy
    simp only [decRec, List.cons.injEq, and_true] at e
    exact ⟨hmo.trans hg0, (hV y hy).2, hgs, by rw [e.2.2.2.1]; exact htk⟩
  have hnA : ∀ y, IsMember R t y → R.pos t y = R.pos t g → ¬ TC.Acked R t y :=
    fun y hy hpy hA => (hmem y hy).2.2.2
      (hA a (hpy.trans hgp).symm (hmem y hy).2.1.symm (Or.inl ha1))
  have hok := TC.st_msOk2 R h g a (by rw [← h.tree.1 a ha1, hgp]) (fun y hy hpy =>
    ⟨(hmem y hy).1, (hmem y hy).2.1.symm, Or.inr ⟨(hV y hy).1, hnA y hy hpy⟩⟩)
  rw [hgp] at hok
  have hM2 := h.recd.2 g a hg hg4 hg0 hgp.symm hgh.symm (Or.inl ha1) htk
  have hgd : decRec (decode (R.lt t g).reg) = TC.dpj (decideDfs (R.G.degree (R.pos t a))
      (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t a)) (TC.msAt R t g)
      (decode (R.lt t g).reg).gsz) := by
    have := ((TC.rm_withDec_iff _ _).mp hM2).2
    rw [hgp] at this
    exact this
  have hact : a ∈ R.act t := by
    by_contra hact
    obtain ⟨-, hl⟩ := R.hidle t a hact
    rw [hl] at ha3; omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t a hact (hkk a) (hne a)
  have hstep : stepSettled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t a)).role = 1 from ha1]
  rw [hrol, ← hstep] at ha3
  obtain ⟨g0, hg0m, hrec⟩ := TC.st_svreg _ _ _ _ ha3
  rw [hstep] at hrec
  obtain ⟨c, -, -, rfl⟩ := TC.tk_os_mem R t a g0 (List.mem_filter.mp hg0m).1
  have hcm : IsMember R t c := by
    have := (List.mem_filter.mp hg0m).2
    simp only [Bool.and_eq_true] at this
    exact (TC.isMem_viewOf _).mp this.1.1
  have hcg : (viewOf (R.lt t c)).r.gsz = (decode (R.lt t g).reg).gsz := by
    have := (hmem c hcm).2.2.1
    simpa [viewOf] using this
  have hagree := TC.ack_agree R t g a hgp.symm hg ha1
    (fun j _ hj => ⟨(hmem j hj).1, (hmem j hj).2.1⟩) (R.G.degree (R.pos t a))
    (sh_revOf (R.G.rev (R.pos t a))) (decode (R.lt t g).reg).gsz hok
  have hfd : decRec (decode (R.lt (t + 1) a).reg) =
      (decRec out.reg).map (fun x => min x (k + D + 8)) := by
    rw [hdec]
    exact (TC.rm_fin D k out.reg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbd := TC.rm_bd R h.basic g
  rw [hagr b hb, hfd, hrec, hcg]
  unfold TC.msAt at hgd
  rw [hagree, ← hgd]
  simp only [decRec, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact min_eq_left (hbd _ (by simp [Reg.toList]))

/-! ## The record of a fresh DFS decision -/

/-- A DFS-mode member in stage `3` that is in stage `DEC` after its step decided over the members at
its node, with the owner it found. -/
theorem TC.st_m3rec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : me.r.stage = 3) (hm : me.r.mode = 0)
    (h4 : (stepMember deg revN me os).reg.stage = 4) :
    ∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      decRec (stepMember deg revN me os).reg =
        TC.dpj (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz) := by
  rcases hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with
    _ | o
  · exfalso
    revert h4
    simp only [stepMember, h3, hm, hf, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals (try intro h4)
    all_goals omega
  · obtain ⟨hmo, hl, hb⟩ := TC.mh_find_some hf
    rcases TC.rm_cls3 deg revN me os h3 hm o hf with e | ⟨hc, -, e⟩ | ⟨hc, -, -, -, -, hD⟩
    · rw [e] at h4; dsimp only at h4; omega
    · exact ⟨o, hmo, hl, hb, hc, by rw [e]; simp [withDec, decRec, TC.dpj]⟩
    · obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, -⟩ := hD
      exact ⟨o, hmo, hl, hb, hc, by simp only [decRec, TC.dpj, d1, d2, d3, d4, d5, d6, d7, d8]⟩

open Classical in
/-- **A fresh DFS decision** in round `t`: the owner it reads, the group count, and the record. -/
theorem TC.st_frec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ham : IsMember R t a) (ha0 : (decode (R.lt t a).reg).mode = 0)
    (ha3 : (decode (R.lt t a).reg).stage = 3) (ha4 : (decode (R.lt (t + 1) a).reg).stage = 4) :
    ∃ o, R.pos t o = R.pos t a ∧ R.lab o = (decode (R.lt t a).reg).head ∧
      ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o) ∧
      (Finset.univ.filter (fun j => IsMember R t j)).card = (decode (R.lt t a).reg).gsz ∧
      decRec (decode (R.lt (t + 1) a).reg) = (TC.dpj (decideDfs (R.G.degree (R.pos t a))
        (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o)) (TC.msAt R t a)
        (decode (R.lt t a).reg).gsz)).map (fun x => min x (k + D + 8)) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hact : a ∈ R.act t := by
    by_contra hact
    obtain ⟨-, hl⟩ := R.hidle t a hact
    rw [hl] at ha4; omega
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t a hact (hkk a) (hne a)
  have hstep : stepMember (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]
    rcases ham with h' | h'
    · simp only [step, show (viewOf (R.lt t a)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t a)).role = 3 from h']
  have hfin := TC.rm_fin D k out.reg
  have hs4 : out.reg.stage = 4 := by
    have e := hfin.1
    rw [← hdec, ha4] at e
    rcases Nat.le_total out.reg.stage (k + D + 8) with hl | hl
    · rw [min_eq_left hl] at e; omega
    · rw [min_eq_right hl] at e; omega
  have hv3 : (viewOf (R.lt t a)).r.stage = 3 := by simpa [viewOf] using ha3
  have hv0 : (viewOf (R.lt t a)).r.mode = 0 := by simpa [viewOf] using ha0
  rw [← hstep] at hs4
  obtain ⟨ov, hov, hovl, hovr, hlen, hrec⟩ := TC.st_m3rec _ _ _ _ hv3 hv0 hs4
  rw [hstep] at hrec
  obtain ⟨o, hpo, rfl⟩ : ∃ o, R.pos t o = R.pos t a ∧ ov = viewOf (R.lt t o) := by
    rcases List.mem_cons.mp hov with rfl | hv
    · exact ⟨a, rfl, rfl⟩
    · obtain ⟨o, -, hpo, rfl⟩ := TC.tk_os_mem R t a ov hv
      exact ⟨o, hpo, rfl⟩
  have hlo : R.lab o = (decode (R.lt t a).reg).head := by
    rw [← TC.rm_lab R t o, hovl]; rfl
  have hro : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hovr
    rcases hovr with h1 | h1
    · left; exact h1
    · right; exact (TC.isMem_viewOf _).mp h1
  rw [TC.st_filter2, TC.st_cnt_ms R t a _ (by
      simp only [Bool.and_eq_true]
      exact ⟨(TC.isMem_viewOf _).mpr ham, by simp [viewOf, ha3]⟩)] at hlen
  obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h a ham ha0 ha3 ha4
  have hall : ∀ y, IsMember R t y → R.pos t y = R.pos t a := by
    intro y hy
    obtain ⟨hys, hy0, hyh⟩ := hH1 y hy
    rcases hys with hy3 | hy4
    · obtain ⟨o1, ho1, -, hh1⟩ := h.mode.1 y hy hy0
      obtain ⟨o2, ho2, -, hh2⟩ := h.mode.1 a ham ha0
      have e : o1 = o2 := R.hlab (ho1.trans (hyh.trans ho2.symm))
      rw [e] at hh1
      have b1 : TC.baseOf R t y = R.pos t y := by unfold TC.baseOf; rw [if_neg (by omega)]
      have b2 : TC.baseOf R t a = R.pos t a := by unfold TC.baseOf; rw [if_neg (by omega)]
      exact b1.symm.trans (hh1.symm.trans (hh2.trans b2))
    · by_contra hp
      exact hH3 y hy hy4 (fun o' hpo' hlo' _ => (hp (hpo'.symm.trans (by
        rw [R.hlab (hlo'.trans (hyh.trans hlo.symm))]; exact hpo))).elim)
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t a).reg).gsz := by
    refine Eq.trans (congrArg Finset.card ?_) hlen
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      refine ⟨hall y hy, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨(TC.isMem_viewOf _).mpr hy, ?_⟩
      rcases (hH1 y hy).1 with e | e <;> simp [viewOf, e]
    · rintro ⟨-, hq'⟩
      simp only [Bool.and_eq_true] at hq'
      exact (TC.isMem_viewOf _).mp hq'.1
  refine ⟨o, hpo, hlo, hro, hcard, ?_⟩
  rw [hdec, hfin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hrec]
  rfl

open Classical in
/-- Before a fresh DFS decision of `a`, the decision over the members `a` reads equals the one over
the members any member `b` at its node reads. -/
theorem TC.st_fperm {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ham : IsMember R t a) (ha0 : (decode (R.lt t a).reg).mode = 0)
    (ha3 : (decode (R.lt t a).reg).stage = 3) (ha4 : (decode (R.lt (t + 1) a).reg).stage = 4)
    (o : Fin k) (hlo : R.lab o = (decode (R.lt t a).reg).head) (b : Fin k) (hb : IsMember R t b)
    (hpb : R.pos t b = R.pos t a) (G : ℕ) :
    decideDfs (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o))
        (TC.msAt R t a) G =
      decideDfs (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t o))
        (TC.msAt R t b) G := by
  obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h a ham ha0 ha3 ha4
  obtain ⟨o2, ho2, -, hh2⟩ := h.mode.1 a ham ha0
  have e : o2 = o := R.hlab (ho2.trans hlo.symm)
  rw [e] at hh2
  have hhome : home o = R.pos t a := by rw [hh2]; unfold TC.baseOf; rw [if_neg (by omega)]
  have hok := TC.st_msOk2 R h a o hhome (fun y hy _ => by
    obtain ⟨hys, hy0, hyh⟩ := hH1 y hy
    refine ⟨hy0, hlo.trans hyh.symm, ?_⟩
    rcases hys with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e, hH3 y hy e⟩)
  have hperm : (TC.msAt R t a).Perm (TC.msAt R t b) := by
    apply Multiset.coe_eq_coe.mp
    unfold TC.msAt
    rw [TC.rm_local_coe R t a isMem ((TC.isMem_viewOf _).mpr ham),
      TC.rm_local_coe R t b isMem ((TC.isMem_viewOf _).mpr hb), hpb]
  exact TC.decideDfs_perm _ _ _ G hperm hok

/-- The record of a member is its own clamp. -/
theorem TC.st_clamp {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    decRec (decode (R.lt t c).reg) =
      (decRec (decode (R.lt t c).reg)).map (fun x => min x (k + D + 8)) := by
  have hbd := TC.rm_bd R h.basic c
  simp only [decRec, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (min_eq_left (hbd _ (by simp [Reg.toList]))).symm

open Classical in
/-- **A kept record and a fresh DFS decision agree** (`RecOk` M2 for the kept record). -/
theorem TC.st_kf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ham : IsMember R t a) (ha4 : (decode (R.lt t a).reg).stage = 4) (b : Fin k)
    (hbm : IsMember R t b) (hb0 : (decode (R.lt t b).reg).mode = 0)
    (hb3 : (decode (R.lt t b).reg).stage = 3) (hb4 : (decode (R.lt (t + 1) b).reg).stage = 4) :
    decRec (decode (R.lt t a).reg) = decRec (decode (R.lt (t + 1) b).reg) := by
  obtain ⟨hH1, hH3⟩ := TC.st_fresh0 R h b hbm hb0 hb3 hb4
  obtain ⟨-, ha0, hah⟩ := hH1 a ham
  have hnA := hH3 a ham ha4
  unfold TC.Acked at hnA
  push_neg at hnA
  obtain ⟨o', hpo', hlo', hro', htk'⟩ := hnA
  have hM2 := h.recd.2 a o' ham ha4 ha0 hpo' hlo' hro' htk'
  have hgd := ((TC.rm_withDec_iff _ _).mp hM2).2
  obtain ⟨ob, hpob, hlob, -, hcb, hB⟩ := TC.st_frec R h b hbm hb0 hb3 hb4
  have e : o' = ob := R.hlab (hlo'.trans (hah.trans hlob.symm))
  rw [e] at hgd hpo'
  have hpab : R.pos t a = R.pos t b := hpo'.symm.trans hpob
  have hcA := TC.st_count R h b hbm (by omega) (by omega) a ham ha4 ha0
  rw [hB, ← hcb, TC.st_fperm R h b hbm hb0 hb3 hb4 ob hlob a ham hpab, ← hpab, hcA, ← hgd]
  exact TC.st_clamp R h a

open Classical in
/-- **Two fresh DFS decisions agree.** -/
theorem TC.st_ff {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ham : IsMember R t a) (ha0 : (decode (R.lt t a).reg).mode = 0)
    (ha3 : (decode (R.lt t a).reg).stage = 3) (ha4 : (decode (R.lt (t + 1) a).reg).stage = 4)
    (b : Fin k) (hbm : IsMember R t b) (hb0 : (decode (R.lt t b).reg).mode = 0)
    (hb3 : (decode (R.lt t b).reg).stage = 3) (hb4 : (decode (R.lt (t + 1) b).reg).stage = 4) :
    decRec (decode (R.lt (t + 1) a).reg) = decRec (decode (R.lt (t + 1) b).reg) := by
  obtain ⟨oa, hpoa, hloa, -, hca, hA⟩ := TC.st_frec R h a ham ha0 ha3 ha4
  obtain ⟨ob, hpob, hlob, -, hcb, hB⟩ := TC.st_frec R h b hbm hb0 hb3 hb4
  obtain ⟨-, -, hhd, -⟩ := h.group.1 a b ham hbm (by omega) (by omega)
  have e : ob = oa := R.hlab (hlob.trans ((hhd ha0).symm.trans hloa.symm))
  rw [e] at hB hpob
  have hpab : R.pos t b = R.pos t a := hpob.symm.trans hpoa
  rw [hA, hB, hpab, ← hca, ← hcb, TC.st_fperm R h a ham ha0 ha3 ha4 oa hloa b hbm hpab]

/-- A pending designee and a Retrace member in stage `0` with a settled agent at its node and no
Retrace record there do not coexist (the designee's home is that node: `OwnTree`, `HomesOk`). -/
theorem TC.st_pendR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (hP : TC.Pending R t a) (b : Fin k) (hb : IsMember R t b)
    (hbm : (decode (R.lt t b).reg).mode ≠ 0) (hb0 : (decode (R.lt t b).reg).stage = 0)
    (hF : ∀ c, IsMember R t c → (decode (R.lt t c).reg).stage = 4 →
      (decode (R.lt t c).reg).mode ≠ 0 → R.pos t c ≠ R.pos t b)
    (o : Fin k) (ho1 : (R.lt t o).mem.data.val = 1) (hpo : R.pos t o = R.pos t b) : False := by
  have hha := h.tree.2.1 a hP
  obtain ⟨ham, ha4, hdn, hk⟩ := hP
  have hT : TC.TreeAg R t a := by
    rcases hk with k2 | k45
    · exact Or.inr (Or.inr ⟨ham, ha4, k2, hdn⟩)
    · exact Or.inr (Or.inl (h.basic.2.2.2 a ham ha4 hdn k45))
  have hpb : R.pos t b = TC.mvP R.G (R.pos t a) (decode (R.lt t a).reg).dport := by
    by_cases ma : (decode (R.lt t a).reg).mode = 0
    · have k2 : (decode (R.lt t a).reg).dkind = 2 := by
        rcases (h.deck a ham ha4).1 ma with e | e | e | e <;> omega
      have hA : TC.Acked R t a := fun o' _ hl _ =>
        h.sync.2 a o' ham ha4 ma (Or.inr (Or.inl k2)) ⟨b, hb, by omega, by omega⟩ hl
      have hp := ((h.dpos a ⟨ham, ha4, ma, Or.inr (Or.inl k2)⟩).2 hA b hb (by omega)).1
      rw [if_neg (show ¬ ((decode (R.lt t a).reg).dkind = 1) by omega)] at hp
      exact hp
    · rcases (h.retg a ham ha4 ma ((h.deck a ham ha4).2.1 ma)).2.1 b hb (by omega) with
        ⟨-, -, -, -, -, hpx⟩ | ⟨-, -, -, -, -, hpx⟩
      · exact hpx
      · exact absurd hpx.symm (hF a ham ha4 ma)
  have e : a = o := h.homes.1 a o hT (Or.inl ho1) (by rw [hha, ← hpb, ← hpo, h.tree.1 o ho1])
  rw [e] at ham
  unfold IsMember at ham
  omega

open Classical in
/-- **A fresh Retrace decision** of a stage-`0` member `b` in round `t`: the record of a Retrace
member in `DEC` at `b`'s node (`RetRecOk`), or, with no such record, `decideRet` over a node that
holds every member except pending designees (`TC.rj_co`). -/
theorem TC.st_rdec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (b : Fin k)
    (hRb : IsMember R t b ∧ (decode (R.lt t b).reg).mode ≠ 0 ∧ (decode (R.lt t b).reg).stage = 0)
    (hb4 : (decode (R.lt (t + 1) b).reg).stage = 4)
    (hb : (R.lt (t + 1) b).mem.data.val = 2 ∨ (R.lt (t + 1) b).mem.data.val = 3) :
    (∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
      decRec (decode (R.lt (t + 1) b).reg) = decRec (decode (R.lt t c).reg)) ∨
    ((∀ c, IsMember R t c → (decode (R.lt t c).reg).stage = 4 →
      (decode (R.lt t c).reg).mode ≠ 0 → R.pos t c ≠ R.pos t b) ∧
     (∀ j, IsMember R t j → (R.pos t j = R.pos t b ∧ (decode (R.lt t j).reg).stage ≠ 4) ∨
      TC.Pending R t j) ∧
     ∃ o, (R.lt t o).mem.data.val = 1 ∧ R.pos t o = R.pos t b ∧
      decRec (decode (R.lt (t + 1) b).reg) =
          (decRec (withDec (decode (R.lt t b).reg) (decideRet (viewOf (R.lt t o)) (TC.msAt R t b)
            (decode (R.lt t b).reg).mode (decode (R.lt t b).reg).carry
            (decode (R.lt t b).reg).gsz))).map (fun x => min x (k + D + 8))) := by
  obtain ⟨hi, hm, hs⟩ := hRb
  rcases TC.rj_mem h b hi with ⟨eK, -, -⟩ | e1 | ⟨em0, -⟩ | ⟨hs4', -⟩ |
    ⟨-, hs0, -, -, o, ho1, hpo, hcnt, -, -, erec⟩
  · rw [eK] at hb4; omega
  · omega
  · exact absurd em0 hm
  · omega
  by_cases hF1 : ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
      (decode (R.lt t c).reg).mode ≠ 0 ∧ R.pos t c = R.pos t b
  · left
    obtain ⟨c, hc, hsc, hmc, hpc⟩ := hF1
    have hkc := (h.deck c hc hsc).2.1 hmc
    rcases (h.retg c hc hsc hmc hkc).2.1 b hi (by omega) with ⟨-, -, hmd, -, -, hpx⟩ |
      ⟨-, hg, hmd, hca, -, -⟩
    · exfalso
      by_cases k6 : (decode (R.lt t c).reg).dkind = 6
      · have := (h.rstop c hc hsc hmc k6).2.1
        omega
      · have k45 : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 := by
          omega
        exact h.tgt c hc hsc (Or.inr (Or.inr k45)) (hpx.symm.trans hpc.symm)
    have hRR := h.retr c o hc hsc hmc ⟨b, hi, hs, hpc.symm⟩ (hpo.trans hpc.symm) ho1
    rw [hmd, hca, hg, TC.rj_dret_eq h (viewOf (R.lt t o)) hc hi hpc.symm,
      TC.rj_withDec_rec _ (decode (R.lt t c).reg), ← hRR, TC.rj_rec_bd h c] at erec
    exact ⟨c, hc, hsc, erec⟩
  · right
    have hF : ∀ c, IsMember R t c → (decode (R.lt t c).reg).stage = 4 →
        (decode (R.lt t c).reg).mode ≠ 0 → R.pos t c ≠ R.pos t b :=
      fun c hc hsc hmc hpc => hF1 ⟨c, hc, hsc, hmc, hpc⟩
    exact ⟨hF, TC.rj_co h b hi hs hm hcnt hF, o, ho1, hpo, erec⟩

/-- **A kept record and a fresh Retrace decision agree.** -/
theorem TC.st_kr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ham : IsMember R t a) (ha4t : (decode (R.lt t a).reg).stage = 4) (b : Fin k)
    (hRb : IsMember R t b ∧ (decode (R.lt t b).reg).mode ≠ 0 ∧ (decode (R.lt t b).reg).stage = 0)
    (hb4 : (decode (R.lt (t + 1) b).reg).stage = 4)
    (hb : (R.lt (t + 1) b).mem.data.val = 2 ∨ (R.lt (t + 1) b).mem.data.val = 3) :
    decRec (decode (R.lt t a).reg) = decRec (decode (R.lt (t + 1) b).reg) := by
  rcases TC.st_rdec R h b hRb hb4 hb with ⟨c, hc, hsc, e⟩ | ⟨hF, hco, o, ho1, hpo, -⟩
  · rw [e]; exact h.sync.1 a c ham ha4t hc hsc
  · rcases hco a ham with ⟨-, h4⟩ | hP
    · exact absurd ha4t h4
    · exact (TC.st_pendR R h a hP b hRb.1 hRb.2.1 hRb.2.2 hF o ho1 hpo).elim

/-- **Two fresh Retrace decisions agree.** -/
theorem TC.st_rr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (hRa : IsMember R t a ∧ (decode (R.lt t a).reg).mode ≠ 0 ∧ (decode (R.lt t a).reg).stage = 0)
    (ha4 : (decode (R.lt (t + 1) a).reg).stage = 4)
    (ha : (R.lt (t + 1) a).mem.data.val = 2 ∨ (R.lt (t + 1) a).mem.data.val = 3) (b : Fin k)
    (hRb : IsMember R t b ∧ (decode (R.lt t b).reg).mode ≠ 0 ∧ (decode (R.lt t b).reg).stage = 0)
    (hb4 : (decode (R.lt (t + 1) b).reg).stage = 4)
    (hb : (R.lt (t + 1) b).mem.data.val = 2 ∨ (R.lt (t + 1) b).mem.data.val = 3) :
    decRec (decode (R.lt (t + 1) a).reg) = decRec (decode (R.lt (t + 1) b).reg) := by
  rcases TC.st_rdec R h a hRa ha4 ha with ⟨c, hc, hsc, ea⟩ | ⟨hFa, hcoa, oa, hoa, hpoa, ea⟩ <;>
  rcases TC.st_rdec R h b hRb hb4 hb with ⟨d, hd, hsd, eb⟩ | ⟨hFb, hcob, ob, hob, hpob, eb⟩
  · rw [ea, eb]; exact h.sync.1 c d hc hsc hd hsd
  · rcases hcob c hc with ⟨-, h4⟩ | hP
    · exact absurd hsc h4
    · exact (TC.st_pendR R h c hP b hRb.1 hRb.2.1 hRb.2.2 hFb ob hob hpob).elim
  · rcases hcoa d hd with ⟨-, h4⟩ | hP
    · exact absurd hsd h4
    · exact (TC.st_pendR R h d hP a hRa.1 hRa.2.1 hRa.2.2 hFa oa hoa hpoa).elim
  · obtain ⟨ham, -, hsa⟩ := hRa
    obtain ⟨hbm, -, hsb⟩ := hRb
    have hpab : R.pos t b = R.pos t a := by
      rcases hcoa b hbm with ⟨e, -⟩ | hP
      · exact e
      · have := hP.2.1; omega
    obtain rfl : ob = oa := TC.rj_set_uniq h hob hoa (hpob.trans (hpab.trans hpoa.symm))
    obtain ⟨hg, hmd, -, hca⟩ := h.group.1 b a hbm ham (by omega) (by omega)
    rw [ea, eb, hg, hmd, hca, TC.rj_dret_eq h (viewOf (R.lt t ob)) ham hbm hpab,
      TC.rj_withDec_rec (decode (R.lt t b).reg) (decode (R.lt t a).reg)]

/-- **`SyncOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.sync_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.SyncOk R (t + 1) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a b ha ha4 hb hb4
    rcases TC.st_orig4 R h a ha ha4 with hVa | ⟨ham, ha4t, hra⟩ | hFa | hRa
    all_goals rcases TC.st_orig4 R h b hb hb4 with hVb | ⟨hbm, hb4t, hrb⟩ | hFb | hRb
    -- both records kept
    case inr.inl.inr.inl => rw [hra, hrb]; exact h.sync.1 a b ham ha4t hbm hb4t
    -- two vacating owners are one agent
    case refine_1.inl.inl =>
      obtain ⟨⟨g, hg⟩, hA⟩ := TC.st_vall R h a hVa.1 hVa.2
      obtain ⟨-, hB⟩ := TC.st_vall R h b hVb.1 hVb.2
      have e : a = b := R.hlab ((hA g hg).2.symm.trans (hB g hg).2)
      rw [e]
    -- a vacating owner leaves no member outside `DEC` to decide afresh
    case refine_1.inl.inr.inr.inl =>
      have e1 := hFb.2.2
      have e2 := ((TC.st_vall R h a hVa.1 hVa.2).2 b hFb.1).1
      omega
    case refine_1.inl.inr.inr.inr =>
      have e1 := hRb.2.2
      have e2 := ((TC.st_vall R h a hVa.1 hVa.2).2 b hRb.1).1
      omega
    case refine_1.inr.inr.inl.inl =>
      have e1 := hFa.2.2
      have e2 := ((TC.st_vall R h b hVb.1 hVb.2).2 a hFa.1).1
      omega
    case refine_1.inr.inr.inr.inl =>
      have e1 := hRa.2.2
      have e2 := ((TC.st_vall R h b hVb.1 hVb.2).2 a hRa.1).1
      omega
    -- members outside `DEC` share their mode
    case refine_1.inr.inr.inl.inr.inr.inr =>
      obtain ⟨-, e, -⟩ := h.group.1 a b hFa.1 hRb.1 (by omega) (by omega)
      exact absurd (e.symm.trans hFa.2.1) hRb.2.1
    case refine_1.inr.inr.inr.inr.inr.inl =>
      obtain ⟨-, e, -⟩ := h.group.1 a b hRa.1 hFb.1 (by omega) (by omega)
      exact absurd (e.trans hFb.2.1) hRa.2.1
    -- a vacating owner writes the record of the members in `DEC`
    all_goals first
      | (rw [hrb]; exact TC.st_vrec R h a hVa.1 hVa.2 b hbm hb4t)
      | (rw [hra]; exact (TC.st_vrec R h b hVb.1 hVb.2 a ham ha4t).symm)
      | (rw [hra]; exact TC.st_kf R h a ham ha4t b hFb.1 hFb.2.1 hFb.2.2 hb4)
      | (rw [hrb]; exact (TC.st_kf R h b hbm hb4t a hFa.1 hFa.2.1 hFa.2.2 ha4).symm)
      | exact TC.st_ff R h a hFa.1 hFa.2.1 hFa.2.2 ha4 b hFb.1 hFb.2.1 hFb.2.2 hb4
      | (rw [hra]; exact TC.st_kr R h a ham ha4t b hRb hb4 hb)
      | (rw [hrb]; exact (TC.st_kr R h b hbm hb4t a hRa ha4 ha).symm)
      | exact TC.st_rr R h a hRa ha4 ha b hRb hb4 hb
  intro i o hi hi4' hi0' hik' hexj hlo
  obtain ⟨j, hj, hj3, hj4⟩ := hexj
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have no34 : (∀ b, IsMember R (t + 1) b → (decode (R.lt (t + 1) b).reg).stage = 3 ∨
      (decode (R.lt (t + 1) b).reg).stage = 4) → False := fun hall => by
    rcases hall j hj with e | e
    · exact hj3 e
    · exact hj4 e
  have noAll : (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 ∧
      (decode (R.lt t b).reg).mode = 0 ∧
      ((decode (R.lt t b).reg).dkind ≠ 6 → ¬ TC.Acked R t b)) → False :=
    fun hall => no34 (fun b hb => Or.inr (TC.st_alldec R h hall b hb))
  by_cases hi1 : (R.lt t i).mem.data.val = 1
  · exfalso
    have hi3 : (R.lt (t + 1) i).mem.data.val = 3 := by
      obtain ⟨-, hr, -, -⟩ := TC.st_srun R h i hi1
      have : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := hi
      omega
    obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, S, hS, hSm⟩ := TC.st_vrun R h i hi1 hi3
    have hnA : ¬ TC.Acked R t g := fun hA' => htk (hA' i hgp.symm hgh.symm (Or.inl hi1))
    have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
        (decode (R.lt t g).reg).gsz := by
      rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
      rotate_left 3
      · exact h.grp.2 g hg hg4 hg0 hk hnA
      all_goals exact (h.count g ⟨hg, hg4, hg0, by omega⟩).2 hnA
    apply noAll
    intro b hb
    have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
    obtain ⟨-, hb4, hbp⟩ := hSm b hbS
    obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b g hb hg hb4 hg4
    have hag := h.sync.1 b g hb hb4 hg hg4
    simp only [decRec, List.cons.injEq, and_true] at hag
    refine ⟨hb4, hbm.trans hg0, fun _ hAb => htk ?_⟩
    have := hAb i hbp.symm (by rw [hbh, hgh]) (Or.inl hi1)
    exact this.trans hag.2.2.2.1
  have him : IsMember R t i := by
    have := hne i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember; omega
  have hi0 : (decode (R.lt t i).reg).mode = 0 := by
    rcases TC.mh_run R h i hi with ⟨e, -, -⟩ | ⟨hr1, -⟩ | ⟨-, -, -, hmo, -⟩ |
      ⟨-, -, -, -, hs4, -⟩ | ⟨-, -, -, -, hs0, -⟩
    · rw [← e]; exact hi0'
    · exact absurd hr1 hi1
    · rw [← hmo]; exact hi0'
    · exact absurd hi4' hs4
    · omega
  have his : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4 := by
    by_contra hc
    push_neg at hc
    by_cases hact : i ∈ R.act t
    · obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t i hact (hkk i) (hne i)
      have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
        rw [← hout]
        rcases him with h' | h'
        · simp only [step, show (viewOf (R.lt t i)).role = 2 from h']
        · simp only [step, show (viewOf (R.lt t i)).role = 3 from h']
      have hn4 := TC.st_src (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hi0 hc.1 hc.2
      rw [hstep] at hn4
      obtain ⟨-, -, -, -, -, -, e_stage, -, -, -⟩ := TC.tk_fin hdec
      rw [e_stage] at hi4'
      omega
    · obtain ⟨-, hl⟩ := R.hidle t i hact
      rw [hl] at hi4'
      exact hc.2 hi4'
  rcases his with hi3 | hi4
  · exact (no34 (TC.st_fresh R h i him hi0 hi3 hi4').2).elim
  have hrec := TC.st_rec R h i him hi4 hi hi4'
  simp only [decRec, List.cons.injEq, and_true] at hrec
  obtain ⟨ek, -, -, et, -, -, -, -⟩ := hrec
  have hik : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3 := by rw [← ek]; exact hik'
  have hdr : TC.DfsRec R t i := ⟨him, hi4, hi0, hik⟩
  rcases TC.st_run R h i him hi0 (Or.inr hi4) with ⟨-, -, -, hex⟩ |
    ⟨-, -, -, hihd, -, -, -, -⟩
  · exfalso
    have hi'' : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := hi
    rcases hex with e | e <;> omega
  by_cases hAt : TC.Acked R t i
  swap
  · -- not acknowledged: every member stays in stages `3`/`4`
    exfalso
    have h34 : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 3 ∨
        (decode (R.lt t b).reg).stage = 4 := by
      intro b hb
      by_contra hc
      push_neg at hc
      apply hAt
      intro o' _ hlo' _
      exact h.sync.2 i o' him hi4 hi0 hik ⟨b, hb, hc.1, hc.2⟩ hlo'
    by_cases hj1 : (R.lt t j).mem.data.val = 1
    · obtain ⟨-, hr, -, h3⟩ := TC.st_srun R h j hj1
      have hj' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
      obtain ⟨-, -, -, -, hst, -⟩ := h3 (by omega)
      exact hj4 hst
    have hjm : IsMember R t j := by
      have := hne j
      have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
      unfold IsMember; omega
    have hjs := h34 j hjm
    have hj0 : (decode (R.lt t j).reg).mode = 0 := by
      rcases hjs with hj3t | hj4t
      · rcases h.group.2.2.1 i j him hjm hi4 (by omega) (by omega) with ⟨-, e, -⟩ | ⟨e, -⟩
        · rw [e]; exact hi0
        · omega
      · obtain ⟨-, e, -⟩ := h.group.2.1 j i hjm him hj4t hi4
        rw [e]; exact hi0
    rcases TC.st_run R h j hjm hj0 hjs with ⟨hj4t, -, hAj, -⟩ | ⟨-, -, -, -, hst, -⟩
    · apply hAt
      intro o' hpo' hlo' hro'
      have hjp := (h.dpos i hdr).1 j hjm hj4t
      obtain ⟨-, -, hjh, -⟩ := h.group.2.1 j i hjm him hj4t hi4
      have hag := h.sync.1 j i hjm hj4t him hi4
      simp only [decRec, List.cons.injEq, and_true] at hag
      have := hAj o' (by rw [hpo', hjp]) (by rw [hjh]; exact hlo') hro'
      exact this.trans hag.2.2.2.1
    · rcases hst with e | e
      · exact hj3 e
      · exact hj4 e
  -- acknowledged at `t`: the owner had `tick = dtgt` and keeps it
  have hlo0 : R.lab o = (decode (R.lt t i).reg).head := by rw [hlo, hihd]
  have hro : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
    have := hne o
    have hlt : (R.lt t o).mem.data.val < 4 := (R.lt t o).mem.data.isLt
    unfold IsMember; omega
  have htko : (decode (R.lt t o).reg).tick = (decode (R.lt t i).reg).dtgt := by
    by_cases hex : ∃ b, IsMember R t b ∧ (decode (R.lt t b).reg).stage ≠ 3 ∧
        (decode (R.lt t b).reg).stage ≠ 4
    · exact h.sync.2 i o him hi4 hi0 hik hex hlo0
    push_neg at hex
    have hall4 : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 := by
      intro b hb
      by_contra hb4
      have h0 := (h.dsync.2 i hdr hAt b hb hb4).1
      exact hb4 (hex b hb (by omega))
    have hpo : R.pos t o = R.pos t i := by
      rcases hro with ho1 | hom
      · obtain ⟨o2, hlo2, -, hho2⟩ := h.mode.1 i him hi0
        have e : o2 = o := R.hlab (hlo2.trans hlo0.symm)
        rw [e] at hho2
        rw [h.tree.1 o ho1, hho2]
        unfold TC.baseOf; rw [if_neg (by omega)]
      · exact (h.dpos i hdr).1 o hom (hall4 o hom)
    exact hAt o hpo hlo0 hro
  have hok : (R.lt t o).mem.data.val = 1 ∨ (IsMember R t o ∧ ((decode (R.lt t o).reg).stage = 0 ∨
      ((decode (R.lt t o).reg).stage = 4 ∧ (decode (R.lt t o).reg).mode = 0))) := by
    rcases hro with ho1 | hom
    · exact Or.inl ho1
    · right
      refine ⟨hom, ?_⟩
      by_cases ho4 : (decode (R.lt t o).reg).stage = 4
      · right
        refine ⟨ho4, ?_⟩
        obtain ⟨-, e, -⟩ := h.group.2.1 o i hom him ho4 hi4
        rw [e]; exact hi0
      · left; exact (h.dsync.2 i hdr hAt o hom ho4).1
  rcases TC.st_tkrun R h o hok with htk | ⟨g, hg, -, hg4, hne'⟩ | ⟨hom, ho4, hne'⟩
  · rw [htk, htko, et]
  · exfalso
    have hag := h.sync.1 g i hg hg4 him hi4
    simp only [decRec, List.cons.injEq, and_true] at hag
    exact hne' (htko.trans hag.2.2.2.1.symm)
  · exfalso
    have hag := h.sync.1 o i hom ho4 him hi4
    simp only [decRec, List.cons.injEq, and_true] at hag
    exact hne' (htko.trans hag.2.2.2.1.symm)

set_option maxHeartbeats 2000000 in
/-- **`DecSyncOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.dsync_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DecSyncOk R (t + 1) := by
  classical
  have hdk := TC.deck_succ R hroot hinit ht h
  refine ⟨fun i hi hi4 hk => ?_, ?_⟩
  · by_contra hm
    rcases (hdk i hi hi4).2.1 hm with e | e | e <;> rcases hk with e' | e' | e' <;> omega
  intro i hdr hA j hj hj4
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨him', hi4', hi0', hik'⟩ := hdr
  have noAll : (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 ∧
      (decode (R.lt t b).reg).mode = 0 ∧
      ((decode (R.lt t b).reg).dkind ≠ 6 → ¬ TC.Acked R t b)) → False :=
    fun hall => hj4 (TC.st_alldec R h hall j hj)
  -- a vacating owner: all members were in `DEC` with a record it had not acknowledged
  by_cases hi1 : (R.lt t i).mem.data.val = 1
  · exfalso
    have hi3 : (R.lt (t + 1) i).mem.data.val = 3 := by
      obtain ⟨-, hr, -, -⟩ := TC.st_srun R h i hi1
      have : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := him'
      omega
    obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, S, hS, hSm⟩ := TC.st_vrun R h i hi1 hi3
    have hnA : ¬ TC.Acked R t g := fun hA' => htk (hA' i hgp.symm hgh.symm (Or.inl hi1))
    have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
        (decode (R.lt t g).reg).gsz := by
      rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
      rotate_left 3
      · exact h.grp.2 g hg hg4 hg0 hk hnA
      all_goals exact (h.count g ⟨hg, hg4, hg0, by omega⟩).2 hnA
    apply noAll
    intro b hb
    have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
    obtain ⟨-, hb4, hbp⟩ := hSm b hbS
    obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b g hb hg hb4 hg4
    have hag := h.sync.1 b g hb hb4 hg hg4
    simp only [decRec, List.cons.injEq, and_true] at hag
    refine ⟨hb4, hbm.trans hg0, fun _ hAb => htk ?_⟩
    have := hAb i hbp.symm (by rw [hbh, hgh]) (Or.inl hi1)
    exact this.trans hag.2.2.2.1
  have him : IsMember R t i := by
    have := hne i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember; omega
  have hi0 : (decode (R.lt t i).reg).mode = 0 := by
    rcases TC.mh_run R h i him' with ⟨e, -, -⟩ | ⟨hr1, -⟩ | ⟨-, -, -, hmo, -⟩ |
      ⟨-, -, -, -, hs4, -⟩ | ⟨-, -, -, -, hs0, -⟩
    · rw [← e]; exact hi0'
    · exact absurd hr1 hi1
    · rw [← hmo]; exact hi0'
    · exact absurd hi4' hs4
    · omega
  have his : (decode (R.lt t i).reg).stage = 3 ∨ (decode (R.lt t i).reg).stage = 4 := by
    by_contra hc
    push_neg at hc
    by_cases hact : i ∈ R.act t
    · obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t i hact (hkk i) (hne i)
      have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
        rw [← hout]
        rcases him with h' | h'
        · simp only [step, show (viewOf (R.lt t i)).role = 2 from h']
        · simp only [step, show (viewOf (R.lt t i)).role = 3 from h']
      have hn4 := TC.st_src (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hi0 hc.1 hc.2
      rw [hstep] at hn4
      obtain ⟨-, -, -, -, -, -, e_stage, -, -, -⟩ := TC.tk_fin hdec
      rw [e_stage] at hi4'
      omega
    · obtain ⟨-, hl⟩ := R.hidle t i hact
      rw [hl] at hi4'
      exact hc.2 hi4'
  -- a fresh decision is not acknowledged
  rcases his with hi3 | hi4
  · exact absurd hA (TC.st_fresh R h i him hi0 hi3 hi4').1
  have hrec := TC.st_rec R h i him hi4 him' hi4'
  simp only [decRec, List.cons.injEq, and_true] at hrec
  obtain ⟨ek, -, -, et, eG, eh, em, ec⟩ := hrec
  have hik : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
      (decode (R.lt t i).reg).dkind = 3 := by rw [← ek]; exact hik'
  have hdr : TC.DfsRec R t i := ⟨him, hi4, hi0, hik⟩
  -- not acknowledged at `t`: the owner acknowledges in round `t`, so all members are in `DEC`
  by_cases hAt : TC.Acked R t i
  swap
  · exfalso
    rcases TC.st_run R h i him hi0 (Or.inr hi4) with ⟨-, -, hA', -⟩ |
      ⟨-, hip, -, hihd, -, -, -, -⟩
    · exact hAt hA'
    have h34 : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 3 ∨
        (decode (R.lt t b).reg).stage = 4 := by
      intro b hb
      by_contra hc
      push_neg at hc
      apply hAt
      intro o _ hlo _
      exact h.sync.2 i o him hi4 hi0 hik ⟨b, hb, hc.1, hc.2⟩ hlo
    have hAt0 := hAt
    unfold TC.Acked at hAt
    push_neg at hAt
    obtain ⟨o, hpo, hlo, hro, hto⟩ := hAt
    have hk6' : (decode (R.lt t i).reg).dkind = 1 ∨ (decode (R.lt t i).reg).dkind = 2 ∨
        (decode (R.lt t i).reg).dkind = 3 ∨ (decode (R.lt t i).reg).dkind = 6 := by omega
    have hS : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4 ∧ ∃ S : Finset (Fin k),
        S.card = (decode (R.lt t g).reg).gsz ∧
        ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4 := by
      rcases hro with ho1 | hom
      · obtain ⟨hp, hr, htk, -⟩ := TC.st_srun R h o ho1
        rcases htk with htk | hS
        · exfalso; apply hto
          have := hA o (by rw [hp, hip]; exact hpo) (by rw [hihd]; exact hlo)
            (by rcases hr with e | e
                · exact Or.inl e
                · right; right; exact e)
          rw [← htk, this, et]
        · exact hS
      · obtain ⟨ho0, hoh⟩ := h.grp.1 i o him hi4 hi0 hk6' hAt0 hom hpo
        have hagO : (decode (R.lt t o).reg).stage = 4 →
            (decode (R.lt t o).reg).dtgt = (decode (R.lt t i).reg).dtgt := by
          intro ho4
          have hag := h.sync.1 o i hom ho4 him hi4
          simp only [decRec, List.cons.injEq, and_true] at hag
          exact hag.2.2.2.1
        rcases TC.st_run R h o hom ho0 (h34 o hom) with ⟨ho4, -, hAo, -⟩ |
          ⟨hro', hpo', -, -, hst', hs3, hs4, hfr⟩
        · exfalso
          have := hAo o rfl (by rw [hoh]; exact hlo) (Or.inr hom)
          exact hto (this.trans (hagO ho4))
        · have back : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick →
              False := by
            intro htk
            apply hto
            have := hA o (by rw [hpo', hip]; exact hpo) (by rw [hihd]; exact hlo)
              (Or.inr (by unfold IsMember; rw [hro']; exact hom))
            rw [← htk, this, et]
          rcases h34 o hom with ho3 | ho4
          · rcases hst' with h3' | h4'
            · exact absurd (hs3 h3').2 back
            · obtain ⟨-, -, -, -, -, -, htk⟩ := hfr ho3 h4'
              rcases htk with htk | h0l | h2
              · exact absurd htk back
              · exfalso
                have := (h.root o h0l).1
                rcases hom with e | e <;> omega
              · exfalso
                have := h.mode.2.1 i him hi0 (by omega) o hlo
                omega
          · obtain ⟨-, -, -, htk⟩ := hs4 ho4
            rcases htk with htk | ⟨-, S, hS, hSm⟩
            · exact absurd htk back
            · exact ⟨o, hom, ho4, S, hS, hSm⟩
    obtain ⟨g, hg, hg4, S, hS, hSm⟩ := hS
    have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
        (decode (R.lt t g).reg).gsz := by
      rw [(h.count i hdr).2 hAt0]
      exact ((h.group.2.1 g i hg him hg4 hi4).1).symm
    apply noAll
    intro b hb
    have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
    have hb4 := (hSm b hbS).2
    obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b i hb him hb4 hi4
    have hag := h.sync.1 b i hb hb4 him hi4
    simp only [decRec, List.cons.injEq, and_true] at hag
    have hbp := (h.dpos i hdr).1 b hb hb4
    refine ⟨hb4, hbm.trans hi0, fun _ hAb => hto ?_⟩
    have := hAb o (by rw [hbp]; exact hpo) (by rw [hbh]; exact hlo) hro
    exact this.trans hag.2.2.2.1
  -- acknowledged at `t`: `j` executed (now or before) and waits in stage `0`
  by_cases hj1 : (R.lt t j).mem.data.val = 1
  · exfalso
    obtain ⟨-, hr, -, h3⟩ := TC.st_srun R h j hj1
    have hj' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
    obtain ⟨-, -, -, -, hst, -⟩ := h3 (by omega)
    exact hj4 hst
  have hjm : IsMember R t j := by
    have := hne j
    have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
    unfold IsMember; omega
  have hsc : ∀ x ∈ (decode (R.lt t j).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t j
    rw [hkk j] at this
    exact this
  have ev : (viewOf (R.lt t j)).r = decode (R.lt t j).reg := by simp [viewOf]
  have bgz : (decode (R.lt t j).reg).gsz ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bca : (decode (R.lt t j).reg).carry ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bmo : (decode (R.lt t j).reg).mode ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bhd : (decode (R.lt t j).reg).head ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bdG : (decode (R.lt t j).reg).dG ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bdh : (decode (R.lt t j).reg).dhead ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bdm : (decode (R.lt t j).reg).dmode ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have bdc : (decode (R.lt t j).reg).dcarry ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have hstepj : j ∈ R.act t → ∃ out, stepMember (R.G.degree (R.pos t j))
      (sh_revOf (R.G.rev (R.pos t j))) (viewOf (R.lt t j))
      (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out ∧
      decode (R.lt (t + 1) j).reg = finish D k out.reg ∧ (R.lt (t + 1) j).mem.data.val = out.role := by
    intro hact
    obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t j hact (hkk j) (hne j)
    refine ⟨out, ?_, hdec, hrol⟩
    rw [← hout]
    rcases hjm with h' | h'
    · simp only [step, show (viewOf (R.lt t j)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t j)).role = 3 from h']
  by_cases hjD : (decode (R.lt t j).reg).stage = 4
  · -- `j` executes the agreed record in round `t`
    have hj0 : (decode (R.lt t j).reg).mode = 0 := by
      obtain ⟨-, e, -⟩ := h.group.2.1 j i hjm him hjD hi4
      rw [e]; exact hi0
    have hag := h.sync.1 j i hjm hjD him hi4
    simp only [decRec, List.cons.injEq, and_true] at hag
    obtain ⟨-, -, -, -, aG, ah, am, ac⟩ := hag
    by_cases hact : j ∈ R.act t
    swap
    · obtain ⟨-, hl⟩ := R.hidle t j hact
      rw [hl] at hj4; exact absurd hjD hj4
    obtain ⟨out, hstep, hdec, hrol⟩ := hstepj hact
    obtain ⟨eg, ecar, emo, ehd, est, -⟩ := TC.st_fin3 hdec
    rcases TC.st_ex4 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
        (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j))
        (by simp [viewOf, hjD]) (by simp [viewOf, hj0]) with hx | hx
    swap
    · exfalso; rw [hstep] at hx; apply hj4; rw [est, hx]; omega
    rw [hstep] at hx
    have hy := TC.st_exf (viewOf (R.lt t j))
    rw [← hx, ev] at hy
    have hj1' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
    rcases hy with hy | hy | ⟨hy0, hk1, hyg, hym, hyh, hyc⟩ | ⟨hy0, hyg, hym, hyh, hyc⟩
    · exfalso; apply hj4; rw [est, hy, hjD]; omega
    · exfalso; rw [hrol, hy] at hj1'; omega
    · obtain ⟨-, hsG, hsM, hsH, hsC⟩ := h.shape.2.2.2.1 j hjm hjD hk1
      exact ⟨by omega, by omega, by omega, fun _ => by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, fun _ => by omega, by omega⟩
  -- `j` executed before `t` (S4 at `t`) and keeps its register
  obtain ⟨hj0s, hjG, hjM, hjH, hjC⟩ := h.dsync.2 i hdr hAt j hjm hjD
  suffices hk : decode (R.lt (t + 1) j).reg = decode (R.lt t j).reg by
    rw [hk]
    exact ⟨hj0s, hjG.trans eG.symm, hjM.trans em.symm, fun hm0 => (hjH hm0).trans eh.symm,
      hjC.trans ec.symm⟩
  by_cases hact : j ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t j hact
    rw [hl]
  obtain ⟨out, hstep, hdec, -⟩ := hstepj hact
  obtain ⟨-, -, -, -, est, -⟩ := TC.st_fin3 hdec
  rcases TC.st_st0 (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
      (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) (by simp [viewOf, hj0s])
    with hx | hx | ⟨hm0, w, hw, hwl, -, hcnt⟩
  · rw [hdec, ← hstep, hx]
    exact TC.tk_fin_self (hkk j) hsc
  · exfalso; rw [hstep] at hx; apply hj4; rw [est, hx]; omega
  exfalso
  rw [ev] at hcnt hm0 hwl
  rw [TC.st_filter2, TC.st_cnt_ms R t j _ (by
      simp only [Bool.and_eq_true]
      exact ⟨(TC.isMem_viewOf _).mpr hjm, by simp [viewOf, hj0s]⟩)] at hcnt
  have hsub : (Finset.univ.filter (fun b => R.pos t b = R.pos t j ∧
      (isMem (viewOf (R.lt t b)) && [0, 1].contains (viewOf (R.lt t b)).r.stage) = true)) ⊆
      Finset.univ.filter (fun b => IsMember R t b ∧ (decode (R.lt t b).reg).stage ≠ 4) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hb ⊢
    refine ⟨(TC.isMem_viewOf _).mp hb.2.1, ?_⟩
    have h2 := hb.2.2
    simp [viewOf] at h2
    omega
  have hle := Finset.card_le_card hsub
  have hsum := (h.count i hdr).1 hAt
  by_cases hdn : (decode (R.lt t i).reg).dnew = R.lab i + 1
  swap
  · have hiA : i ∈ Finset.univ.filter (fun j => IsMember R t j ∧
        (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dnew ≠ R.lab j + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨him, hi4, hdn⟩
    have := Finset.card_pos.mpr ⟨i, hiA⟩
    omega
  -- the designated agent is the owner `j` waits for; it stands at its own (unvisited) target
  have hk2 : (decode (R.lt t i).reg).dkind = 2 := by
    rcases h.basic.2.2.1 i him hi4 hdn with e | e | e <;> omega
  obtain ⟨a, hla, hna, hpos⟩ := h.mode.2.2.1 i him hi0 hi4 (Or.inl hk2)
  have hai : a = i := R.hlab (by have := hna hk2; omega)
  rw [hai] at hla hpos
  have hhome : home i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport := by
    rcases hpos with ⟨-, e⟩ | ⟨-, -, e, -⟩
    · exact e
    · omega
  have hwa : ∃ c, R.pos t c = R.pos t j ∧ w = viewOf (R.lt t c) := by
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨j, rfl, rfl⟩
    · obtain ⟨c, -, hpc, rfl⟩ := TC.tk_os_mem R t j w hw'
      exact ⟨c, hpc, rfl⟩
  obtain ⟨c, hpc, rfl⟩ := hwa
  have hlc : R.lab c = (decode (R.lt t i).reg).dhead := by
    have e1 : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
    rw [← e1, hwl]; exact hjH hm0
  have hci : c = i := R.hlab (hlc.trans hla.symm)
  rw [hci] at hpc
  obtain ⟨hpj, -⟩ := (h.dpos i hdr).2 hAt j hjm hjD
  rw [if_neg (by omega)] at hpj
  have hhi : home i = R.pos t i := by rw [hhome, ← hpj, hpc]
  obtain ⟨o2, hlo2, hto2, hho2⟩ := h.mode.1 i him hi0
  have hbase : TC.baseOf R t i = R.pos t i := by
    unfold TC.baseOf; rw [if_neg (by omega)]
  have hdes : TC.DesigF R t i := ⟨him, hi4, hk2, hdn⟩
  have hoi : o2 = i := h.homes.1 o2 i hto2 (Or.inr (Or.inr hdes)) (by rw [hho2, hbase, hhi])
  rw [hoi] at hlo2
  obtain ⟨hpar, -⟩ := h.recd.1 i hdes
  obtain ⟨a', ha', hda⟩ := h.disc.2 i (Or.inr (Or.inr hdes)) (by omega)
  have : a' = i := R.hlab (by omega)
  rw [this] at hda
  exact lt_irrefl _ hda

set_option maxHeartbeats 2000000 in
/-- **`StopOk` after one round** (fourth extension, ruling of 14 Dec 23:43): from the certificate
at round `t` (after the start phase), the clause holds at `t + 1`. -/
theorem TC.stop_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.StopOk R (t + 1) := by
  classical
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  intro j hj hj4 hj0 hj6
  have hjm : IsMember R t j := by
    by_cases hr1 : (R.lt t j).mem.data.val = 1
    · exfalso
      obtain ⟨-, hr, -, h3⟩ := TC.st_srun R h j hr1
      have hj' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
      rcases hr with hr | hr
      · omega
      · obtain ⟨-, -, -, -, -, -, -, hk⟩ := h3 hr
        omega
    · have := hne j
      have hlt : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
      unfold IsMember; omega
  have hj0t : (decode (R.lt t j).reg).mode = 0 := by
    rcases TC.mh_run R h j hj with ⟨e, -, -⟩ | ⟨hr1, -⟩ | ⟨-, -, -, hmo, -⟩ |
      ⟨-, -, -, -, hs4, -⟩ | ⟨-, -, -, -, hs0, -⟩
    · rw [← e]; exact hj0
    · exfalso; rcases hjm with e | e <;> omega
    · rw [← hmo]; exact hj0
    · exact absurd hj4 hs4
    · exfalso; omega
  have hjs : (decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4 := by
    by_contra hc
    push_neg at hc
    by_cases hact : j ∈ R.act t
    · obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t j hact (hkk j) (hne j)
      have hstep : stepMember (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
          (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) = out := by
        rw [← hout]
        rcases hjm with h' | h'
        · simp only [step, show (viewOf (R.lt t j)).role = 2 from h']
        · simp only [step, show (viewOf (R.lt t j)).role = 3 from h']
      have hn4 := TC.st_src (R.G.degree (R.pos t j)) (sh_revOf (R.G.rev (R.pos t j)))
        (viewOf (R.lt t j)) (sh_osOf (coLights (R.pos t) (R.lt t) j)) hj0t hc.1 hc.2
      rw [hstep] at hn4
      obtain ⟨-, -, -, -, -, -, e_stage, -, -, -⟩ := TC.tk_fin hdec
      rw [e_stage] at hj4
      omega
    · obtain ⟨-, hl⟩ := R.hidle t j hact
      rw [hl] at hj4
      exact hc.2 hj4
  rcases TC.st_run R h j hjm hj0t hjs with ⟨-, -, -, hex⟩ |
    ⟨hjro, hjp, -, hjhd, -, -, hjs4, hjfr⟩
  · exfalso
    rcases hex with e | e
    · have hj' : (R.lt (t + 1) j).mem.data.val = 2 ∨ (R.lt (t + 1) j).mem.data.val = 3 := hj
      omega
    · omega
  have hH1 : ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 ∧
      (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head := by
    rcases hjs with hj3 | hj4t
    · obtain ⟨a, -, -, -, ⟨S, hS, hSm⟩, -, -⟩ := hjfr hj3 hj4
      have viaCount : (Finset.univ.filter (fun b => IsMember R t b)).card =
          (decode (R.lt t j).reg).gsz →
          (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage ≠ 4 →
            (decode (R.lt t b).reg).mode = 0 ∧
            (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head) →
          (∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 →
            (decode (R.lt t b).reg).mode = 0 ∧
            (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head) →
          ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
            (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 ∧
            (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head := by
        intro hc hn hd b hb
        have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
        have hs34 := (hSm b hbS).2.2
        refine ⟨hs34, ?_⟩
        by_cases hb4 : (decode (R.lt t b).reg).stage = 4
        · exact hd b hb hb4
        · exact hn b hb hb4
      have nonDec : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage ≠ 4 →
          (decode (R.lt t b).reg).mode = 0 ∧
          (decode (R.lt t b).reg).head = (decode (R.lt t j).reg).head := by
        intro b hb hb4
        obtain ⟨-, hmo, hhd, -⟩ := h.group.1 b j hb hjm hb4 (by omega)
        exact ⟨hmo.trans hj0t, hhd (hmo.trans hj0t)⟩
      by_cases hD : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4
      · obtain ⟨g, hg, hg4⟩ := hD
        by_cases hg0 : (decode (R.lt t g).reg).mode = 0
        · rcases (h.deck g hg hg4).1 hg0 with hk | hk | hk | hk
          rotate_left 3
          · intro b hb
            obtain ⟨hs, hmo, hhd, -⟩ := h.stop g hg hg4 hg0 hk b hb
            obtain ⟨-, -, hjh, -⟩ := h.stop g hg hg4 hg0 hk j hjm
            exact ⟨hs, hmo, hhd.trans hjh.symm⟩
          all_goals
            have hk6 : (decode (R.lt t g).reg).dkind ≠ 6 := by omega
            rcases h.group.2.2.1 g j hg hjm hg4 (by omega) hk6 with
              ⟨hgs, hgm, hgh, -⟩ | ⟨hj0', -⟩
            · have hc := TC.st_count R h j hjm (by omega) (by omega) g hg hg4 hg0
              refine viaCount (by rw [hc, hgs]) nonDec (fun b hb hb4 => ?_)
              obtain ⟨-, hbm, hbh, -⟩ := h.group.2.1 b g hb hg hb4 hg4
              exact ⟨hbm.trans hg0, hbh.trans hgh.symm⟩
            · exfalso; omega
        · exfalso
          have hk := (h.deck g hg hg4).2.1 hg0
          rcases (h.retg g hg hg4 hg0 hk).2.1 j hjm (by omega) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      · push_neg at hD
        have hc := h.group.2.2.2 (fun b hb => hD b hb) j hjm
        exact viaCount hc nonDec (fun b hb hb4 => absurd hb4 (hD b hb))
    · have hk6 : (decode (R.lt t j).reg).dkind = 6 := by
        obtain ⟨-, e, -, -⟩ := hjs4 hj4t
        rw [← e]; exact hj6
      intro b hb
      obtain ⟨hs, hmo, hhd, -⟩ := h.stop j hjm hj4t hj0t hk6 b hb
      exact ⟨hs, hmo, hhd⟩
  have hH3 : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).dkind ≠ 6 → ¬ TC.Acked R t g := by
    intro g hg hg4 hk6 hA
    obtain ⟨-, hg0, -⟩ := hH1 g hg
    have hk : (decode (R.lt t g).reg).dkind = 1 ∨ (decode (R.lt t g).reg).dkind = 2 ∨
        (decode (R.lt t g).reg).dkind = 3 := by
      rcases (h.deck g hg hg4).1 hg0 with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd e hk6
    have hdr : TC.DfsRec R t g := ⟨hg, hg4, hg0, hk⟩
    rcases hjs with hj3 | hj4t
    · have := (h.dsync.2 g hdr hA j hjm (by omega)).1
      omega
    · have hag := h.sync.1 g j hg hg4 hjm hj4t
      simp only [decRec, List.cons.injEq] at hag
      have e6 : (decode (R.lt t j).reg).dkind = 6 := by
        obtain ⟨-, e, -, -⟩ := hjs4 hj4t
        rw [← e]; exact hj6
      exact hk6 (hag.1.trans e6)
  have hH1' : ∀ b, IsMember R t b → ((decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4) ∧ (decode (R.lt t b).reg).mode = 0 :=
    fun b hb => ⟨(hH1 b hb).1, (hH1 b hb).2.1⟩
  have notAck : ∀ x, IsMember R t x → (decode (R.lt t x).reg).stage = 3 →
      ¬ TC.Acked R (t + 1) j := by
    intro x hx hx3 hA
    rcases hjs with hj3 | hj4t
    · obtain ⟨a, hpa, hla, ha, -, hdt, -⟩ := hjfr hj3 hj4
      obtain ⟨hpa', hra, hta⟩ := TC.st_tick R h j hjm hj3 hH1' hH3 a hla ha
      have := hA a (by rw [hpa', hjp, hpa]) (by rw [hjhd, hla]) hra
      rw [hta, hdt] at this
      omega
    · have hnA : ¬ TC.Acked R t j := fun hA' => by
        have e6 : (decode (R.lt t j).reg).dkind = 6 := by
          obtain ⟨-, e, -, -⟩ := hjs4 hj4t
          rw [← e]; exact hj6
        have := (h.stop j hjm hj4t hj0t e6 x hx).2.2.2 hA'
        omega
      unfold TC.Acked at hnA
      push_neg at hnA
      obtain ⟨a, hpa, hla, ha, htk⟩ := hnA
      have hla' : R.lab a = (decode (R.lt t x).reg).head := by
        rw [hla, (hH1 x hx).2.2]
      obtain ⟨hpa', hra, hta⟩ := TC.st_tick R h x hx hx3 hH1' hH3 a hla' ha
      obtain ⟨-, -, hdt, -⟩ := hjs4 hj4t
      have := hA a (by rw [hpa', hjp, hpa]) (by rw [hjhd, hla]) hra
      rw [hta, hdt] at this
      exact htk this
  intro i hi
  by_cases hi1 : (R.lt t i).mem.data.val = 1
  · obtain ⟨-, hr, -, h3⟩ := TC.st_srun R h i hi1
    have hi' : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := hi
    have hr3 : (R.lt (t + 1) i).mem.data.val = 3 := by omega
    obtain ⟨g, hg, -, hgh, hst, hmo, hhd, -⟩ := h3 hr3
    have hhg := (hH1 g hg).2.2
    refine ⟨Or.inr hst, hmo, ?_, fun _ => hst⟩
    rw [hhd, hjhd, ← hgh, hhg]
  have him : IsMember R t i := by
    have := hne i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember; omega
  obtain ⟨his, hi0, hih⟩ := hH1 i him
  rcases TC.st_run R h i him hi0 his with ⟨h4, hk6, hA, -⟩ |
    ⟨-, -, himo, hihd, hist, his3, -, -⟩
  · exact absurd hA (hH3 i him h4 hk6)
  refine ⟨hist, by rw [himo]; exact hi0, by rw [hihd, hjhd, hih], fun hA => ?_⟩
  rcases hist with h3 | h4
  · exact absurd hA (notAck i him (his3 h3).1)
  · exact h4

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
