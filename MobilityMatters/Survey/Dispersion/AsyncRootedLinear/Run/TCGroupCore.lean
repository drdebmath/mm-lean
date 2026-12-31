module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCSyncSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRetGrpSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCDfsPosSucc
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeAck

@[expose] public section

/-!
# Runs of `rootedRule`: `GroupOk` and `DecCountOk` after one round (#3745 piece)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`. Piece of hub task 3745 (`Run/TCGroupSucc.lean`,
part of the round preservation `TC.cert_succ` of the 32-clause certificate `TC.Cert`,
`Run/TraversalCertificateDefs.lean`, fifth extension ruling of 15 Dec 05:45 on #3722).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `GroupOk` holds at round `t + 1` | `TC.group_succ_core` | PROVED (via `TC.gc_group`; used by `TC.group_succ` in `Run/TCGroupSucc.lean`) |
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `DecCountOk` holds at round `t + 1` | `TC.count_succ_core` | PROVED (via `TC.gc_count`, using clause 32 `TC.HelperDepOk`; used by `TC.count_succ` in `Run/TCGroupSucc.lean`) |

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.

Proof: one round of each agent (`TC.gc_run`, `TC.gc_srun`); for `DecCountOk`, a fresh decision keeps
the group, an acknowledged record keeps the non-designated members, and in the round of the
acknowledgement the owner vacates exactly on the recorded `vac` (`TC.gc_sown`; a helper owner has
`dep = 1`), the designee exists (`TC.gc_des`), and `dG` is `decideDfs` arithmetic (`TC.gc_dd1/2/3`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem TC.gc_setS (r : Reg) (i q : ℕ) :
    (setS r i q).gsz = r.gsz ∧ (setS r i q).mode = r.mode ∧ (setS r i q).head = r.head ∧
    (setS r i q).carry = r.carry ∧ (setS r i q).stage = r.stage := by
  unfold setS; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem TC.gc_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    (walk deg revN me os).role = me.role ∧
    (walk deg revN me os).reg.gsz = me.r.gsz ∧ (walk deg revN me os).reg.mode = me.r.mode ∧
    (walk deg revN me os).reg.head = me.r.head ∧ (walk deg revN me os).reg.carry = me.r.carry ∧
    ((walk deg revN me os).reg.stage = 2 ∨ (walk deg revN me os).reg.stage = 3) := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, TC.gc_setS, hst]

theorem TC.gc_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.gsz = o.r.gsz ∧
      (decideDfs deg revN o ms G).oreg.carry = o.r.carry := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-- A quiet step: role, group fields and stage class kept. -/
def TC.GcQ (me : View) (os : List View) (out : Out) : Prop :=
  out.role = me.role ∧ out.reg.gsz = me.r.gsz ∧ out.reg.mode = me.r.mode ∧
  out.reg.head = me.r.head ∧ out.reg.carry = me.r.carry ∧
  (out.reg.stage = 4 ↔ me.r.stage = 4) ∧ (me.r.stage = 4 → decRec out.reg = decRec me.r) ∧
  (out.move = none ∨ (me.r.mode = 0 ∧ (me.r.stage = 1 ∨ me.r.stage = 2) ∧
    (me.r.stage = 1 →
      (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)).isEmpty = true))) ∧
  (me.r.stage = 0 → out.reg.stage = 0 ∨ (out.reg.stage = 1 ∧ me.r.mode = 0 ∧
    (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true) ∧
    (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length = me.r.gsz)) ∧
  (me.r.stage ≠ 0 → me.r.stage ≠ 4 → out.reg.stage ≠ 0 ∧ out.reg.stage ≠ 4)

/-- **The shapes of one step of a member, for the group fields.** -/
def TC.GcM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  TC.GcQ me os out ∨
  (me.r.stage = 4 ∧ me.r.dkind ≠ 6 ∧
    (me.r.mode = 0 → (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧
        o.r.tick = me.r.dtgt) ∨
      (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true))) ∧
    (me.r.mode ≠ 0 →
      (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)).isEmpty = true) ∧
    ((me.r.dkind = 1 ∧ out.role = me.role ∧ out.move = none ∧ out.reg.stage = 0 ∧
        out.reg.gsz = me.r.gsz ∧ out.reg.mode = me.r.mode ∧ out.reg.head = me.r.head ∧
        out.reg.carry = me.r.carry) ∨
      (me.r.dkind ≠ 1 ∧ me.r.dnew = me.lab + 1 ∧ out.role = 1 ∧ out.move = some me.r.dport) ∨
      (me.r.dkind ≠ 1 ∧ me.r.dnew ≠ me.lab + 1 ∧ out.role = me.role ∧ out.move = some me.r.dport ∧
        out.reg.stage = 0 ∧ out.reg.gsz = me.r.dG ∧ out.reg.mode = me.r.dmode ∧
        out.reg.head = me.r.dhead ∧ out.reg.carry = me.r.dcarry))) ∨
  (me.r.stage = 3 ∧ me.r.mode = 0 ∧ out.role = me.role ∧ out.move = none ∧ out.reg.stage = 4 ∧
    out.reg.gsz = me.r.gsz ∧ out.reg.mode = me.r.mode ∧ out.reg.head = me.r.head ∧
    out.reg.carry = me.r.carry ∧ ∃ o ∈ me :: os, o.lab = me.r.head ∧
      (o.role == 1 || isMem o) = true ∧
      (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length = me.r.gsz ∧
      decRec out.reg =
        decRec (withDec me.r (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz))) ∨
  (me.r.stage = 0 ∧ me.r.mode ≠ 0 ∧ out.role = me.role ∧ out.move = none ∧
    ∃ o ∈ me :: os, o.role = 1 ∧
      (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length = me.r.gsz ∧
      out.reg = withDec me.r (decideRet o ((me :: os).filter isMem) me.r.mode me.r.carry me.r.gsz))

theorem TC.gc_keep (me : View) (os : List View) : TC.GcQ me os ⟨me.role, me.r, none⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl, fun _ => rfl, Or.inl rfl, fun _ => Or.inl ‹_›,
    fun h0 h4 => ⟨h0, h4⟩⟩

theorem TC.gc_quiet (me : View) (os : List View) (out : Out) (hro : out.role = me.role)
    (hg : out.reg.gsz = me.r.gsz) (hm : out.reg.mode = me.r.mode) (hh : out.reg.head = me.r.head)
    (hc : out.reg.carry = me.r.carry) (hs4 : out.reg.stage ≠ 4) (hm4 : me.r.stage ≠ 4)
    (hmv : out.move = none ∨ (me.r.mode = 0 ∧ (me.r.stage = 1 ∨ me.r.stage = 2) ∧
      (me.r.stage = 1 →
        (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)).isEmpty = true)))
    (h0 : me.r.stage = 0 → out.reg.stage = 0 ∨ (out.reg.stage = 1 ∧ me.r.mode = 0 ∧
      (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true) ∧
      (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length = me.r.gsz))
    (hn : me.r.stage ≠ 0 → out.reg.stage ≠ 0) : TC.GcQ me os out :=
  ⟨hro, hg, hm, hh, hc, ⟨fun h => absurd h hs4, fun h => absurd h hm4⟩, fun h => absurd h hm4, hmv,
    h0, fun h0' _ => ⟨hn h0', hs4⟩⟩

theorem TC.gc_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hown : me.r.mode = 0 → (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧
        o.r.tick = me.r.dtgt) ∨
      (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true)))
    (hret : me.r.mode ≠ 0 →
      (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)).isEmpty = true) :
    TC.GcM deg revN me os (execute me) := by
  unfold execute
  simp only []
  split_ifs with h1 h6 hd
  · simp only [beq_iff_eq] at h1
    exact Or.inr (Or.inl ⟨hs, by omega, hown, hret, Or.inl ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  · exact Or.inl (TC.gc_keep me os)
  · simp only [beq_iff_eq] at h1 h6 hd
    exact Or.inr (Or.inl ⟨hs, h6, hown, hret, Or.inr (Or.inl ⟨h1, by omega, rfl, rfl⟩)⟩)
  · simp only [beq_iff_eq] at h1 h6 hd
    exact Or.inr (Or.inl ⟨hs, h6, hown, hret,
      Or.inr (Or.inr ⟨h1, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)

theorem TC.gc_ack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (ms : List View) (G : ℕ)
    (hs : me.r.stage = 4) :
    TC.GcQ me os ⟨me.role, (decideDfs deg revN me ms G).oreg, none⟩ := by
  have hst := TC.bs_decideDfs_oreg_stage deg revN me ms G
  have hg := TC.gc_oreg deg revN me ms G
  refine ⟨rfl, hg.1, TC.mh_oreg_mode _ _ _ _ _, TC.mh_oreg_head _ _ _ _ _, hg.2,
    ⟨fun _ => hs, fun _ => hst.trans hs⟩, fun _ => sh_decRec_oreg _ _ _ _ _, Or.inl rfl,
    fun h => by omega, fun h => by omega⟩

theorem TC.gc_q_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (h2 : me.r.stage = 2)
    (h0 : me.r.mode = 0) : TC.GcQ me os (walk deg revN me os) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := TC.gc_walk deg revN me os h2
  refine TC.gc_quiet me os _ f1 f2 f3 f4 f5 (by omega) (by omega) ?_ (fun h => by omega)
    (fun _ => by omega)
  by_cases hmv : (walk deg revN me os).move = none
  · exact Or.inl hmv
  · exact Or.inr ⟨h0, Or.inr h2, fun h => by omega⟩

set_option maxHeartbeats 4000000 in
/-- Every step of a member has one of the shapes `TC.GcM`. -/
theorem TC.gc_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hw : me.r.mode ≠ 0 → me.r.stage = 0 ∨ me.r.stage = 4) :
    TC.GcM deg revN me os (stepMember deg revN me os) := by
  by_cases h0 : me.r.mode = 0
  · by_cases h2 : me.r.stage = 2
    · simp only [stepMember, h2, beq_self_eq_true, ite_true]
      exact Or.inl (TC.gc_q_walk deg revN me os h2 h0)
    rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact Or.inl (TC.gc_keep me os)
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | exact Or.inl (TC.gc_keep me os)
        | exact TC.gc_exec _ _ _ _ hS (fun _ => Or.inl (TC.mh_own_some ‹_› ‹_›)) (fun h => absurd h0 h)
        | exact TC.gc_exec _ _ _ _ hS (fun _ => Or.inr (TC.mh_find_none ‹_›)) (fun h => absurd h0 h)
        | exact Or.inl (TC.gc_ack _ _ _ _ _ _ hS)
        | exact Or.inr (Or.inr (Or.inl ⟨hS, h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _,
            (TC.mh_find_some ‹_›).1, (TC.mh_find_some ‹_›).2.1, (TC.mh_find_some ‹_›).2.2,
            beq_iff_eq.mp ‹_›, rfl⟩))
        | exact Or.inl (TC.gc_quiet me os _ rfl rfl rfl rfl rfl (by simp) (by omega) (Or.inl rfl)
            (fun _ => Or.inr ⟨rfl, h0, ⟨_, (TC.mh_find_some ‹_›).1, (TC.mh_find_some ‹_›).2.1,
              (TC.mh_find_some ‹_›).2.2⟩, beq_iff_eq.mp ‹_›⟩) (fun h => absurd hS h))
        | exact Or.inl (TC.gc_quiet me os _ rfl rfl (by first | rfl | exact h0.symm) rfl rfl
            (by simp) (by omega) (Or.inl rfl) (fun h => by omega) (fun _ => by simp))
        | exact Or.inl (TC.gc_quiet me os _ rfl (by simp [push, TC.gc_setS])
            (by simp [push, TC.gc_setS]) (by simp [push, TC.gc_setS]) (by simp [push, TC.gc_setS])
            (by simp) (by omega) (Or.inr ⟨h0, Or.inl hS, fun _ => ‹_›⟩) (fun h => by omega)
            (fun _ => by simp))
  · by_cases h2 : me.r.stage = 2
    · exfalso; have := hw h0; omega
    simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl (TC.gc_keep me os)
    · rename_i o hfo
      have hom := List.mem_filter.mp (List.mem_of_find?_eq_some hfo)
      split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl (TC.gc_keep me os)
        | exact TC.gc_exec _ _ _ _ ‹_› (fun h => absurd h h0) (fun _ => ‹_›)
        | exact Or.inr (Or.inr (Or.inr ⟨‹_›, h0, rfl, rfl, o, hom.1, beq_iff_eq.mp hom.2, ‹_›,
            rfl⟩))


/-- **The shapes of one step of a settled agent**: it stays settled, or it vacates and joins the
group at its node as a helper in stage `DEC`. -/
def TC.GcS (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  out.move = none ∧ (out.role = 1 ∨
    (out.role = 3 ∧ out.reg.stage = 4 ∧ out.reg.mode = 0 ∧ out.reg.head = me.lab ∧
      out.reg.carry = me.r.carry ∧ ∃ g0 ∈ os, isMem g0 = true ∧ g0.r.mode = 0 ∧
      g0.r.head = me.lab ∧ g0.r.stage = 4 ∧ out.reg.gsz = g0.r.gsz ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧ me.r.tick ≠ g0.r.dtgt ∧
      decRec out.reg = decRec (withDec me.r (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz))))

theorem TC.gc_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.GcS deg revN me os (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · exact ⟨rfl, Or.inl rfl⟩
  · rename_i g0 hg0
    have hm := List.mem_filter.mp (List.mem_of_mem_head? hg0)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    split_ifs with hc hv
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, (TC.gc_oreg _ _ _ _ _).2, g0, hm.1, hm.2.1.1,
        hm.2.1.2, hm.2.2, hc.2, rfl, hc.1.1, hc.1.2, rfl⟩⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩

/-! ## The run -/

theorem TC.gc_fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.gsz = min r.gsz (k + D + 8) ∧ r'.mode = min r.mode (k + D + 8) ∧
    r'.head = min r.head (k + D + 8) ∧ r'.carry = min r.carry (k + D + 8) ∧
    r'.stage = min r.stage (k + D + 8) ∧
    decRec r' = (decRec r).map (fun x => min x (k + D + 8)) := by
  subst h; cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList, decRec]

theorem TC.gc_local_coe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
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

open Classical in
/-- Counting the members at a node in some stages. -/
theorem TC.gc_cnt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (q : ℕ → Bool) (hi : IsMember R t i) (hq : q (decode (R.lt t i).reg).stage = true) :
    (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => q v.r.stage)).length =
    (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
      q (decode (R.lt t j).reg).stage = true)).card := by
  rw [List.filter_filter, ← Multiset.coe_card,
    TC.gc_local_coe R t i _ (by simp only [Bool.and_eq_true]; exact ⟨hq, (TC.isMem_viewOf _).mpr hi⟩),
    Multiset.card_map, Finset.card_val]
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [Bool.and_eq_true, TC.isMem_viewOf]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩

theorem TC.gc_empty {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (q : ℕ → Bool)
    (hE : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => q v.r.stage)).isEmpty = true) :
    ∀ j, IsMember R t j → R.pos t j = R.pos t i → q (decode (R.lt t j).reg).stage = false := by
  intro j hj hp
  by_contra hc
  have hmem : viewOf (R.lt t j) ∈ (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
      isMem).filter (fun v => q v.r.stage)) := by
    rw [List.mem_filter, List.mem_filter]
    refine ⟨⟨?_, (TC.isMem_viewOf _).mpr hj⟩, ?_⟩
    swap
    · simp only [Bool.not_eq_false] at hc; exact hc
    by_cases hji : j = i
    · subst hji; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (TC.mh_mem_os R t hji hp)
  rw [List.isEmpty_iff] at hE
  rw [hE] at hmem
  simp at hmem


open Classical in
/-- **One round of a member** (`TC.GcM` read on the lights). -/
def TC.GcR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) : Prop :=
  ((R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧
    (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧ (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧ (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).carry ∧
    ((decode (R.lt (t + 1) i).reg).stage = 4 ↔ (decode (R.lt t i).reg).stage = 4) ∧ ((decode (R.lt t i).reg).stage = 4 → decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t i).reg)) ∧
    (R.pos (t + 1) i = R.pos t i ∨ ((decode (R.lt t i).reg).mode = 0 ∧ ((decode (R.lt t i).reg).stage = 1 ∨ (decode (R.lt t i).reg).stage = 2) ∧
      ((decode (R.lt t i).reg).stage = 1 → ∀ j, IsMember R t j → R.pos t j = R.pos t i → (decode (R.lt t j).reg).stage ≠ 0))) ∧
    ((decode (R.lt t i).reg).stage = 0 → (decode (R.lt (t + 1) i).reg).stage = 0 ∨ ((decode (R.lt (t + 1) i).reg).stage = 1 ∧ (decode (R.lt t i).reg).mode = 0 ∧
      (∃ a, R.pos t a = R.pos t i ∧ R.lab a = (decode (R.lt t i).reg).head ∧ ((R.lt t a).mem.data.val = 1 ∨ IsMember R t a)) ∧
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
        ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 1))).card = (decode (R.lt t i).reg).gsz)) ∧
    ((decode (R.lt t i).reg).stage ≠ 0 → (decode (R.lt t i).reg).stage ≠ 4 → (decode (R.lt (t + 1) i).reg).stage ≠ 0 ∧ (decode (R.lt (t + 1) i).reg).stage ≠ 4)) ∨
  ((decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 6 ∧ ((decode (R.lt t i).reg).mode = 0 → TC.Acked R t i) ∧
    ((decode (R.lt t i).reg).mode ≠ 0 → ∀ j, IsMember R t j → R.pos t j = R.pos t i → (decode (R.lt t j).reg).stage ≠ 0) ∧
    (((decode (R.lt t i).reg).dkind = 1 ∧ (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
        R.pos (t + 1) i = R.pos t i ∧ (decode (R.lt (t + 1) i).reg).stage = 0 ∧ (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧ (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
        (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧ (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).carry) ∨
      ((decode (R.lt t i).reg).dkind ≠ 1 ∧ (decode (R.lt t i).reg).dnew = R.lab i + 1 ∧ (R.lt (t + 1) i).mem.data.val = 1 ∧
        R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport) ∨
      ((decode (R.lt t i).reg).dkind ≠ 1 ∧ (decode (R.lt t i).reg).dnew ≠ R.lab i + 1 ∧ (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
        R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport ∧ (decode (R.lt (t + 1) i).reg).stage = 0 ∧ (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).dG ∧
        (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).dmode ∧ (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).dhead ∧ (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).dcarry))) ∨
  ((decode (R.lt t i).reg).stage = 3 ∧ (decode (R.lt t i).reg).mode = 0 ∧ (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
    R.pos (t + 1) i = R.pos t i ∧ (decode (R.lt (t + 1) i).reg).stage = 4 ∧ (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧ (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧ (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).carry ∧ ∃ a, R.pos t a = R.pos t i ∧ R.lab a = (decode (R.lt t i).reg).head ∧
      ((R.lt t a).mem.data.val = 1 ∨ IsMember R t a) ∧
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
        ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4))).card = (decode (R.lt t i).reg).gsz ∧
      decRec (decode (R.lt (t + 1) i).reg) = (decRec (withDec (decode (R.lt t i).reg) (decideDfs (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t a)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz))).map
          (fun x => min x (k + D + 8))) ∨
  ((decode (R.lt t i).reg).stage = 0 ∧ (decode (R.lt t i).reg).mode ≠ 0 ∧ (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
    R.pos (t + 1) i = R.pos t i ∧ (decode (R.lt (t + 1) i).reg).stage = 4 ∧ (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t i).reg).gsz ∧ (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
    (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧ (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).carry ∧ ∃ a, R.pos t a = R.pos t i ∧
      (R.lt t a).mem.data.val = 1 ∧
      (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
        ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4))).card = (decode (R.lt t i).reg).gsz ∧
      decRec (decode (R.lt (t + 1) i).reg) = (decRec (withDec (decode (R.lt t i).reg)
        (decideRet (viewOf (R.lt t a)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
        (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8)))

open Classical in
theorem TC.gc_cnt2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (a b : ℕ) (hi : IsMember R t i)
    (hq : (decode (R.lt t i).reg).stage = a ∨ (decode (R.lt t i).reg).stage = b) :
    (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [a, b].contains v.r.stage)).length =
    (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧ IsMember R t j ∧
      ((decode (R.lt t j).reg).stage = a ∨ (decode (R.lt t j).reg).stage = b))).card := by
  refine (TC.gc_cnt R t i (fun s => [a, b].contains s) hi (by simpa using hq)).trans ?_
  exact congrArg Finset.card (Finset.filter_congr (fun j _ => by simp))

theorem TC.gc_bounds (r : Reg) (B : ℕ) (h : ∀ x ∈ r.toList, x ≤ B) :
    r.gsz ≤ B ∧ r.mode ≤ B ∧ r.head ≤ B ∧ r.carry ≤ B ∧ r.dG ≤ B ∧ r.dmode ≤ B ∧ r.dhead ≤ B ∧
      r.dcarry ≤ B :=
  ⟨h _ (by simp [Reg.toList]), h _ (by simp [Reg.toList]), h _ (by simp [Reg.toList]),
    h _ (by simp [Reg.toList]), h _ (by simp [Reg.toList]), h _ (by simp [Reg.toList]),
    h _ (by simp [Reg.toList]), h _ (by simp [Reg.toList])⟩

theorem TC.gc_withDec (r : Reg) (d : Dec) :
    (withDec r d).gsz = r.gsz ∧ (withDec r d).mode = r.mode ∧ (withDec r d).head = r.head ∧
      (withDec r d).carry = r.carry ∧ (withDec r d).stage = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem TC.gc_min {x c B : ℕ} (hc : c < B) : min x B = c ↔ x = c := by omega

theorem TC.gc_not0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (hE : (((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter isMem).filter
      (fun v => [0].contains v.r.stage)).isEmpty = true) :
    ∀ j, IsMember R t j → R.pos t j = R.pos t i → (decode (R.lt t j).reg).stage ≠ 0 := by
  intro j hj hp
  have := TC.gc_empty R t i (fun s => [0].contains s) hE j hj hp
  simpa using this

set_option maxHeartbeats 20000000 in
open Classical in
/-- **One round of a member**, along the run. -/
theorem TC.gc_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm : IsMember R t i) : TC.GcR R t i := by
  have hB : ∀ c, c < 8 → c < k + D + 8 := fun c hc => Nat.lt_of_lt_of_le hc (Nat.le_add_left 8 (k + D))
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t i
    rw [hkk i] at this
    exact this
  have hw : (decode (R.lt t i).reg).mode ≠ 0 → (decode (R.lt t i).reg).stage = 0 ∨
      (decode (R.lt t i).reg).stage = 4 := h.shape.2.2.2.2.2.1 i hm
  by_cases hact : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i hact
    left
    rw [hl]
    exact ⟨rfl, rfl, rfl, rfl, rfl, Iff.rfl, fun _ => rfl, Or.inl hp, fun h0 => Or.inl h0,
      fun h0 h4 => ⟨h0, h4⟩⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i hact (hkk i) (hne i)
  have eV : viewOf (R.lt t i) = ⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩ := by
    simp [viewOf, ARun.label_eq R t i]
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hm with h' | h'
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h']
  have hM := TC.gc_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) hw
  rw [hstep] at hM
  obtain ⟨e_gsz, e_mode, e_head, e_carry, e_stage, e_rec⟩ := TC.gc_fin hdec
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := TC.gc_bounds _ _ hsc
  have b_gsz := min_eq_left c1
  have b_mode := min_eq_left c2
  have b_head := min_eq_left c3
  have b_carry := min_eq_left c4
  have b_dG := min_eq_left c5
  have b_dmode := min_eq_left c6
  have b_dhead := min_eq_left c7
  have b_dcarry := min_eq_left c8
  have b_rec : (decRec (decode (R.lt t i).reg)).map (fun x => min x (k + D + 8)) =
      decRec (decode (R.lt t i).reg) :=
    sh_map_min_self _ _ (fun x hx => hsc x (sh_decRec_sub _ x hx))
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
  have roleOf : ∀ a, ((viewOf (R.lt t a)).role == 1 || isMem (viewOf (R.lt t a))) = true →
      ((R.lt t a).mem.data.val = 1 ∨ IsMember R t a) := fun a hop => by
    simp only [Bool.or_eq_true, beq_iff_eq] at hop
    rcases hop with h1 | h1
    · left; exact h1
    · right; exact (TC.isMem_viewOf _).mp h1
  rcases hM with ⟨hro, hg, hmo, hhd, hca, hs4, hrec, hmv, h0s, hns⟩ |
    ⟨h4, hk6, hown, hret, hsub⟩ |
    ⟨hS, h0, hro, hmv, hst, hg, hmo, hhd, hca, o, ho, hol, hop, hlen, hrec⟩ |
    ⟨hS, h0, hro, hmv, o, ho, hor, hlen, hreg⟩
  · left
    have hs4' : out.reg.stage = 4 ↔ (decode (R.lt t i).reg).stage = 4 := hs4
    refine ⟨by rw [hrol, hro]; rfl, by rw [e_gsz, hg]; exact b_gsz, by rw [e_mode, hmo]; exact b_mode,
      by rw [e_head, hhd]; exact b_head, by rw [e_carry, hca]; exact b_carry, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_stage, TC.gc_min (hB 4 (by norm_num))]; exact hs4'
    · intro h4
      rw [e_rec, hrec h4]
      exact b_rec
    · rcases hmv with hn | ⟨h0, h12, he⟩
      · left; rw [hpos, hn]; rfl
      · exact Or.inr ⟨h0, h12, fun h1 => TC.gc_not0 R t i (he h1)⟩
    · intro h0'
      rcases h0s h0' with e | ⟨e1, hmo0, ⟨o, ho, hol, hop⟩, hlen⟩
      · left; rw [e_stage, e]; simp
      · right
        obtain ⟨a, hpa, rfl⟩ := agentOf o ho
        refine ⟨by rw [e_stage, e1]; exact min_eq_left (Nat.le_of_lt (hB 1 (by norm_num))), hmo0, ⟨a, hpa, by rw [← labOf a]; exact hol, roleOf a hop⟩,
          (TC.gc_cnt2 R t i 0 1 hm (Or.inl h0')).symm.trans hlen⟩
    · intro ha hb
      obtain ⟨c, d⟩ := hns ha hb
      have c' : out.reg.stage ≠ 0 := c
      have d' : out.reg.stage ≠ 4 := d
      rw [e_stage]
      exact ⟨fun hx => c' ((TC.gc_min (hB 0 (by norm_num))).mp hx),
        fun hx => d' ((TC.gc_min (hB 4 (by norm_num))).mp hx)⟩
  · right; left
    refine ⟨h4, hk6, fun h0 => ?_, fun h0 => TC.gc_not0 R t i (hret h0), ?_⟩
    · intro o hpo hlo hro'
      have hvo : viewOf (R.lt t o) ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i) := by
        by_cases hoi : o = i
        · subst hoi; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (TC.mh_mem_os R t hoi hpo)
      have hpred : ((viewOf (R.lt t o)).role == 1 || isMem (viewOf (R.lt t o))) = true := by
        rcases hro' with h1 | h1
        · simp [viewOf, h1]
        · simp only [Bool.or_eq_true, beq_iff_eq]; right; exact (TC.isMem_viewOf _).mpr h1
      rcases hown h0 with ⟨w, hw', hwl, -, hwt⟩ | hnone
      · obtain ⟨a, -, rfl⟩ := agentOf w hw'
        have : a = o := R.hlab (by rw [← labOf a, hwl, hlo]; rfl)
        subst this
        exact hwt
      · exact absurd ⟨by rw [labOf]; exact hlo, hpred⟩ (hnone _ hvo)
    · rcases hsub with ⟨hk1, hro, hmv, hst, hg, hmo, hhd, hca⟩ | ⟨hk1, hdn, hro, hmv⟩ |
        ⟨hk1, hdn, hro, hmv, hst, hg, hmo, hhd, hca⟩
      · left
        exact ⟨hk1, by rw [hrol, hro]; rfl, by rw [hpos, hmv]; rfl, by rw [e_stage, hst]; simp,
          by rw [e_gsz, hg]; exact b_gsz, by rw [e_mode, hmo]; exact b_mode,
          by rw [e_head, hhd]; exact b_head, by rw [e_carry, hca]; exact b_carry⟩
      · right; left
        exact ⟨hk1, by rw [← hlabi]; exact hdn, by rw [hrol, hro], by rw [hpos, hmv]; rfl⟩
      · right; right
        exact ⟨hk1, by rw [← hlabi]; exact hdn, by rw [hrol, hro]; rfl, by rw [hpos, hmv]; rfl,
          by rw [e_stage, hst]; simp, by rw [e_gsz, hg]; exact b_dG, by rw [e_mode, hmo]; exact b_dmode,
          by rw [e_head, hhd]; exact b_dhead, by rw [e_carry, hca]; exact b_dcarry⟩
  · right; right; left
    obtain ⟨a, hpa, rfl⟩ := agentOf o ho
    have hst' : out.reg.stage = 4 := hst
    refine ⟨hS, h0, by rw [hrol, hro]; rfl, by rw [hpos, hmv]; rfl, by rw [e_stage, hst']; exact min_eq_left (Nat.le_of_lt (hB 4 (by norm_num))),
      by rw [e_gsz, hg]; exact b_gsz, by rw [e_mode, hmo]; exact b_mode,
      by rw [e_head, hhd]; exact b_head, by rw [e_carry, hca]; exact b_carry, a, hpa,
      by rw [← labOf a]; exact hol, roleOf a hop,
      (TC.gc_cnt2 R t i 3 4 hm (Or.inl hS)).symm.trans hlen, ?_⟩
    rw [e_rec, hrec]
    rfl
  · right; right; right
    obtain ⟨a, hpa, rfl⟩ := agentOf o ho
    have hx := TC.gc_withDec (viewOf (R.lt t i)).r
      (decideRet (viewOf (R.lt t a)) ((viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
        isMem) (viewOf (R.lt t i)).r.mode
        (viewOf (R.lt t i)).r.carry (viewOf (R.lt t i)).r.gsz)
    rw [← hreg] at hx
    have hr' : decRec (decode (R.lt (t + 1) i).reg) = (decRec (withDec (decode (R.lt t i).reg)
        (decideRet (viewOf (R.lt t a)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
        (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8)) := by
      rw [e_rec, hreg]
      rfl
    refine ⟨hS, h0, by rw [hrol, hro]; rfl, by rw [hpos, hmv]; rfl,
      by rw [e_stage, hx.2.2.2.2]; exact min_eq_left (Nat.le_of_lt (hB 4 (by norm_num))),
      by rw [e_gsz, hx.1]; exact b_gsz, by rw [e_mode, hx.2.1]; exact b_mode,
      by rw [e_head, hx.2.2.1]; exact b_head, by rw [e_carry, hx.2.2.2.1]; exact b_carry, a, hpa, hor,
      (TC.gc_cnt2 R t i 0 4 hm (Or.inl hS)).symm.trans hlen, hr'⟩

open Classical in
/-- **One round of a settled agent** (`TC.GcS` read on the lights). -/
def TC.GcSR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (a : Fin k) : Prop :=
  R.pos (t + 1) a = R.pos t a ∧ ((R.lt (t + 1) a).mem.data.val = 1 ∨
    ((R.lt (t + 1) a).mem.data.val = 3 ∧ (decode (R.lt (t + 1) a).reg).stage = 4 ∧
      (decode (R.lt (t + 1) a).reg).mode = 0 ∧ (decode (R.lt (t + 1) a).reg).head = R.lab a ∧
      (decode (R.lt (t + 1) a).reg).carry = (decode (R.lt t a).reg).carry ∧
      ∃ g, IsMember R t g ∧ R.pos t g = R.pos t a ∧ (decode (R.lt t g).reg).mode = 0 ∧
        (decode (R.lt t g).reg).head = R.lab a ∧ (decode (R.lt t g).reg).stage = 4 ∧
        (decode (R.lt (t + 1) a).reg).gsz = (decode (R.lt t g).reg).gsz ∧
        (Finset.univ.filter (fun j => R.pos t j = R.pos t a ∧ IsMember R t j ∧
          (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).head = R.lab a ∧
          (decode (R.lt t j).reg).stage = 4)).card = (decode (R.lt t g).reg).gsz ∧
        (decode (R.lt t a).reg).tick ≠ (decode (R.lt t g).reg).dtgt ∧
        decRec (decode (R.lt (t + 1) a).reg) = (decRec (withDec (decode (R.lt t a).reg)
          (decideDfs (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a))) (viewOf (R.lt t a))
            ((sh_osOf (coLights (R.pos t) (R.lt t) a)).filter
              (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t a)).lab))
            (decode (R.lt t g).reg).gsz))).map (fun x => min x (k + D + 8))))

theorem TC.gc_len_os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (q : View → Bool) :
    ((sh_osOf (coLights (R.pos t) (R.lt t) w)).filter q).length =
      (Finset.univ.filter (fun b => b ≠ w ∧ R.pos t b = R.pos t w ∧
        q (viewOf (R.lt t b)) = true)).card := by
  rw [← Multiset.coe_card, TC.coe_filter, TC.osOf_coe, TC.coLights_filter, Multiset.card_map,
    Finset.card_val]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **One round of a settled agent**, along the run. -/
theorem TC.gc_srun {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) : TC.GcSR R t a := by
  have hB : 4 < k + D + 8 := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 8 (k + D))
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_cases hact : a ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t a hact
    exact ⟨hp, Or.inl (by rw [hl]; exact ha1)⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t a hact (hkk a) (hne a)
  have hstep : stepSettled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t a)).role = 1 from ha1]
  have hlabi : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
  have hS := TC.gc_settled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
    (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a))
  rw [hstep] at hS
  obtain ⟨hmv, hS⟩ := hS
  obtain ⟨e_gsz, e_mode, e_head, e_carry, e_stage, e_rec⟩ := TC.gc_fin hdec
  have hsc : ∀ x ∈ (decode (R.lt t a).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t a
    rw [hkk a] at this
    exact this
  refine ⟨by rw [hpos, hmv]; rfl, ?_⟩
  rcases hS with h1 | ⟨h3, hst, hmo, hhd, hca, g0, hg0, hgm, hgmo, hghd, hgs, hgsz, hlen, htk, hrec⟩
  · left; rw [hrol, h1]
  right
  obtain ⟨g, -, hpg, rfl⟩ := TC.tk_os_mem R t a g0 hg0
  have hsg : ∀ x ∈ (decode (R.lt t g).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t g
    rw [hkk g] at this
    exact this
  have hst' : out.reg.stage = 4 := hst
  have hmo' : out.reg.mode = 0 := hmo
  refine ⟨by rw [hrol, h3], by rw [e_stage, hst']; exact min_eq_left (Nat.le_of_lt hB),
    by rw [e_mode, hmo']; simp, ?_, ?_, g, (TC.isMem_viewOf _).mp hgm, hpg, hgmo, ?_, hgs, ?_, ?_, htk, ?_⟩
  · rw [e_head, hhd, hlabi]
    exact min_eq_left (Nat.le_of_lt (Nat.lt_of_lt_of_le (R.hlabk a) (by omega)))
  · rw [e_carry, hca]
    exact min_eq_left ((TC.gc_bounds _ _ hsc).2.2.2.1)
  · rw [← hlabi]; exact hghd
  · rw [e_gsz, hgsz]
    exact min_eq_left ((TC.gc_bounds _ _ hsg).1)
  · rw [List.filter_filter, TC.gc_len_os] at hlen
    refine Eq.trans ?_ hlen
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    simp only [Bool.and_eq_true, beq_iff_eq, TC.isMem_viewOf, hlabi]
    constructor
    · rintro ⟨hp, hj, hjm, hjh, hjs⟩
      refine ⟨fun hja => ?_, hp, hjs, ⟨hj, hjm⟩, hjh⟩
      subst hja
      rcases hj with hj | hj <;> omega
    · rintro ⟨-, hp, hjs, ⟨hj, hjm⟩, hjh⟩
      exact ⟨hp, hj, hjm, hjh, hjs⟩
  · rw [e_rec, hrec]
    rfl


/-! ## Group fields: one round of each agent -/

/-- Equal group fields `gsz/mode/head/carry`. -/
def TC.GEq (a b : Reg) : Prop := a.gsz = b.gsz ∧ a.mode = b.mode ∧ a.head = b.head ∧ a.carry = b.carry

/-- Group fields equal to the recorded ones `dG/dmode/dhead/dcarry`. -/
def TC.DEq (a b : Reg) : Prop :=
  a.gsz = b.dG ∧ a.mode = b.dmode ∧ a.head = b.dhead ∧ a.carry = b.dcarry

theorem TC.GEq.symm {a b : Reg} (h : TC.GEq a b) : TC.GEq b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem TC.GEq.trans {a b c : Reg} (h : TC.GEq a b) (h' : TC.GEq b c) : TC.GEq a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem TC.gc_memIff {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ} {x : Fin k}
    (hro : (R.lt (t + 1) x).mem.data.val = (R.lt t x).mem.data.val) :
    IsMember R (t + 1) x ↔ IsMember R t x := by
  unfold IsMember; rw [hro]

/-- A member in `DEC` that is a member in `DEC` one round later keeps its group fields, record
and node. -/
theorem TC.gc_k4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R t x) (h4 : (decode (R.lt t x).reg).stage = 4)
    (hx' : IsMember R (t + 1) x) (h4' : (decode (R.lt (t + 1) x).reg).stage = 4) :
    TC.GEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg) ∧
      decRec (decode (R.lt (t + 1) x).reg) = decRec (decode (R.lt t x).reg) ∧
      R.pos (t + 1) x = R.pos t x := by
  rcases TC.gc_run R h x hx with ⟨-, e1, e2, e3, e4, -, e6, e7, -⟩ | ⟨-, -, -, -, hb⟩ |
      ⟨h3, -⟩ | ⟨h0, -⟩
  · refine ⟨⟨e1, e2, e3, e4⟩, e6 h4, ?_⟩
    rcases e7 with e | ⟨-, hs, -⟩
    · exact e
    · omega
  · rcases hb with ⟨-, -, -, h0, -⟩ | ⟨-, -, hr, -⟩ | ⟨-, -, -, -, h0, -⟩
    · omega
    · exfalso; unfold IsMember at hx'; omega
    · omega
  · omega
  · omega

/-- A member outside `DEC` that stays outside `DEC` keeps its membership and group fields; from
stage `0` it goes to stage `0` or `1`, from another stage not to stage `0`. -/
theorem TC.gc_kn {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R t x) (h4 : (decode (R.lt t x).reg).stage ≠ 4)
    (h4' : (decode (R.lt (t + 1) x).reg).stage ≠ 4) :
    IsMember R (t + 1) x ∧ TC.GEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg) ∧
      ((decode (R.lt t x).reg).stage = 0 → (decode (R.lt (t + 1) x).reg).stage = 0 ∨
        (decode (R.lt (t + 1) x).reg).stage = 1) ∧
      ((decode (R.lt t x).reg).stage ≠ 0 → (decode (R.lt (t + 1) x).reg).stage ≠ 0) := by
  rcases TC.gc_run R h x hx with ⟨hro, e1, e2, e3, e4, -, -, -, e8, e9⟩ | ⟨hs, -⟩ |
      ⟨-, -, -, -, hs, -⟩ | ⟨-, -, -, -, hs, -⟩
  · refine ⟨(TC.gc_memIff hro).mpr hx, ⟨e1, e2, e3, e4⟩, fun h0 => ?_, fun h0 => (e9 h0 h4).1⟩
    rcases e8 h0 with e | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  · exact absurd hs h4
  · exact absurd hs h4'
  · exact absurd hs h4'

open Classical in
/-- A member outside `DEC` that enters `DEC` (a fresh decision) keeps its membership and group
fields: a DFS decision from stage `3`, or a Retrace decision from stage `0` beside a settled agent
with its whole group at the node in stages `0`/`DEC`. -/
theorem TC.gc_f {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R t x) (h4 : (decode (R.lt t x).reg).stage ≠ 4)
    (h4' : (decode (R.lt (t + 1) x).reg).stage = 4) :
    IsMember R (t + 1) x ∧ TC.GEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg) ∧
      (((decode (R.lt t x).reg).stage = 3 ∧ (decode (R.lt t x).reg).mode = 0) ∨
       ((decode (R.lt t x).reg).stage = 0 ∧ (decode (R.lt t x).reg).mode ≠ 0 ∧
        ∃ a, R.pos t a = R.pos t x ∧ (R.lt t a).mem.data.val = 1 ∧
          (Finset.univ.filter (fun j => R.pos t j = R.pos t x ∧ IsMember R t j ∧
            ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4))).card =
            (decode (R.lt t x).reg).gsz)) := by
  rcases TC.gc_run R h x hx with ⟨-, -, -, -, -, e5, -⟩ | ⟨hs, -⟩ |
      ⟨hs3, hm0, hro, -, -, e1, e2, e3, e4, -⟩ | ⟨hs0, hm, hro, -, -, e1, e2, e3, e4, a, hpa, ha, hc, -⟩
  · exact absurd (e5.mp h4') h4
  · exact absurd hs h4
  · exact ⟨(TC.gc_memIff hro).mpr hx, ⟨e1, e2, e3, e4⟩, Or.inl ⟨hs3, hm0⟩⟩
  · exact ⟨(TC.gc_memIff hro).mpr hx, ⟨e1, e2, e3, e4⟩, Or.inr ⟨hs0, hm, a, hpa, ha, hc⟩⟩

/-- A member in `DEC` that is not a member in `DEC` one round later executed its record: kind
`≠ 6`, acknowledged (DFS mode) or with no member in stage `0` at its node (Retrace mode); it is
now in stage `0` with the recorded group fields, or it was the designee and settled. -/
theorem TC.gc_e {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R t x) (h4 : (decode (R.lt t x).reg).stage = 4)
    (hn : IsMember R (t + 1) x → (decode (R.lt (t + 1) x).reg).stage ≠ 4) :
    (decode (R.lt t x).reg).dkind ≠ 6 ∧
    ((decode (R.lt t x).reg).mode = 0 → TC.Acked R t x) ∧
    ((decode (R.lt t x).reg).mode ≠ 0 → ∀ j, IsMember R t j → R.pos t j = R.pos t x →
      (decode (R.lt t j).reg).stage ≠ 0) ∧
    ((IsMember R (t + 1) x ∧ (decode (R.lt (t + 1) x).reg).stage = 0 ∧
        TC.DEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg) ∧
        (decode (R.lt t x).reg).dnew ≠ R.lab x + 1) ∨
      (¬ IsMember R (t + 1) x ∧ (decode (R.lt t x).reg).dnew = R.lab x + 1)) := by
  rcases TC.gc_run R h x hx with ⟨hro, -, -, -, -, e5, -⟩ | ⟨-, hk6, hack, hret, hb⟩ |
      ⟨hs, -⟩ | ⟨hs, -⟩
  · exact absurd (e5.mpr h4) (hn ((TC.gc_memIff hro).mpr hx))
  · refine ⟨hk6, hack, hret, ?_⟩
    rcases hb with ⟨hk1, hro, -, hst, e1, e2, e3, e4⟩ | ⟨-, hdn, hr1, -⟩ |
        ⟨-, hdn, hro, -, hst, e1, e2, e3, e4⟩
    · obtain ⟨d0, dG, dm, dh, dc⟩ := h.shape.2.2.2.1 x hx h4 hk1
      exact Or.inl ⟨(TC.gc_memIff hro).mpr hx, hst, ⟨e1.trans dG.symm, e2.trans dm.symm,
        e3.trans dh.symm, e4.trans dc.symm⟩, by omega⟩
    · exact Or.inr ⟨fun hm => by unfold IsMember at hm; omega, hdn⟩
    · exact Or.inl ⟨(TC.gc_memIff hro).mpr hx, hst, ⟨e1, e2, e3, e4⟩, hdn⟩
  · omega
  · omega

/-- A member that is no longer a member one round later was in `DEC`. -/
theorem TC.gc_left {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R t x) (hn : ¬ IsMember R (t + 1) x) : (decode (R.lt t x).reg).stage = 4 := by
  rcases TC.gc_run R h x hx with ⟨hro, -⟩ | ⟨hs, -⟩ | ⟨-, -, hro, -⟩ | ⟨-, -, hro, -⟩
  · exact absurd ((TC.gc_memIff hro).mpr hx) hn
  · exact hs
  · exact absurd ((TC.gc_memIff hro).mpr hx) hn
  · exact absurd ((TC.gc_memIff hro).mpr hx) hn

/-- A settled agent that is a member one round later is a vacating helper in `DEC`, with the group
fields of a member `g` in `DEC` at round `t` and the record of every member in `DEC`. -/
theorem TC.gc_h {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) (ha : IsMember R (t + 1) a) :
    (R.lt (t + 1) a).mem.data.val = 3 ∧ (decode (R.lt (t + 1) a).reg).stage = 4 ∧
    ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4 ∧
      TC.GEq (decode (R.lt (t + 1) a).reg) (decode (R.lt t g).reg) ∧
      ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 →
        decRec (decode (R.lt (t + 1) a).reg) = decRec (decode (R.lt t b).reg) := by
  obtain ⟨-, h1 | ⟨h3, hst, hmo, hhd, hca, g, hg, -, hgm, hgh, hgs, hgsz, -⟩⟩ := TC.gc_srun R h a ha1
  · exfalso; unfold IsMember at ha; omega
  refine ⟨h3, hst, g, hg, hgs, ⟨hgsz, hmo.trans hgm.symm, hhd.trans hgh.symm, ?_⟩,
    fun b hb hb4 => TC.st_vrec R h a ha1 h3 b hb hb4⟩
  rw [hca, h.shape.2.1 a ha1, h.shape.2.2.1 g hg hgm]

/-- A member outside `DEC` at round `t + 1`: a member at `t`, outside `DEC` with its group fields,
or an executed member of a record. -/
theorem TC.gc_n1 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R (t + 1) x) (h4' : (decode (R.lt (t + 1) x).reg).stage ≠ 4) :
    IsMember R t x ∧
    (((decode (R.lt t x).reg).stage ≠ 4 ∧
        TC.GEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg)) ∨
      ((decode (R.lt t x).reg).stage = 4 ∧ (decode (R.lt (t + 1) x).reg).stage = 0 ∧
        TC.DEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg) ∧
        (decode (R.lt t x).reg).dkind ≠ 6 ∧
        ((decode (R.lt t x).reg).mode = 0 → TC.Acked R t x) ∧
        ((decode (R.lt t x).reg).mode ≠ 0 → ∀ j, IsMember R t j → R.pos t j = R.pos t x →
          (decode (R.lt t j).reg).stage ≠ 0))) := by
  have hxt : IsMember R t x := by
    by_contra hn
    have h1 : (R.lt t x).mem.data.val = 1 := by
      have := h.basic.2.1 x
      have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
      unfold IsMember at hn; omega
    exact h4' (TC.gc_h h x h1 hx).2.1
  refine ⟨hxt, ?_⟩
  by_cases h4 : (decode (R.lt t x).reg).stage = 4
  · obtain ⟨hk6, hack, hret, hb⟩ := TC.gc_e h x hxt h4 (fun _ => h4')
    rcases hb with ⟨-, hs0, hD, -⟩ | ⟨hn, -⟩
    · exact Or.inr ⟨h4, hs0, hD, hk6, hack, hret⟩
    · exact absurd hx hn
  · exact Or.inl ⟨h4, (TC.gc_kn h x hxt h4 h4').2.1⟩

/-- A member in `DEC` at round `t + 1`: with the group fields and record of a member in `DEC` at
`t` (kept or a vacating helper), or a fresh decision of a member outside `DEC`. -/
theorem TC.gc_n4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R (t + 1) x) (h4' : (decode (R.lt (t + 1) x).reg).stage = 4) :
    (∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
      TC.GEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t c).reg) ∧
      decRec (decode (R.lt (t + 1) x).reg) = decRec (decode (R.lt t c).reg)) ∨
    (IsMember R t x ∧ (decode (R.lt t x).reg).stage ≠ 4 ∧
      TC.GEq (decode (R.lt (t + 1) x).reg) (decode (R.lt t x).reg)) := by
  by_cases hxt : IsMember R t x
  · by_cases h4 : (decode (R.lt t x).reg).stage = 4
    · obtain ⟨e1, e2, -⟩ := TC.gc_k4 h x hxt h4 hx h4'
      exact Or.inl ⟨x, hxt, h4, e1, e2⟩
    · exact Or.inr ⟨hxt, h4, (TC.gc_f h x hxt h4 h4').2.1⟩
  · have h1 : (R.lt t x).mem.data.val = 1 := by
      have := h.basic.2.1 x
      have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
      unfold IsMember at hxt; omega
    obtain ⟨-, -, g, hg, hg4, hG, hrec⟩ := TC.gc_h h x h1 hx
    exact Or.inl ⟨g, hg, hg4, hG, hrec g hg hg4⟩

/-! ## Group fields at round `t` -/

/-- Members outside `DEC` share their group fields (`GroupOk` G1 and `ShapeOk` for the head). -/
theorem TC.gc_NN {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R t i) (hj : IsMember R t j) (hi4 : (decode (R.lt t i).reg).stage ≠ 4)
    (hj4 : (decode (R.lt t j).reg).stage ≠ 4) :
    TC.GEq (decode (R.lt t i).reg) (decode (R.lt t j).reg) := by
  obtain ⟨e1, e2, e3, e4⟩ := h.group.1 i j hi hj hi4 hj4
  refine ⟨e1, e2, ?_, e4⟩
  by_cases hm : (decode (R.lt t i).reg).mode = 0
  · exact e3 hm
  · exact h.shape.2.2.2.2.2.2.1 i j hi hj hm hi4 hj4

/-- Members in `DEC` share their group fields and record. -/
theorem TC.gc_SS {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R t i) (hj : IsMember R t j) (hi4 : (decode (R.lt t i).reg).stage = 4)
    (hj4 : (decode (R.lt t j).reg).stage = 4) :
    TC.GEq (decode (R.lt t i).reg) (decode (R.lt t j).reg) ∧
      decRec (decode (R.lt t i).reg) = decRec (decode (R.lt t j).reg) :=
  ⟨h.group.2.1 i j hi hj hi4 hj4, h.sync.1 i j hi hi4 hj hj4⟩

/-- Beside a record `c` that can be executed, every member outside `DEC` is in stage `0` with the
recorded group fields (the head when in DFS mode). -/
theorem TC.gc_exN {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hc4 : (decode (R.lt t c).reg).stage = 4)
    (hk6 : (decode (R.lt t c).reg).dkind ≠ 6)
    (hack : (decode (R.lt t c).reg).mode = 0 → TC.Acked R t c)
    (hret : (decode (R.lt t c).reg).mode ≠ 0 → ∀ j, IsMember R t j → R.pos t j = R.pos t c →
      (decode (R.lt t j).reg).stage ≠ 0)
    (j : Fin k) (hj : IsMember R t j) (hj4 : (decode (R.lt t j).reg).stage ≠ 4) :
    (decode (R.lt t j).reg).stage = 0 ∧
    (decode (R.lt t j).reg).gsz = (decode (R.lt t c).reg).dG ∧
    (decode (R.lt t j).reg).mode = (decode (R.lt t c).reg).dmode ∧
    ((decode (R.lt t j).reg).mode = 0 → (decode (R.lt t j).reg).head = (decode (R.lt t c).reg).dhead) ∧
    (decode (R.lt t j).reg).carry = (decode (R.lt t c).reg).dcarry := by
  by_cases hm : (decode (R.lt t c).reg).mode = 0
  · have hk := (h.deck c hc hc4).1 hm
    have hdr : TC.DfsRec R t c := ⟨hc, hc4, hm, by omega⟩
    exact h.dsync.2 c hdr (hack hm) j hj hj4
  · have hk := (h.deck c hc hc4).2.1 hm
    rcases (h.retg c hc hc4 hm hk).2.1 j hj hj4 with ⟨a, b, c', d, e, -⟩ | ⟨a, -, -, -, -, hp⟩
    · exact ⟨a, b, c', fun _ => e, d⟩
    · exact absurd a (hret hm j hj hp)

open Classical in
/-- **A fresh decision has the group fields of the members in `DEC`.** -/
theorem TC.gc_fresh {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k)
    (hx : IsMember R t x) (hx4 : (decode (R.lt t x).reg).stage ≠ 4)
    (hx4' : (decode (R.lt (t + 1) x).reg).stage = 4) (c : Fin k) (hc : IsMember R t c)
    (hc4 : (decode (R.lt t c).reg).stage = 4) :
    TC.GEq (decode (R.lt t x).reg) (decode (R.lt t c).reg) := by
  obtain ⟨-, -, hcase⟩ := TC.gc_f h x hx hx4 hx4'
  rcases hcase with ⟨hs3, hm0⟩ | ⟨hs0, hmx, a, hpa, ha1, hcnt⟩
  · obtain ⟨hall, -⟩ := TC.st_fresh0 R h x hx hm0 hs3 hx4'
    obtain ⟨-, hcm, hch⟩ := hall c hc
    obtain ⟨o, -, -, -, hcard, -⟩ := TC.st_frec R h x hx hm0 hs3 hx4'
    have hcard2 := TC.st_count R h x hx hx4 (by omega) c hc hc4 hcm
    refine ⟨by omega, by rw [hm0, hcm], hch.symm, ?_⟩
    rw [h.shape.2.2.1 x hx hm0, h.shape.2.2.1 c hc hcm]
  · by_cases hcm : (decode (R.lt t c).reg).mode = 0
    · exfalso
      have hk := (h.deck c hc hc4).1 hcm
      by_cases hk6 : (decode (R.lt t c).reg).dkind = 6
      · have := (h.stop c hc hc4 hcm hk6 x hx).1; omega
      have hk' : (decode (R.lt t c).reg).dkind = 1 ∨ (decode (R.lt t c).reg).dkind = 2 ∨
          (decode (R.lt t c).reg).dkind = 3 := by omega
      have hdr : TC.DfsRec R t c := ⟨hc, hc4, hcm, hk'⟩
      have hA : TC.Acked R t c := fun o _ hlo _ =>
        h.sync.2 c o hc hc4 hcm hk' ⟨x, hx, by omega, hx4⟩ hlo
      obtain ⟨-, hxg, hxm, -, -⟩ := h.dsync.2 c hdr hA x hx hx4
      have hk2 : (decode (R.lt t c).reg).dkind = 2 := by
        have := h.shape.2.2.2.2.1 c hc hc4 hcm; omega
      have hpx := ((h.dpos c hdr).2 hA x hx hx4).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((decode (R.lt t c).reg).dkind = 1) by omega))] at hpx
      have htg := h.tgt c hc hc4 (Or.inl hk2)
      have hpS := (h.dpos c hdr).1
      have hcount := (h.count c hdr).1 hA
      have hsub : (Finset.univ.filter (fun j => R.pos t j = R.pos t x ∧ IsMember R t j ∧
          ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4))) ⊆
          Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 4) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨hpj, hjm, hjs⟩ := hj
        exact ⟨hjm, fun hj4 => htg (hpx.symm.trans (hpj.symm.trans (hpS j hjm hj4)))⟩
      have hle := Finset.card_le_card hsub
      have hcA : (decode (R.lt t c).reg).dnew = R.lab c + 1 := by
        by_contra hne
        have hmem : c ∈ Finset.univ.filter (fun j => IsMember R t j ∧
            (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dnew ≠ R.lab j + 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hc, hc4, hne⟩
        have := Finset.card_pos.mpr ⟨c, hmem⟩
        omega
      have hD : TC.DesigF R t c := ⟨hc, hc4, hk2, hcA⟩
      have hP : TC.Pending R t c := ⟨hc, hc4, hcA, Or.inl hk2⟩
      have hhome := h.tree.2.1 c hP
      apply h.homes.2.2.2 c hD
      rw [hhome, ← hpx]
      exact ⟨t, le_rfl, a, ha1, hpa⟩
    · have hk := (h.deck c hc hc4).2.1 hcm
      have hpc := TC.rg_fresh_at h c hc hc4 hcm x hx hmx hs0 hx4'
      rcases (h.retg c hc hc4 hcm hk).2.1 x hx hx4 with ⟨-, -, hm', -, -, hp⟩ |
          ⟨-, e1, e2, e3, e4, -⟩
      · exfalso
        rcases hk with k4 | k5 | k6
        · exact h.tgt c hc hc4 (Or.inr (Or.inr (Or.inl k4))) (hp.symm.trans hpc)
        · exact h.tgt c hc hc4 (Or.inr (Or.inr (Or.inr k5))) (hp.symm.trans hpc)
        · exact hmx (hm'.trans (h.rstop c hc hc4 hcm k6).2.1)
      · exact ⟨e1, e2, e4, e3⟩

/-! ## `GroupOk` at round `t + 1` -/

theorem TC.gc_G1 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R (t + 1) i) (hj : IsMember R (t + 1) j)
    (hi4 : (decode (R.lt (t + 1) i).reg).stage ≠ 4) (hj4 : (decode (R.lt (t + 1) j).reg).stage ≠ 4) :
    (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt (t + 1) j).reg).gsz ∧
    (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt (t + 1) j).reg).mode ∧
    ((decode (R.lt (t + 1) i).reg).mode = 0 →
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt (t + 1) j).reg).head) ∧
    (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt (t + 1) j).reg).carry := by
  obtain ⟨hit, hi'⟩ := TC.gc_n1 h i hi hi4
  obtain ⟨hjt, hj'⟩ := TC.gc_n1 h j hj hj4
  rcases hi' with ⟨hi4t, gi⟩ | ⟨hi4t, -, di, hk6, hack, hret⟩ <;>
    rcases hj' with ⟨hj4t, gj⟩ | ⟨hj4t, -, dj, hk6', hack', hret'⟩
  · have g := gi.trans ((TC.gc_NN h i j hit hjt hi4t hj4t).trans gj.symm)
    exact ⟨g.1, g.2.1, fun _ => g.2.2.1, g.2.2.2⟩
  · obtain ⟨-, e1, e2, e3, e4⟩ := TC.gc_exN h j hjt hj4t hk6' hack' hret' i hit hi4t
    refine ⟨?_, ?_, fun hm => ?_, ?_⟩
    · rw [gi.1, e1, dj.1]
    · rw [gi.2.1, e2, dj.2.1]
    · rw [gi.2.2.1, e3 (by rw [← gi.2.1]; exact hm), dj.2.2.1]
    · rw [gi.2.2.2, e4, dj.2.2.2]
  · obtain ⟨-, e1, e2, e3, e4⟩ := TC.gc_exN h i hit hi4t hk6 hack hret j hjt hj4t
    refine ⟨?_, ?_, fun hm => ?_, ?_⟩
    · rw [gj.1, e1, di.1]
    · rw [gj.2.1, e2, di.2.1]
    · have hm' : (decode (R.lt t j).reg).mode = 0 := by
        rw [e2, ← di.2.1]; exact hm
      rw [gj.2.2.1, e3 hm', di.2.2.1]
    · rw [gj.2.2.2, e4, di.2.2.2]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := TC.rg_decRec (h.sync.1 i j hit hi4t hjt hj4t)
    refine ⟨?_, ?_, fun _ => ?_, ?_⟩
    · rw [di.1, dj.1, a5]
    · rw [di.2.1, dj.2.1, a7]
    · rw [di.2.2.1, dj.2.2.1, a6]
    · rw [di.2.2.2, dj.2.2.2, a8]

theorem TC.gc_G2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R (t + 1) i) (hj : IsMember R (t + 1) j)
    (hi4 : (decode (R.lt (t + 1) i).reg).stage = 4) (hj4 : (decode (R.lt (t + 1) j).reg).stage = 4) :
    TC.GEq (decode (R.lt (t + 1) i).reg) (decode (R.lt (t + 1) j).reg) := by
  rcases TC.gc_n4 h i hi hi4 with ⟨c, hc, hc4, gi, -⟩ | ⟨hit, hi4t, gi⟩ <;>
    rcases TC.gc_n4 h j hj hj4 with ⟨c', hc', hc4', gj, -⟩ | ⟨hjt, hj4t, gj⟩
  · exact gi.trans ((TC.gc_SS h c c' hc hc' hc4 hc4').1.trans gj.symm)
  · exact gi.trans ((TC.gc_fresh h j hjt hj4t hj4 c hc hc4).symm.trans gj.symm)
  · exact gi.trans ((TC.gc_fresh h i hit hi4t hi4 c' hc' hc4').trans gj.symm)
  · exact gi.trans ((TC.gc_NN h i j hit hjt hi4t hj4t).trans gj.symm)

theorem TC.gc_G3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i j : Fin k)
    (hi : IsMember R (t + 1) i) (hj : IsMember R (t + 1) j)
    (hi4 : (decode (R.lt (t + 1) i).reg).stage = 4) (hj4 : (decode (R.lt (t + 1) j).reg).stage ≠ 4)
    (hk6 : (decode (R.lt (t + 1) i).reg).dkind ≠ 6) :
    ((decode (R.lt (t + 1) j).reg).gsz = (decode (R.lt (t + 1) i).reg).gsz ∧
      (decode (R.lt (t + 1) j).reg).mode = (decode (R.lt (t + 1) i).reg).mode ∧
      (decode (R.lt (t + 1) j).reg).head = (decode (R.lt (t + 1) i).reg).head ∧
      (decode (R.lt (t + 1) j).reg).carry = (decode (R.lt (t + 1) i).reg).carry) ∨
    ((decode (R.lt (t + 1) j).reg).stage = 0 ∧
      (decode (R.lt (t + 1) j).reg).gsz = (decode (R.lt (t + 1) i).reg).dG ∧
      (decode (R.lt (t + 1) j).reg).mode = (decode (R.lt (t + 1) i).reg).dmode ∧
      ((decode (R.lt (t + 1) j).reg).mode = 0 →
        (decode (R.lt (t + 1) j).reg).head = (decode (R.lt (t + 1) i).reg).dhead) ∧
      (decode (R.lt (t + 1) j).reg).carry = (decode (R.lt (t + 1) i).reg).dcarry) := by
  have hdk := TC.deck_succ R hroot hinit ht h
  by_cases hm : (decode (R.lt (t + 1) i).reg).mode = 0
  · have hk := (hdk i hi hi4).1 hm
    have hk' : (decode (R.lt (t + 1) i).reg).dkind = 1 ∨ (decode (R.lt (t + 1) i).reg).dkind = 2 ∨
        (decode (R.lt (t + 1) i).reg).dkind = 3 := by omega
    have hdr : TC.DfsRec R (t + 1) i := ⟨hi, hi4, hm, hk'⟩
    by_cases hA : TC.Acked R (t + 1) i
    · exact Or.inr ((TC.dsync_succ R hroot hinit ht h).2 i hdr hA j hj hj4)
    have hj3 : (decode (R.lt (t + 1) j).reg).stage = 3 := by
      by_contra hn
      apply hA
      intro o _ hlo _
      exact (TC.sync_succ R hroot hinit ht h).2 i o hi hi4 hm hk' ⟨j, hj, hn, hj4⟩ hlo
    left
    obtain ⟨hjt, hj'⟩ := TC.gc_n1 h j hj hj4
    rcases hj' with ⟨hj4t, gj⟩ | ⟨-, hs0, -⟩
    swap
    · omega
    have hj0t : (decode (R.lt t j).reg).stage ≠ 0 := by
      intro h0
      rcases (TC.gc_kn h j hjt hj4t hj4).2.2.1 h0 with e | e <;> omega
    have key : TC.GEq (decode (R.lt (t + 1) j).reg) (decode (R.lt (t + 1) i).reg) := by
      rcases TC.gc_n4 h i hi hi4 with ⟨c, hc, hc4, gi, hrec⟩ | ⟨hit, hi4t, gi⟩
      · have hck : (decode (R.lt t c).reg).dkind ≠ 6 := by
          rw [← (TC.rg_decRec hrec).1]; exact hk6
        rcases h.group.2.2.1 c j hc hjt hc4 hj4t hck with ⟨e1, e2, e3, e4⟩ | ⟨hs0, -⟩
        · exact gj.trans (TC.GEq.trans ⟨e1, e2, e3, e4⟩ gi.symm)
        · exact absurd hs0 hj0t
      · exact gj.trans ((TC.gc_NN h j i hjt hit hj4t hi4t).trans gi.symm)
    exact key
  · have hk := (hdk i hi hi4).2.1 hm
    have hk' : (decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5 ∨
        (decode (R.lt (t + 1) i).reg).dkind = 6 := hk
    rcases ((TC.retGrp_succ_core R hroot hinit ht h) i hi hi4 hm hk').2.1 j hj hj4 with
      ⟨a, b, c, d, e, -⟩ | ⟨-, b, c, d, e, -⟩
    · exact Or.inr ⟨a, b, c, fun _ => e, d⟩
    · exact Or.inl ⟨b, c, e, d⟩

open Classical in
/-- Splitting the members that are not a designee in `DEC`. -/
theorem TC.gc_split2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) :
    (Finset.univ.filter (fun j => IsMember R t j ∧ ¬ ((decode (R.lt t j).reg).stage = 4 ∧
      (decode (R.lt t j).reg).dnew = R.lab j + 1))).card =
      (Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧
          (decode (R.lt t j).reg).dnew ≠ R.lab j + 1)).card +
        (Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 4)).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun j _ h1 h2 => h2.2 h1.2.1))]
  apply congrArg
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hn⟩
    by_cases h4 : (decode (R.lt t j).reg).stage = 4
    · exact Or.inl ⟨hj, h4, fun hd => hn ⟨h4, hd⟩⟩
    · exact Or.inr ⟨hj, h4⟩
  · rintro (⟨hj, h4, hd⟩ | ⟨hj, h4⟩)
    · exact ⟨hj, fun hh => hd hh.2⟩
    · exact ⟨hj, fun hh => h4 hh.1⟩

open Classical in
theorem TC.gc_G4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hno : ∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).stage ≠ 4)
    (i : Fin k) (hi : IsMember R (t + 1) i) :
    (Finset.univ.filter (fun j => IsMember R (t + 1) j)).card = (decode (R.lt (t + 1) i).reg).gsz := by
  obtain ⟨hit, hi'⟩ := TC.gc_n1 h i hi (hno i hi)
  by_cases hS : ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4
  · obtain ⟨c, hc, hc4⟩ := hS
    have hE : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 →
        IsMember R (t + 1) b → (decode (R.lt (t + 1) b).reg).stage ≠ 4 :=
      fun b _ _ hb' => hno b hb'
    obtain ⟨hk6, hack, hret, -⟩ := TC.gc_e h c hc hc4 (hE c hc hc4)
    have hset : Finset.univ.filter (fun j => IsMember R (t + 1) j) =
        Finset.univ.filter (fun j => IsMember R t j ∧ ¬ ((decode (R.lt t j).reg).stage = 4 ∧
          (decode (R.lt t j).reg).dnew = R.lab j + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        have hjt := (TC.gc_n1 h j hj (hno j hj)).1
        refine ⟨hjt, fun ⟨hj4, hjd⟩ => ?_⟩
        rcases (TC.gc_e h j hjt hj4 (hE j hjt hj4)).2.2.2 with ⟨-, -, -, hne⟩ | ⟨hn, -⟩
        · exact hne hjd
        · exact hn hj
      · rintro ⟨hjt, hnd⟩
        by_contra hn
        have hj4 := TC.gc_left h j hjt hn
        rcases (TC.gc_e h j hjt hj4 (hE j hjt hj4)).2.2.2 with ⟨hm, -⟩ | ⟨-, hd⟩
        · exact hn hm
        · exact hnd ⟨hj4, hd⟩
    have hgi : (decode (R.lt (t + 1) i).reg).gsz = (decode (R.lt t c).reg).dG := by
      rcases hi' with ⟨hit4, hG⟩ | ⟨hit4, -, hD, -⟩
      · rw [hG.1]; exact (TC.gc_exN h c hc hc4 hk6 hack hret i hit hit4).2.1
      · rw [hD.1]; exact (TC.rg_decRec (h.sync.1 i c hit hit4 hc hc4)).2.2.2.2.1
    rw [hset, hgi]
    by_cases hm : (decode (R.lt t c).reg).mode = 0
    · have hk := (h.deck c hc hc4).1 hm
      have hdr : TC.DfsRec R t c := ⟨hc, hc4, hm, by omega⟩
      rw [TC.gc_split2]
      exact (h.count c hdr).1 (hack hm)
    · have hk := (h.deck c hc hc4).2.1 hm
      rw [← (h.retg c hc hc4 hm hk).2.2]
      apply congrArg
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨hjt, hnd⟩
        refine ⟨hjt, ?_⟩
        by_cases hj4 : (decode (R.lt t j).reg).stage = 4
        · have := (TC.rg_decRec (h.sync.1 j c hjt hj4 hc hc4)).2.2.1
          intro he; exact hnd ⟨hj4, by omega⟩
        · rcases (h.retg c hc hc4 hm hk).2.1 j hjt hj4 with ⟨-, -, -, -, -, hp⟩ |
              ⟨hs0, -, -, -, -, hp⟩
          · exact TC.retDes_exec h c j hc hc4 hm hk hjt hp
          · exact absurd hs0 (hret hm j hjt hp)
      · rintro ⟨hjt, hne⟩
        refine ⟨hjt, fun ⟨hj4, hd⟩ => hne ?_⟩
        have := (TC.rg_decRec (h.sync.1 j c hjt hj4 hc hc4)).2.2.1
        omega
  · push Not at hS
    have hset : Finset.univ.filter (fun j => IsMember R (t + 1) j) =
        Finset.univ.filter (fun j => IsMember R t j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; exact (TC.gc_n1 h j hj (hno j hj)).1
      · intro hjt
        by_contra hn
        exact hS j hjt (TC.gc_left h j hjt hn)
    rw [hset, h.group.2.2.2 hS i hit]
    rcases hi' with ⟨-, hG⟩ | ⟨hit4, -⟩
    · exact hG.1.symm
    · exact absurd hit4 (hS i hit)

theorem TC.gc_group {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.GroupOk R (t + 1) :=
  ⟨fun i j hi hj hi4 hj4 => TC.gc_G1 h i j hi hj hi4 hj4,
    fun i j hi hj hi4 hj4 => TC.gc_G2 h i j hi hj hi4 hj4,
    fun i j hi hj hi4 hj4 hk6 => TC.gc_G3 R hroot hinit ht h i j hi hj hi4 hj4 hk6,
    fun hno i hi => TC.gc_G4 h hno i hi⟩


/-! ## `DecCountOk` at round `t + 1` -/

set_option maxHeartbeats 1000000 in
theorem TC.gc_dd1 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 → (decideDfs deg revN o ms G).new = 0 ∧
      (decideDfs deg revN o ms G).g' = G := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

set_option maxHeartbeats 1000000 in
theorem TC.gc_dd3 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 3 → (decideDfs deg revN o ms G).new = 0 ∧
      (decideDfs deg revN o ms G).g' = G + b2n (decideDfs deg revN o ms G).vac := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

set_option maxHeartbeats 1000000 in
theorem TC.gc_dd2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 2 →
      (decideDfs deg revN o ms G).g' = G - 1 + b2n (decideDfs deg revN o ms G).vac := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

set_option maxHeartbeats 1000000 in
theorem TC.gc_ddv (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).vac = true → o.r.dep = 0 := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp +contextual

/-- One settled step: it vacates on a decision with `vac`, with its tick equal to its target;
it stays settled with its tick kept or on a decision without `vac`. -/
theorem TC.gc_ss (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    ((stepSettled deg revN me os).role = 3 →
      (∃ g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab),
        (decideDfs deg revN me (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab))
          g0.r.gsz).vac = true) ∧
      (stepSettled deg revN me os).reg.tick = (stepSettled deg revN me os).reg.dtgt) ∧
    ((stepSettled deg revN me os).role = 1 → (stepSettled deg revN me os).reg.tick = me.r.tick ∨
      ∃ g0 ∈ os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab),
        (decideDfs deg revN me (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab))
          g0.r.gsz).vac = false) := by
  unfold stepSettled
  simp only []
  split
  · exact ⟨fun h => by simp at h, fun _ => Or.inl rfl⟩
  · rename_i g0 hg0
    have hg := List.mem_of_mem_head? hg0
    split_ifs with hc hv
    · exact ⟨fun _ => ⟨⟨g0, hg, hv⟩, by simp [withDec, clearScout]⟩, fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun _ => Or.inr ⟨g0, hg, by simpa using hv⟩⟩
    · exact ⟨fun h => by simp at h, fun _ => Or.inl rfl⟩

/-- A vacating helper has acknowledged its own record: its tick is its target. -/
theorem TC.gc_vtk {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) (ha3 : (R.lt (t + 1) a).mem.data.val = 3) :
    (decode (R.lt (t + 1) a).reg).tick = (decode (R.lt (t + 1) a).reg).dtgt := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hact : a ∈ R.act t := by
    by_contra hact
    obtain ⟨-, hl⟩ := R.hidle t a hact
    rw [hl] at ha3; omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t a hact (hkk a) (hne a)
  have hstep : stepSettled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t a)).role = 1 from ha1]
  rw [hrol, ← hstep] at ha3
  have e := ((TC.gc_ss _ _ _ _).1 ha3).2
  rw [hstep] at e
  obtain ⟨e1, e2⟩ := TC.st_fin hdec
  rw [e1, e2, e]

open Classical in
/-- **A settled owner** of a group all in `DEC` at its node: it vacates exactly on the recorded
decision with `vac`. -/
theorem TC.gc_sown {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c o : Fin k)
    (hc : IsMember R t c) (ho1 : (R.lt t o).mem.data.val = 1) (hpo : R.pos t o = R.pos t c)
    (htk : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t c).reg).dtgt)
    (hall : ∀ y, IsMember R t y → R.pos t y = R.pos t c ∧ (decode (R.lt t y).reg).stage = 4 ∧
      (decode (R.lt t y).reg).mode = 0 ∧ (decode (R.lt t y).reg).head = R.lab o) :
    ((R.lt (t + 1) o).mem.data.val = 3 →
      (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
        (TC.msAt R t c) (decode (R.lt t c).reg).gsz).vac = true) ∧
    ((R.lt (t + 1) o).mem.data.val = 1 →
      (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt t o).reg).tick →
      (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t o))
        (TC.msAt R t c) (decode (R.lt t c).reg).gsz).vac = false) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  obtain ⟨-, hc4, -, -⟩ := hall c hc
  have hdt : ∀ y, IsMember R t y → (decode (R.lt t y).reg).dtgt = (decode (R.lt t c).reg).dtgt := by
    intro y hy
    exact (TC.rg_decRec (h.sync.1 y c hy (hall y hy).2.1 hc hc4)).2.2.2.1
  have hok := TC.st_msOk2 R h c o (by rw [← h.tree.1 o ho1, hpo]) (fun y hy _ =>
    ⟨(hall y hy).2.2.1, (hall y hy).2.2.2.symm, Or.inr ⟨(hall y hy).2.1, fun hA =>
      htk ((hA o (hpo.trans (hall y hy).1.symm) (hall y hy).2.2.2.symm (Or.inl ho1)).trans
        (hdt y hy))⟩⟩)
  have hagree := TC.ack_agree R t c o hpo hc ho1
    (fun j _ hj => ⟨(hall j hj).2.2.1, (hall j hj).2.2.2⟩) (R.G.degree (R.pos t c))
    (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg).gsz hok
  have hgs : ∀ g0 ∈ (sh_osOf (coLights (R.pos t) (R.lt t) o)).filter
      (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t o)).lab),
      g0.r.gsz = (decode (R.lt t c).reg).gsz := by
    intro g0 hg0
    obtain ⟨b, -, -, rfl⟩ := TC.tk_os_mem R t o g0 (List.mem_filter.mp hg0).1
    have hb : IsMember R t b := by
      have := (List.mem_filter.mp hg0).2
      simp only [Bool.and_eq_true] at this
      exact (TC.isMem_viewOf _).mp this.1.1
    exact (h.group.2.1 b c hb hc (hall b hb).2.1 hc4).1
  have hbo : (decode (R.lt t o).reg).tick ≤ k + D + 8 := TC.rm_bd R h.basic o _ (by simp [Reg.toList])
  by_cases hact : o ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t o hact
    rw [hl]
    exact ⟨fun h3 => by omega, fun _ hne' => absurd rfl hne'⟩
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t o hact (hkk o) (hne o)
  have hstep : stepSettled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t o)).role = 1 from ho1]
  rw [hpo] at hstep
  have hss := TC.gc_ss (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o))
  rw [hstep] at hss
  refine ⟨fun h3 => ?_, fun h1 htk' => ?_⟩
  · rw [hrol] at h3
    obtain ⟨⟨g0, hg0, hv⟩, -⟩ := hss.1 h3
    rw [hgs g0 hg0, hagree] at hv
    exact hv
  · rw [hrol] at h1
    rcases hss.2 h1 with e | ⟨g0, hg0, hv⟩
    · exfalso; apply htk'
      obtain ⟨e1, -⟩ := TC.st_fin hdec
      rw [e1, e, show (viewOf (R.lt t o)).r = decode (R.lt t o).reg from rfl]
      exact min_eq_left hbo
    · rw [hgs g0 hg0, hagree] at hv
      exact hv

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The designee of a kind-`2` record exists** while its group is all in `DEC` at the node and the
owner has not acknowledged (as in `TC.ta_ackS`/`TC.ta_ackH`). -/
theorem TC.gc_des {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c o : Fin k)
    (hc : IsMember R t c) (hc4 : (decode (R.lt t c).reg).stage = 4)
    (hc0 : (decode (R.lt t c).reg).mode = 0) (hk2 : (decode (R.lt t c).reg).dkind = 2)
    (hpo : R.pos t o = R.pos t c) (hlo : R.lab o = (decode (R.lt t c).reg).head)
    (hro : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o)
    (htk : (decode (R.lt t o).reg).tick ≠ (decode (R.lt t c).reg).dtgt)
    (hall : ∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).stage = 4) :
    ∃ j, IsMember R t j ∧ (decode (R.lt t c).reg).dnew = R.lab j + 1 := by
  have hM2 := h.recd.2 c o hc hc4 hc0 hpo hlo hro htk
  have hnew := TC.ds_decideDfs_new (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz = X at hM2 hnew
  have ek := congrArg Reg.dkind hM2
  have ep := congrArg Reg.dport hM2
  have en := congrArg Reg.dnew hM2
  simp only [withDec] at ek ep en
  have hk2X : X.kind = 2 := ek ▸ hk2
  obtain ⟨y, hy, hy'⟩ := hnew hk2X
  rcases hy' with hy0 | ⟨v, hv, -, hvl⟩
  · exfalso
    obtain ⟨a, -, hdn, hor⟩ := h.mode.2.2.1 c hc hc0 hc4 (Or.inl hk2)
    have hla : R.lab a = 0 := by
      have := hdn hk2
      rw [en, hy, hy0] at this
      omega
    obtain ⟨hr1a, -⟩ := h.root a hla
    have hhome : home a = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport := by
      rcases hor with ⟨-, hh⟩ | ⟨-, h2a, -⟩
      · exact hh
      · omega
    have hvis := h.homes.2.1 a (Or.inl hr1a)
    obtain ⟨m, hm, hjob, hres, hport⟩ := TC.ta_fwd hX hk2X
    obtain ⟨jm, hjmM, hjmpos, rfl⟩ := TC.ta_member_at R t c m hm
    have hjms4 := (hall jm hjmM).2
    have hnAc : ¬ TC.Acked R t c := TC.ta_notAcked R t c o hpo hlo hro htk
    obtain ⟨gm, gh⟩ := h.grp.1 c jm hc hc4 hc0 (Or.inr (Or.inl hk2)) hnAc hjmM hjmpos
    have hdtj := (TC.rg_decRec (h.sync.1 c jm hc hc4 hjmM hjms4)).2.2.2.1
    have hnAm : ¬ TC.Acked R t jm := TC.ta_notAcked R t jm o (hpo.trans hjmpos.symm)
      (by rw [gh]; exact hlo) hro (by rw [← hdtj]; exact htk)
    have hpr := (h.probe jm o hjmM gm (Or.inr ⟨hjms4, hnAm⟩) hjob (by rw [gh]; exact hlo)).1
    have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
      rw [← TC.resolve_perm (TC.ta_perm_all R t c hc (fun j hj => (hall j hj).1))
        (TC.ta_anch R h c)]
      exact hres
    have hnv := hpr hres'
    obtain ⟨o', ho', -, hh⟩ := h.mode.1 c hc hc0
    have hoo : o' = o := R.hlab (ho'.trans hlo.symm)
    rw [hoo] at hh
    have homeO : home o = R.pos t c := by simpa [TC.baseOf, hc4] using hh
    rw [homeO] at hnv
    have e1 : (decode (R.lt t c).reg).dport = (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t o).reg)).getD
          ((decode (R.lt t jm).reg).job - 1) 0 := by
      rw [ep, hport]
      try rfl
    exact hnv (by rw [← e1, ← hhome]; exact hvis)
  · obtain ⟨j, hjm, -, rfl⟩ := TC.ta_member_at R t c v hv
    refine ⟨j, hjm, ?_⟩
    rw [en, hy, ← hvl, TC.rm_lab]

/-- An acknowledged DFS record is acknowledged by every member in `DEC`. -/
theorem TC.gc_atr {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c x : Fin k)
    (hdr : TC.DfsRec R t c) (hx : IsMember R t x) (hx4 : (decode (R.lt t x).reg).stage = 4)
    (hA : TC.Acked R t x) : TC.Acked R t c := by
  intro o hpo hlo hro
  have e1 := (h.dpos c hdr).1 x hx hx4
  have e2 := (h.group.2.1 x c hx hdr.1 hx4 hdr.2.1).2.2.1
  have e3 := (TC.rg_decRec (h.sync.1 x c hx hx4 hdr.1 hdr.2.1)).2.2.2.1
  rw [← e3]
  exact hA o (hpo.trans e1.symm) (hlo.trans e2.symm) hro

/-- After the acknowledgement of a DFS record no settled agent vacates. -/
theorem TC.gc_novac {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hdr : TC.DfsRec R t c) (hA : TC.Acked R t c) (a : Fin k)
    (ha1 : (R.lt t a).mem.data.val = 1) : ¬ IsMember R (t + 1) a := by
  intro ha
  obtain ⟨ha3, -⟩ := TC.gc_h h a ha1 ha
  obtain ⟨g, hg, hgp, -, hgh, hg4, htk, -⟩ := TC.st_vrun R h a ha1 ha3
  have e1 := (h.dpos c hdr).1 g hg hg4
  have e2 := (h.group.2.1 g c hg hdr.1 hg4 hdr.2.1).2.2.1
  have e3 := (TC.rg_decRec (h.sync.1 g c hg hg4 hdr.1 hdr.2.1)).2.2.2.1
  apply htk
  rw [e3]
  exact hA a (hgp.symm.trans e1) (by rw [← e2, hgh]) (Or.inl ha1)

/-- After the acknowledgement of a DFS record no member decides afresh. -/
theorem TC.gc_nofresh {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hdr : TC.DfsRec R t c) (hA : TC.Acked R t c) (x : Fin k) (hx : IsMember R t x)
    (hx4 : (decode (R.lt t x).reg).stage ≠ 4) : (decode (R.lt (t + 1) x).reg).stage ≠ 4 := by
  intro hx4'
  have hG := TC.gc_fresh h x hx hx4 hx4' c hdr.1 hdr.2.1
  obtain ⟨-, -, hcase⟩ := TC.gc_f h x hx hx4 hx4'
  have hs0 := (h.dsync.2 c hdr hA x hx hx4).1
  rcases hcase with ⟨hs3, -⟩ | ⟨-, hm, -⟩
  · omega
  · exact hm (hG.2.1.trans hdr.2.2.1)

/-- An acknowledged DFS record stays acknowledged while it is held. -/
theorem TC.gc_ackP {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hdr : TC.DfsRec R t c) (hA : TC.Acked R t c) (hc' : IsMember R (t + 1) c)
    (hc4' : (decode (R.lt (t + 1) c).reg).stage = 4) : TC.Acked R (t + 1) c := by
  obtain ⟨hc, hc4, hc0, hck⟩ := hdr
  have hdr : TC.DfsRec R t c := ⟨hc, hc4, hc0, hck⟩
  obtain ⟨hG, hrec, hp⟩ := TC.gc_k4 h c hc hc4 hc' hc4'
  have hdt : ∀ g, IsMember R t g → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).dtgt = (decode (R.lt t c).reg).dtgt :=
    fun g hg hg4 => (TC.rg_decRec (h.sync.1 g c hg hg4 hc hc4)).2.2.2.1
  intro o hpo hlo hro
  rw [(TC.rg_decRec hrec).2.2.2.1]
  have hlo' : R.lab o = (decode (R.lt t c).reg).head := hlo.trans hG.2.2.1
  by_cases ho1 : (R.lt t o).mem.data.val = 1
  · obtain ⟨hpo', -⟩ := TC.st_srun R h o ho1
    have htk0 := hA o (by rw [← hpo', hpo, hp]) hlo' (Or.inl ho1)
    rcases TC.st_tkrun R h o (Or.inl ho1) with e | ⟨g, hg, -, hg4, hne⟩ | ⟨hom, -⟩
    · rw [e]; exact htk0
    · exact absurd (htk0.trans (hdt g hg hg4).symm) hne
    · unfold IsMember at hom; omega
  have hom : IsMember R t o := by
    have := h.basic.2.1 o
    have hlt : (R.lt t o).mem.data.val < 4 := (R.lt t o).mem.data.isLt
    unfold IsMember; omega
  by_cases ho4 : (decode (R.lt t o).reg).stage = 4
  · have ho0 : (decode (R.lt t o).reg).mode = 0 :=
      (h.group.2.1 o c hom hc ho4 hc4).2.1.trans hc0
    have htk0 := hA o ((h.dpos c hdr).1 o hom ho4) hlo' (Or.inr hom)
    rcases TC.st_tkrun R h o (Or.inr ⟨hom, Or.inr ⟨ho4, ho0⟩⟩) with e | ⟨g, hg, -, hg4, hne⟩ |
        ⟨-, -, hne⟩
    · rw [e]; exact htk0
    · exact absurd (htk0.trans (hdt g hg hg4).symm) hne
    · exact absurd (htk0.trans (hdt o hom ho4).symm) hne
  · have hs0 := (h.dsync.2 c hdr hA o hom ho4).1
    have hpo' : R.pos (t + 1) o = R.pos t o := by
      rcases TC.gc_run R h o hom with ⟨-, -, -, -, -, -, -, e7, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ |
          ⟨-, -, -, -, hs4, -⟩
      · rcases e7 with e | ⟨-, hs, -⟩
        · exact e
        · omega
      · exact absurd hs ho4
      · omega
      · exact absurd hs4 (TC.gc_nofresh h c hdr hA o hom ho4)
    have htk0 := hA o (by rw [← hpo', hpo, hp]) hlo' (Or.inr hom)
    rcases TC.st_tkrun R h o (Or.inr ⟨hom, Or.inl hs0⟩) with e | ⟨g, hg, -, hg4, hne⟩ |
        ⟨-, h4, -⟩
    · rw [e]; exact htk0
    · exact absurd (htk0.trans (hdt g hg hg4).symm) hne
    · omega

open Classical in
/-- After the acknowledgement of a DFS record the members that are not a designee in `DEC` are
the same one round later. -/
theorem TC.gc_Qeq {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hdr : TC.DfsRec R t c) (hA : TC.Acked R t c) :
    Finset.univ.filter (fun j => IsMember R (t + 1) j ∧ ¬ ((decode (R.lt (t + 1) j).reg).stage = 4 ∧
      (decode (R.lt (t + 1) j).reg).dnew = R.lab j + 1)) =
    Finset.univ.filter (fun j => IsMember R t j ∧ ¬ ((decode (R.lt t j).reg).stage = 4 ∧
      (decode (R.lt t j).reg).dnew = R.lab j + 1)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hnd⟩
    have hxt : IsMember R t x := by
      by_contra hn
      have hx1 : (R.lt t x).mem.data.val = 1 := by
        have := h.basic.2.1 x
        have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
        unfold IsMember at hn; omega
      exact TC.gc_novac h c hdr hA x hx1 hx
    refine ⟨hxt, fun ⟨hx4, hxd⟩ => ?_⟩
    by_cases hk : (decode (R.lt (t + 1) x).reg).stage = 4
    · obtain ⟨-, hrec, -⟩ := TC.gc_k4 h x hxt hx4 hx hk
      exact hnd ⟨hk, by rw [(TC.rg_decRec hrec).2.2.1]; exact hxd⟩
    · rcases (TC.gc_e h x hxt hx4 (fun _ => hk)).2.2.2 with ⟨-, -, -, hne⟩ | ⟨hn, -⟩
      · exact hne hxd
      · exact hn hx
  · rintro ⟨hxt, hnd⟩
    have hx : IsMember R (t + 1) x := by
      by_contra hn
      have hx4 := TC.gc_left h x hxt hn
      rcases (TC.gc_e h x hxt hx4 (fun hm => absurd hm hn)).2.2.2 with ⟨hm, -⟩ | ⟨-, hd⟩
      · exact hn hm
      · exact hnd ⟨hx4, hd⟩
    refine ⟨hx, fun ⟨hx4', hxd⟩ => ?_⟩
    by_cases hx4 : (decode (R.lt t x).reg).stage = 4
    · obtain ⟨-, hrec, -⟩ := TC.gc_k4 h x hxt hx4 hx hx4'
      exact hnd ⟨hx4, by rw [← (TC.rg_decRec hrec).2.2.1]; exact hxd⟩
    · exact TC.gc_nofresh h c hdr hA x hxt hx4 hx4'

open Classical in
/-- A DFS record not acknowledged at `t` but acknowledged one round later: every member at `t`
was in `DEC` (the owner acknowledged in round `t`; as in `TC.dsync_succ`). -/
theorem TC.gc_allS4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c i : Fin k)
    (hdr : TC.DfsRec R t c) (hAt : ¬ TC.Acked R t c) (hA : TC.Acked R (t + 1) i)
    (hpi : R.pos (t + 1) i = R.pos t c)
    (hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t c).reg).head)
    (het : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t c).reg).dtgt) :
    ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 4 := by
  obtain ⟨hc, hc4, hc0, hck⟩ := hdr
  have h34 : ∀ b, IsMember R t b → (decode (R.lt t b).reg).stage = 3 ∨
      (decode (R.lt t b).reg).stage = 4 := by
    intro b hb
    by_contra hcn
    push Not at hcn
    apply hAt
    intro o _ hlo _
    exact h.sync.2 c o hc hc4 hc0 hck ⟨b, hb, hcn.1, hcn.2⟩ hlo
  have hAt0 := hAt
  unfold TC.Acked at hAt
  push Not at hAt
  obtain ⟨o, hpo, hlo, hro, hto⟩ := hAt
  have hk6' : (decode (R.lt t c).reg).dkind = 1 ∨ (decode (R.lt t c).reg).dkind = 2 ∨
      (decode (R.lt t c).reg).dkind = 3 ∨ (decode (R.lt t c).reg).dkind = 6 := by omega
  have hS : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4 ∧ ∃ S : Finset (Fin k),
      S.card = (decode (R.lt t g).reg).gsz ∧
      ∀ b ∈ S, IsMember R t b ∧ (decode (R.lt t b).reg).stage = 4 := by
    rcases hro with ho1 | hom
    · obtain ⟨hp, hr, htk, -⟩ := TC.st_srun R h o ho1
      rcases htk with htk | hS
      · exfalso; apply hto
        have := hA o (by rw [hp, hpi]; exact hpo) (by rw [hhd]; exact hlo)
          (by rcases hr with e | e
              · exact Or.inl e
              · right; right; exact e)
        rw [← htk, this, het]
      · exact hS
    · obtain ⟨ho0, hoh⟩ := h.grp.1 c o hc hc4 hc0 hk6' hAt0 hom hpo
      have hagO : (decode (R.lt t o).reg).stage = 4 →
          (decode (R.lt t o).reg).dtgt = (decode (R.lt t c).reg).dtgt := by
        intro ho4
        exact (TC.rg_decRec (h.sync.1 o c hom ho4 hc hc4)).2.2.2.1
      rcases TC.st_run R h o hom ho0 (h34 o hom) with ⟨ho4, -, hAo, -⟩ |
        ⟨hro', hpo', -, -, hst', hs3, hs4, hfr⟩
      · exfalso
        have := hAo o rfl (by rw [hoh]; exact hlo) (Or.inr hom)
        exact hto (this.trans (hagO ho4))
      · have back : (decode (R.lt (t + 1) o).reg).tick = (decode (R.lt t o).reg).tick →
            False := by
          intro htk
          apply hto
          have := hA o (by rw [hpo', hpi]; exact hpo) (by rw [hhd]; exact hlo)
            (Or.inr (by unfold IsMember; rw [hro']; exact hom))
          rw [← htk, this, het]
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
              have := h.mode.2.1 c hc hc0 (by omega) o hlo
              omega
        · obtain ⟨-, -, -, htk⟩ := hs4 ho4
          rcases htk with htk | ⟨-, S, hS, hSm⟩
          · exact absurd htk back
          · exact ⟨o, hom, ho4, S, hS, hSm⟩
  obtain ⟨g, hg, hg4, S, hS, hSm⟩ := hS
  have hcard : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rw [(h.count c ⟨hc, hc4, hc0, hck⟩).2 hAt0]
    exact ((h.group.2.1 g c hg hc hg4 hc4).1).symm
  intro b hb
  have hbS := TC.st_sub_all R t S (fun c hc => (hSm c hc).1) (by omega) b hb
  exact (hSm b hbS).2

set_option maxHeartbeats 1000000 in
open Classical in
/-- **A DFS record not acknowledged at `t`**, held at `t + 1` by `i` (kept or a vacating helper). -/
theorem TC.gc_cb {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c i : Fin k)
    (hdr : TC.DfsRec R t c) (hnA : ¬ TC.Acked R t c)
    (hG : TC.GEq (decode (R.lt (t + 1) i).reg) (decode (R.lt t c).reg))
    (hrec : decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t c).reg))
    (hp : R.pos (t + 1) i = R.pos t c) :
    (TC.Acked R (t + 1) i →
      (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧ (decode (R.lt (t + 1) j).reg).stage = 4 ∧
          (decode (R.lt (t + 1) j).reg).dnew ≠ R.lab j + 1)).card +
        (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧
          (decode (R.lt (t + 1) j).reg).stage ≠ 4)).card =
      (decode (R.lt (t + 1) i).reg).dG) ∧
    (¬ TC.Acked R (t + 1) i →
      (Finset.univ.filter (fun j => IsMember R (t + 1) j)).card =
        (decode (R.lt (t + 1) i).reg).gsz) := by
  obtain ⟨hc, hc4, hc0, hck⟩ := hdr
  have hdr : TC.DfsRec R t c := ⟨hc, hc4, hc0, hck⟩
  obtain ⟨-, hne, -, -⟩ := h.basic
  have hsett : ∀ x, ¬ IsMember R t x → (R.lt t x).mem.data.val = 1 := fun x hx => by
    have := hne x
    have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
    unfold IsMember at hx; omega
  have hrc := TC.rg_decRec hrec
  have noexec : ∀ x, IsMember R t x → (decode (R.lt t x).reg).stage = 4 →
      IsMember R (t + 1) x ∧ (decode (R.lt (t + 1) x).reg).stage = 4 := by
    intro x hx hx4
    by_contra hn
    obtain ⟨-, hack, -⟩ := TC.gc_e h x hx hx4 (fun hm h4 => hn ⟨hm, h4⟩)
    exact hnA (TC.gc_atr h c x hdr hx hx4
      (hack ((h.group.2.1 x c hx hc hx4 hc4).2.1.trans hc0)))
  have hkeepM : ∀ x, IsMember R t x → IsMember R (t + 1) x := by
    intro x hx
    by_contra hn
    exact hn (noexec x hx (TC.gc_left h x hx hn)).1
  have hvac : ∀ x, IsMember R (t + 1) x → ¬ IsMember R t x →
      (R.lt t x).mem.data.val = 1 ∧ (R.lt (t + 1) x).mem.data.val = 3 ∧
      R.lab x = (decode (R.lt t c).reg).head ∧ (decode (R.lt (t + 1) x).reg).stage = 4 ∧
      decRec (decode (R.lt (t + 1) x).reg) = decRec (decode (R.lt t c).reg) ∧
      TC.Acked R (t + 1) i := by
    intro x hx hxt
    have x1 := hsett x hxt
    obtain ⟨x3, xs4, -⟩ := TC.gc_h h x x1 hx
    obtain ⟨g, hg, -, -, hgh, hg4, -⟩ := TC.st_vrun R h x x1 x3
    have hlx : R.lab x = (decode (R.lt t c).reg).head :=
      hgh.symm.trans (h.group.2.1 g c hg hc hg4 hc4).2.2.1
    have xrec := TC.st_vrec R h x x1 x3 c hc hc4
    refine ⟨x1, x3, hlx, xs4, xrec, fun o _ hlo _ => ?_⟩
    have hox : o = x := R.hlab (by rw [hlo, hG.2.2.1, hlx])
    rw [hox, TC.gc_vtk h x x1 x3, (TC.rg_decRec xrec).2.2.2.1, hrc.2.2.2.1]
  refine ⟨fun hA' => ?_, fun hnA' => ?_⟩
  swap
  · have hset : Finset.univ.filter (fun j => IsMember R (t + 1) j) =
        Finset.univ.filter (fun j => IsMember R t j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_contra hxt
        exact hnA' (hvac x hx hxt).2.2.2.2.2
      · exact hkeepM x
    rw [hset, (h.count c hdr).2 hnA, hG.1]
  have hhd : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t c).reg).head := hG.2.2.1
  have het : (decode (R.lt (t + 1) i).reg).dtgt = (decode (R.lt t c).reg).dtgt := hrc.2.2.2.1
  have hallS4 := TC.gc_allS4 h c i hdr hnA hA' hp hhd het
  have hnA0 := hnA
  unfold TC.Acked at hnA
  push Not at hnA
  obtain ⟨o, hpo, hlo, hro, hto⟩ := hnA
  have hall : ∀ y, IsMember R t y → R.pos t y = R.pos t c ∧ (decode (R.lt t y).reg).stage = 4 ∧
      (decode (R.lt t y).reg).mode = 0 ∧ (decode (R.lt t y).reg).head = R.lab o :=
    fun y hy => ⟨(h.dpos c hdr).1 y hy (hallS4 y hy), hallS4 y hy,
      ((h.group.2.1 y c hy hc (hallS4 y hy) hc4).2.1).trans hc0,
      ((h.group.2.1 y c hy hc (hallS4 y hy) hc4).2.2.1).trans hlo.symm⟩
  have hM2 := h.recd.2 c o hc hc4 hc0 hpo hlo hro hto
  have hd1 := TC.gc_dd1 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  have hd2 := TC.gc_dd2 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  have hd3 := TC.gc_dd3 (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  have hdv := TC.gc_ddv (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  have hvk := TC.st_vac (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
  have hsown : (R.lt t o).mem.data.val = 1 → _ := fun ho1 => TC.gc_sown h c o hc ho1 hpo hto hall
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t o)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz = X
    at hM2 hd1 hd2 hd3 hdv hvk hsown
  have ek := congrArg Reg.dkind hM2
  have en := congrArg Reg.dnew hM2
  have eG := congrArg Reg.dG hM2
  simp only [withDec] at ek en eG
  -- the owner vacates exactly on `X.vac`
  have hV : (X.vac = true → (R.lt t o).mem.data.val = 1 ∧ (R.lt (t + 1) o).mem.data.val = 3) ∧
      (X.vac = false → ∀ x, IsMember R (t + 1) x → IsMember R t x) := by
    rcases hro with ho1 | hom
    · have hsr := hsown ho1
      obtain ⟨hpo', hr', -⟩ := TC.st_srun R h o ho1
      constructor
      · intro hv
        rcases hr' with e | e
        · exfalso
          have hch : (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt t o).reg).tick := by
            intro htk'
            apply hto
            have := hA' o (by rw [hpo', hp]; exact hpo) (by rw [hhd]; exact hlo) (Or.inl e)
            rw [← htk', this, het]
          rw [hsr.2 e hch] at hv
          exact Bool.false_ne_true hv
        · exact ⟨ho1, e⟩
      · intro hv x hx
        by_contra hxt
        obtain ⟨-, hx3, hlx, -⟩ := hvac x hx hxt
        have hxo : x = o := R.hlab (hlx.trans hlo.symm)
        rw [hxo] at hx3
        rw [hsr.1 hx3] at hv
        exact Bool.false_ne_true hv.symm
    · have h13 := h.mode.2.1 c hc hc0 (by omega) o hlo
      have ho3 : (R.lt t o).mem.data.val = 3 := by unfold IsMember at hom; omega
      have hdep := h.hdep o ho3
      have hvf : X.vac = false := by
        cases hv : X.vac
        · rfl
        · exfalso
          have := hdv hv
          change (decode (R.lt t o).reg).dep = 0 at this
          omega
      constructor
      · intro hv; rw [hvf] at hv; exact absurd hv Bool.false_ne_true
      · intro _ x hx
        by_contra hxt
        obtain ⟨hx1, -, hlx, -⟩ := hvac x hx hxt
        have hxo : x = o := R.hlab (hlx.trans hlo.symm)
        rw [hxo] at hx1
        omega
  have hcardM : (Finset.univ.filter (fun j => IsMember R (t + 1) j)).card =
      (decode (R.lt t c).reg).gsz + b2n X.vac := by
    cases hv : X.vac
    · have hset : Finset.univ.filter (fun j => IsMember R (t + 1) j) =
          Finset.univ.filter (fun j => IsMember R t j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hV.2 hv x, hkeepM x⟩
      rw [hset, (h.count c hdr).2 hnA0]
      simp [b2n]
    · obtain ⟨ho1, ho3⟩ := hV.1 hv
      have hset : Finset.univ.filter (fun j => IsMember R (t + 1) j) =
          insert o (Finset.univ.filter (fun j => IsMember R t j)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          by_cases hxt : IsMember R t x
          · exact Or.inr hxt
          · exact Or.inl (R.hlab ((hvac x hx hxt).2.2.1.trans hlo.symm))
        · rintro (rfl | hxt)
          · exact Or.inr ho3
          · exact hkeepM x hxt
      have hon : o ∉ Finset.univ.filter (fun j => IsMember R t j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold IsMember; omega
      rw [hset, Finset.card_insert_of_notMem hon, (h.count c hdr).2 hnA0]
      simp [b2n]
  have hrecAll : ∀ x, IsMember R (t + 1) x → (decode (R.lt (t + 1) x).reg).stage = 4 ∧
      (decode (R.lt (t + 1) x).reg).dnew = (decode (R.lt t c).reg).dnew := by
    intro x hx
    by_cases hxt : IsMember R t x
    · obtain ⟨hx', h4⟩ := noexec x hxt (hallS4 x hxt)
      obtain ⟨-, hr, -⟩ := TC.gc_k4 h x hxt (hallS4 x hxt) hx' h4
      refine ⟨h4, ?_⟩
      rw [(TC.rg_decRec hr).2.2.1]
      exact (TC.rg_decRec (h.sync.1 x c hxt (hallS4 x hxt) hc hc4)).2.2.1
    · obtain ⟨-, -, -, h4, hr, -⟩ := hvac x hx hxt
      exact ⟨h4, (TC.rg_decRec hr).2.2.1⟩
  have hB : (Finset.univ.filter (fun j => IsMember R (t + 1) j ∧
      (decode (R.lt (t + 1) j).reg).stage ≠ 4)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hx.2 (hrecAll x hx.1).1
  have hAeq : Finset.univ.filter (fun j => IsMember R (t + 1) j ∧
      (decode (R.lt (t + 1) j).reg).stage = 4 ∧ (decode (R.lt (t + 1) j).reg).dnew ≠ R.lab j + 1) =
      (Finset.univ.filter (fun j => IsMember R (t + 1) j)).filter
        (fun j => (decode (R.lt t c).reg).dnew ≠ R.lab j + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, -, hd⟩
      exact ⟨hx, by rw [← (hrecAll x hx).2]; exact hd⟩
    · rintro ⟨hx, hd⟩
      exact ⟨hx, (hrecAll x hx).1, by rw [(hrecAll x hx).2]; exact hd⟩
  rw [hB, add_zero, hAeq, hrc.2.2.2.2.1, eG]
  have hb2 : b2n X.vac ≤ 1 := by cases X.vac <;> simp [b2n]
  rcases hck with k1 | k2 | k3
  · have hk : X.kind = 1 := ek ▸ k1
    obtain ⟨n0, g0⟩ := hd1 hk
    have hvf : X.vac = false := by
      cases hv : X.vac
      · rfl
      · exfalso; rcases hvk hv with e | e <;> omega
    rw [Finset.filter_true_of_mem (fun x _ => by rw [en, n0]; omega), hcardM, hvf, g0]
    simp [b2n]
  · have hk : X.kind = 2 := ek ▸ k2
    obtain ⟨j, hj, hjd⟩ := TC.gc_des h c o hc hc4 hc0 k2 hpo hlo hro hto
      (fun y hy => ⟨(hall y hy).1, (hall y hy).2.1⟩)
    have hfe : (Finset.univ.filter (fun j => IsMember R (t + 1) j)).filter
        (fun j => (decode (R.lt t c).reg).dnew ≠ R.lab j + 1) =
        (Finset.univ.filter (fun j => IsMember R (t + 1) j)).erase j := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hd⟩
        exact ⟨fun hxj => hd (by rw [hjd, hxj]), hx⟩
      · rintro ⟨hxj, hx⟩
        exact ⟨hx, fun he => hxj (R.hlab (by omega))⟩
    have hjM : j ∈ Finset.univ.filter (fun j => IsMember R (t + 1) j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkeepM j hj
    have hpos : 0 < (decode (R.lt t c).reg).gsz := by
      rw [← (h.count c hdr).2 hnA0]
      exact Finset.card_pos.mpr ⟨j, by simpa using hj⟩
    rw [hfe, Finset.card_erase_of_mem hjM, hcardM, hd2 hk]
    omega
  · have hk : X.kind = 3 := ek ▸ k3
    obtain ⟨n0, g0⟩ := hd3 hk
    rw [Finset.filter_true_of_mem (fun x _ => by rw [en, n0]; omega), hcardM, g0]

open Classical in
/-- **`DecCountOk` at round `t + 1`.** -/
theorem TC.gc_count {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (_hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (_hinit : InitState R t0) (_ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DecCountOk R (t + 1) := by
  intro i hdr
  obtain ⟨hi, hi4, hi0, hik⟩ := hdr
  obtain ⟨-, hne, -, -⟩ := h.basic
  by_cases hit : IsMember R t i
  · by_cases hit4 : (decode (R.lt t i).reg).stage = 4
    · obtain ⟨hG, hrec, hp⟩ := TC.gc_k4 h i hit hit4 hi hi4
      have hdr : TC.DfsRec R t i := ⟨hit, hit4, by rw [← hG.2.1]; exact hi0,
        by rw [← (TC.rg_decRec hrec).1]; exact hik⟩
      by_cases hAt : TC.Acked R t i
      · refine ⟨fun _ => ?_, fun hn => absurd (TC.gc_ackP h i hdr hAt hi hi4) hn⟩
        have e1 := TC.gc_split2 R (t + 1)
        have e0 := TC.gc_split2 R t
        rw [TC.gc_Qeq h i hdr hAt] at e1
        have := (h.count i hdr).1 hAt
        rw [(TC.rg_decRec hrec).2.2.2.2.1]
        omega
      · exact TC.gc_cb h i i hdr hAt hG hrec hp
    · obtain ⟨-, hG, hcase⟩ := TC.gc_f h i hit hit4 hi4
      have hi0t : (decode (R.lt t i).reg).mode = 0 := by rw [← hG.2.1]; exact hi0
      have hi3 : (decode (R.lt t i).reg).stage = 3 := by
        rcases hcase with ⟨e, -⟩ | ⟨-, hm, -⟩
        · exact e
        · exact absurd hi0t hm
      obtain ⟨hnA, -⟩ := TC.st_fresh R h i hit hi0t hi3 hi4
      refine ⟨fun hA => absurd hA hnA, fun _ => ?_⟩
      obtain ⟨o, -, -, -, hcard, -⟩ := TC.st_frec R h i hit hi0t hi3 hi4
      obtain ⟨hall, hnAll⟩ := TC.st_fresh0 R h i hit hi0t hi3 hi4
      have hset : Finset.univ.filter (fun j => IsMember R (t + 1) j) =
          Finset.univ.filter (fun j => IsMember R t j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          by_contra hxt
          have hx1 : (R.lt t x).mem.data.val = 1 := by
            have := hne x
            have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
            unfold IsMember at hxt; omega
          obtain ⟨hx3, -⟩ := TC.gc_h h x hx1 hx
          obtain ⟨-, hV⟩ := TC.st_vall R h x hx1 hx3
          exact hit4 (hV i hit).1
        · intro hxt
          by_contra hx
          have hx4 := TC.gc_left h x hxt hx
          obtain ⟨-, hack, -⟩ := TC.gc_e h x hxt hx4 (fun hm => absurd hm hx)
          exact hnAll x hxt hx4 (hack (hall x hxt).2.1)
      rw [hset, hcard, hG.1]
  · have hi1 : (R.lt t i).mem.data.val = 1 := by
      have := hne i
      have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
      unfold IsMember at hit; omega
    obtain ⟨hi3, -, g2, hg2, hg24, hG2, -⟩ := TC.gc_h h i hi1 hi
    obtain ⟨g, hg, hgp, hg0, hgh, hg4, htk, -⟩ := TC.st_vrun R h i hi1 hi3
    have hrec := TC.st_vrec R h i hi1 hi3 g hg hg4
    have hdr : TC.DfsRec R t g := ⟨hg, hg4, hg0, by rw [← (TC.rg_decRec hrec).1]; exact hik⟩
    have hnA : ¬ TC.Acked R t g := TC.ta_notAcked R t g i hgp.symm hgh.symm (Or.inl hi1) htk
    have hG : TC.GEq (decode (R.lt (t + 1) i).reg) (decode (R.lt t g).reg) :=
      hG2.trans (h.group.2.1 g2 g hg2 hg hg24 hg4)
    exact TC.gc_cb h g i hdr hnA hG hrec ((TC.st_srun R h i hi1).1.trans hgp.symm)

/-- **`GroupOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. Members agree on gsz/mode/head/carry; executed members carry the recorded fields; gsz = number of members. -/
theorem TC.group_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.GroupOk R (t + 1) := by
  exact TC.gc_group R hroot hinit ht h

/-- **`DecCountOk` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1`. The member count during a DFS decision. -/
theorem TC.count_succ_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DecCountOk R (t + 1) := by
  exact TC.gc_count R hroot hinit ht h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
