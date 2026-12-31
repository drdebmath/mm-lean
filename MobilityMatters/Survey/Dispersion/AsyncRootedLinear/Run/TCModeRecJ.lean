module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCRecM2
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeHead

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, `OwnMode` J1 and J2 after one round (hub task 3844 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: owners at Retrace members' nodes and targets of recorded Retrace moves (kinds 4/5) at round `t + 1`, with their carried siblings.  Piece of `TC.mode_rec_succ`
(`Run/TCModeRec.lean`), from the 31-field certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`; fields 29-31 added 15 Dec
05:45 for the #3853 fragments: `h.tgt` (no move record through a loop port) and `TC.retDes_exec` (an executed
member at a Retrace target is not its designee)).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnMode` J1 and J2 hold at round `t + 1` | `TC.mode_rec_j` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| (helpers) shapes of one step of a member (`TC.RjV`, `TC.rj_step`, `TC.rj_exec`, `TC.rj_ret`), `decideRet` (`TC.rj_dret`, `TC.rj_dret_perm`), one round of a member (`TC.rj_mem`), persistence of settled and pending agents (`TC.rj_setStays`, `TC.rj_pendStays`, `TC.rj_wit`), agreement of Retrace decisions (`TC.rj_dret_eq`, `TC.rj_tm`), co-location (`TC.rj_co`), the cases (`TC.rj_kj2`, `TC.rj_fj2`, `TC.rj_j1`, `TC.rj_j2`) | `TC.rj_*` | PROVED |

Proof.  A member `i` at `t + 1` in Retrace mode was a member at `t` (a settled agent that becomes
a helper is in DFS mode, `TC.rj_set_mem`).  One round of `i` (`TC.rj_mem`) keeps its light, settles
it, keeps it in DFS mode, carries out a recorded move, or records a fresh Retrace decision.
* J1, kept light: J1 at `t` gives the owner `a`; a settled `a` stays settled since every DFS record is
  acknowledged (`SyncOk`, `StopOk`: `TC.rj_C2`), a pending `a` settles or stays pending.
* J1, a Retrace move: J2 at `t`; the third disjunct is excluded since `i` executed only with no
  stage-`0` member at its node; no DFS record exists beside a Retrace record (`GroupOk`, `TC.rj_C1`).
* J1, a DFS forward move into Retrace mode (kind `2`, `ShapeOk`): I10 at `t` gives the designee `a`
  with home the target; `Acked` (the execution condition) and `DecSyncOk`, `DfsPosOk`, `HomesOk` make
  `a` settled or pending; the DFS records stand at the old node, not at the target (`TgtOk`).
* J2, kept record: J2 at `t`; a designated stage-`0` member either keeps its light or decides the same
  record (`RetRecOk`, `RetGrpOk`, `decideRet` ignores the order of the members).
* J2, fresh record with a Retrace record at the node: the fresh record is that record (`RetRecOk`).
* J2, fresh record otherwise: every member stands at the node or is pending (`TC.rj_co`, by counting
  with `GroupOk`, `RetGrpOk`, `RetDesOk`, `DecCountOk`); the target is the child at port `last - 1`
  or `carry - 1` (`OwnTree` I4, `CarryOk`, I3) or the parent (I3, its carried sibling by I5), and a
  helper at the node is the designee of the record (`decideRet` finds it, unique by `HomesOk`).

Imports: `TraversalCertificateDefs`, `TCTreeStep`, `TCRecM2`, `TCModeHead` (lemma files of the
certificate, no row proof file).

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The owner condition under which a DFS-mode member executes. -/
def TC.rjOwn (me : View) (os : List View) : Prop :=
  (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧ o.r.tick = me.r.dtgt) ∨
    (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true))

/-- **The shapes of one step of a member**, for the Retrace records. -/
def TC.RjV (_deg : ℕ) (_revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  out = ⟨me.role, me.r, none⟩ ∨ out.role = 1 ∨
  (out.reg.mode = me.r.mode ∧ (me.r.mode ≠ 0 → (me.r.stage = 4 ∧ me.r.dkind = 1) ∨ me.r.stage = 2)) ∨
  (me.r.stage = 4 ∧ me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ me.lab + 1 ≠ me.r.dnew ∧ out.role = me.role ∧
    out.move = some me.r.dport ∧ out.reg.stage = 0 ∧ out.reg.mode = me.r.dmode ∧
    out.reg.carry = me.r.dcarry ∧ (me.r.mode = 0 → TC.rjOwn me os) ∧
    (me.r.mode ≠ 0 → ∀ v ∈ (me :: os).filter isMem, v.r.stage ≠ 0)) ∨
  (me.r.mode ≠ 0 ∧ me.r.stage = 0 ∧
    (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length = me.r.gsz ∧
    ∃ o ∈ me :: os, o.role = 1 ∧ out = ⟨me.role, withDec me.r
      (decideRet o ((me :: os).filter isMem) me.r.mode me.r.carry me.r.gsz), none⟩)

theorem TC.rj_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hown : me.r.mode = 0 → TC.rjOwn me os)
    (hemp : me.r.mode ≠ 0 → ∀ v ∈ (me :: os).filter isMem, v.r.stage ≠ 0) :
    TC.RjV deg revN me os (execute me) := by
  unfold TC.RjV execute
  simp only []
  split_ifs with h1 h6 hd
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => Or.inl ⟨hs, by simpa using h1⟩⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, by simpa using h1, by simpa using h6,
      by simpa using hd, rfl, rfl, rfl, rfl, rfl, hown, hemp⟩)))

theorem TC.rj_ret (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hm : me.r.mode ≠ 0)
    (h2 : me.r.stage ≠ 2) :
    stepMember deg revN me os = ⟨me.role, me.r, none⟩ ∨
    (me.r.stage = 0 ∧
      (((me :: os).filter isMem).filter (fun v => [0, 4].contains v.r.stage)).length = me.r.gsz ∧
      ∃ o ∈ me :: os, o.role = 1 ∧ stepMember deg revN me os =
        ⟨me.role, withDec me.r (decideRet o ((me :: os).filter isMem) me.r.mode me.r.carry me.r.gsz),
          none⟩) ∨
    (me.r.stage = 4 ∧
      (((me :: os).filter isMem).filter (fun v => [0].contains v.r.stage)).isEmpty = true ∧
      stepMember deg revN me os = execute me) := by
  have e2 : (me.r.stage == 2) = false := by simpa using h2
  have e0 : (me.r.mode == 0) = false := by simpa using hm
  unfold stepMember
  dsimp only
  simp only [e2, e0, Bool.false_eq_true, ite_false]
  split
  · exact Or.inl rfl
  · rename_i o hf
    have ho : o ∈ me :: os ∧ o.role = 1 := by
      have h1 := List.mem_of_find?_eq_some hf
      rw [List.mem_filter] at h1
      exact ⟨h1.1, by simpa using h1.2⟩
    split
    · rename_i hs
      split_ifs with hc
      · exact Or.inr (Or.inl ⟨hs, by simpa using hc, o, ho.1, ho.2, rfl⟩)
      · exact Or.inl rfl
    · rename_i hs
      split_ifs with hc
      · exact Or.inr (Or.inr ⟨hs, hc, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inl rfl

theorem TC.rj_empty {ms : List View} (h : (ms.filter (fun v => [0].contains v.r.stage)).isEmpty = true) :
    ∀ v ∈ ms, v.r.stage ≠ 0 := by
  intro v hv h0
  rw [List.isEmpty_iff, List.filter_eq_nil_iff] at h
  exact h v hv (by simp [h0])

set_option maxHeartbeats 1000000 in
/-- Every step of a member has one of the shapes `TC.RjV`. -/
theorem TC.rj_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.RjV deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · have hw := (TC.mh_walk deg revN me os h2).2.1
    simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inr (Or.inr (Or.inl ⟨hw, fun _ => Or.inr h2⟩))
  by_cases h0 : me.r.mode = 0
  · have bor : ∀ out : Out, out.reg.mode = me.r.mode → TC.RjV deg revN me os out :=
      fun out hm => Or.inr (Or.inr (Or.inl ⟨hm, fun h => absurd h0 h⟩))
    rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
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
        | exact TC.rj_exec _ _ _ _ hS (fun _ => Or.inl (TC.mh_own_some ‹_› ‹_›)) (fun h => absurd h0 h)
        | exact TC.rj_exec _ _ _ _ hS (fun _ => Or.inr (TC.mh_find_none ‹_›)) (fun h => absurd h0 h)
        | exact bor _ rfl
        | exact bor _ (TC.mh_oreg_mode _ _ _ _ _)
        | exact bor _ (by simp [push, TC.mh_setS_mode, h0])
  · rcases TC.rj_ret deg revN me os h0 h2 with hk | ⟨hs, hl, o, ho, hr, he⟩ | ⟨hs, he, hx⟩
    · rw [hk]; exact Or.inl rfl
    · rw [he]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, hs, hl, o, ho, hr, rfl⟩)))
    · rw [hx]
      exact TC.rj_exec _ _ _ _ hs (fun h => absurd h h0) (fun _ => TC.rj_empty he)

/-- The decisions of `decideRet`. -/
theorem TC.rj_dret (o : View) (ms : List View) (mode carry G : ℕ) :
    ((decideRet o ms mode carry G).kind = 4 ∨ (decideRet o ms mode carry G).kind = 5 ∨
      (decideRet o ms mode carry G).kind = 6) ∧
    ((decideRet o ms mode carry G).kind = 4 →
      (decideRet o ms mode carry G).port + 1 = (if mode == 1 then o.r.last else carry) ∧
      (decideRet o ms mode carry G).mode' = 1 ∧
      ((∃ v ∈ ms, v.role = 3 ∧ v.r.par = o.lab + 1 ∧ v.r.pAt = (decideRet o ms mode carry G).port) →
        ∃ v ∈ ms, v.role = 3 ∧ v.r.par = o.lab + 1 ∧
          v.r.pAt = (decideRet o ms mode carry G).port ∧
          (decideRet o ms mode carry G).new = v.lab + 1)) ∧
    ((decideRet o ms mode carry G).kind = 5 →
      0 < o.r.par ∧ (decideRet o ms mode carry G).port = o.r.pPort ∧
      (decideRet o ms mode carry G).mode' = 2 ∧ (decideRet o ms mode carry G).carry' = o.r.sib ∧
      ((∃ v ∈ ms, v.role = 3 ∧ v.lab + 1 = o.r.par) →
        (decideRet o ms mode carry G).new = o.r.par)) := by
  unfold decideRet
  dsimp only
  generalize hW : (if mode == 1 then o.r.last else carry) = W
  by_cases hw : 0 < W
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
    dsimp only
    refine ⟨Or.inl rfl, fun _ => ⟨by omega, rfl, ?_⟩, fun h => absurd h (by decide)⟩
    rintro ⟨v, hv, h3, hp, ha⟩
    cases hf : List.find? (fun h : View => h.r.par == o.lab + 1 && h.r.pAt == W - 1)
        (List.filter (fun h : View => h.role == 3) ms) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      have := hf v (List.mem_filter.mpr ⟨hv, by simp [h3]⟩)
      simp [hp, ha] at this
    | some w =>
      have hw' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      rw [List.mem_filter] at hw'
      simp only [Bool.and_eq_true, beq_iff_eq] at hq hw'
      exact ⟨w, hw'.1, hw'.2, hq.1, hq.2, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
    by_cases h2 : o.r.par = 0
    · have : (o.r.par == 0) = true := by simpa using h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
      exact ⟨Or.inr (Or.inr rfl), fun h => by simp at h, fun h => by simp at h⟩
    · have : (o.r.par == 0) = false := by simpa using h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [this]))]
      dsimp only
      refine ⟨Or.inr (Or.inl rfl), fun h => absurd h (by decide), fun _ => ⟨by omega, rfl, rfl, rfl, ?_⟩⟩
      rintro ⟨v, hv, h3, hp⟩
      cases hf : List.find? (fun h : View => h.lab + 1 == o.r.par)
          (List.filter (fun h : View => h.role == 3) ms) with
      | none =>
        exfalso
        rw [List.find?_eq_none] at hf
        have := hf v (List.mem_filter.mpr ⟨hv, by simp [h3]⟩)
        simp [hp] at this
      | some w =>
        have hq := List.find?_some hf
        simp only [beq_iff_eq] at hq
        simp [hq]

/-- `decideRet` ignores the order of the members, under unique labels and unique helper
parent records. -/
theorem TC.rj_dret_perm (o : View) {ms1 ms2 : List View} (hp : ms1.Perm ms2)
    (hu1 : ∀ v ∈ ms1, ∀ w ∈ ms1, v.lab = w.lab → v = w)
    (hu2 : ∀ v ∈ ms1, ∀ w ∈ ms1, v.role = 3 → w.role = 3 → 0 < v.r.par → v.r.par = w.r.par →
      v.r.pAt = w.r.pAt → v = w) (mode carry G : ℕ) :
    decideRet o ms1 mode carry G = decideRet o ms2 mode carry G := by
  have key : ∀ q : View → Bool, (∀ x ∈ ms1.filter (fun h => h.role == 3),
      ∀ y ∈ ms1.filter (fun h => h.role == 3), q x = true → q y = true → x = y) →
      (ms1.filter (fun h => h.role == 3)).find? q = (ms2.filter (fun h => h.role == 3)).find? q := by
    intro q hq
    have hp' := hp.filter (fun h => h.role == 3)
    cases h1 : (ms1.filter (fun h => h.role == 3)).find? q with
    | none =>
      symm
      rw [List.find?_eq_none] at h1 ⊢
      intro x hx
      exact h1 x (hp'.mem_iff.mpr hx)
    | some x =>
      have hx1 := List.mem_of_find?_eq_some h1
      have hq1 := List.find?_some h1
      cases h2 : (ms2.filter (fun h => h.role == 3)).find? q with
      | none =>
        rw [List.find?_eq_none] at h2
        exact absurd hq1 (by simp [h2 x (hp'.mem_iff.mp hx1)])
      | some y =>
        have hy := hp'.mem_iff.mpr (List.mem_of_find?_eq_some h2)
        rw [hq y hy x hx1 (List.find?_some h2) hq1]
  have e1 : ∀ p, (ms1.filter (fun h => h.role == 3)).find?
      (fun h => h.r.par == o.lab + 1 && h.r.pAt == p) =
      (ms2.filter (fun h => h.role == 3)).find? (fun h => h.r.par == o.lab + 1 && h.r.pAt == p) := by
    intro p
    apply key
    intro x hx y hy hqx hqy
    rw [List.mem_filter] at hx hy
    simp only [Bool.and_eq_true, beq_iff_eq] at hqx hqy hx hy
    exact hu2 x hx.1 y hy.1 hx.2 hy.2 (by omega) (by omega) (by omega)
  have e2 : (ms1.filter (fun h => h.role == 3)).find? (fun h => h.lab + 1 == o.r.par) =
      (ms2.filter (fun h => h.role == 3)).find? (fun h => h.lab + 1 == o.r.par) := by
    apply key
    intro x hx y hy hqx hqy
    rw [List.mem_filter] at hx hy
    simp only [beq_iff_eq] at hqx hqy
    exact hu1 x hx.1 y hy.1 (by omega)
  unfold decideRet
  simp only [e1, e2]

theorem TC.rj_fin (D kk : ℕ) (r : Reg) :
    (finish D kk r).stage = min r.stage (kk + D + 8) ∧ (finish D kk r).mode = min r.mode (kk + D + 8) ∧
    (finish D kk r).carry = min r.carry (kk + D + 8) ∧ (finish D kk r).gsz = min r.gsz (kk + D + 8) ∧
    (finish D kk r).dkind = min r.dkind (kk + D + 8) ∧ (finish D kk r).dport = min r.dport (kk + D + 8) ∧
    (finish D kk r).dnew = min r.dnew (kk + D + 8) ∧ (finish D kk r).dmode = min r.dmode (kk + D + 8) ∧
    (finish D kk r).dcarry = min r.dcarry (kk + D + 8) := by
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.rj_fin_rec (D kk : ℕ) (r : Reg) :
    decRec (finish D kk r) = (decRec r).map (fun x => min x (kk + D + 8)) := by
  unfold finish
  rw [sh_decRec_clamp, sh_decRec_kk]

theorem TC.rj_withDec_rec (r r' : Reg) (d : Dec) : decRec (withDec r d) = decRec (withDec r' d) := rfl

theorem TC.rj_wd_mode (r : Reg) (d : Dec) : (withDec r d).mode = r.mode := rfl


/-! ## Facts of one round -/

theorem TC.rj_bd {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    ∀ x ∈ (decode (R.lt t c).reg).toList, x ≤ k + D + 8 := by
  have := sh_run_selfOk R t c
  rw [h.basic.1 c] at this
  exact this

theorem TC.rj_os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k)
    (v : View) (hv : v ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) :
    ∃ j, R.pos t j = R.pos t i ∧ v = viewOf (R.lt t j) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨i, rfl, rfl⟩
  · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t i v hv
    exact ⟨a, hpa, rfl⟩

theorem TC.rj_set_uniq {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {o1 o2 : Fin k}
    (h1 : (R.lt t o1).mem.data.val = 1) (h2 : (R.lt t o2).mem.data.val = 1)
    (hp : R.pos t o1 = R.pos t o2) : o1 = o2 :=
  h.homes.1 o1 o2 (Or.inl h1) (Or.inl h2) (by rw [← h.tree.1 o1 h1, ← h.tree.1 o2 h2]; exact hp)

theorem TC.rj_help_uniq {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {c1 c2 : Fin k}
    (h1 : (R.lt t c1).mem.data.val = 3) (h2 : (R.lt t c2).mem.data.val = 3)
    (hp : 0 < (decode (R.lt t c1).reg).par)
    (he : (decode (R.lt t c1).reg).par = (decode (R.lt t c2).reg).par)
    (ha : (decode (R.lt t c1).reg).pAt = (decode (R.lt t c2).reg).pAt) : c1 = c2 := by
  obtain ⟨a1, hl1, -, hh1, -⟩ := h.tree.2.2.1 c1 (Or.inr (Or.inl h1)) hp
  obtain ⟨a2, hl2, -, hh2, -⟩ := h.tree.2.2.1 c2 (Or.inr (Or.inl h2)) (by omega)
  obtain rfl : a1 = a2 := R.hlab (by omega)
  exact h.homes.1 c1 c2 (Or.inr (Or.inl h1)) (Or.inr (Or.inl h2)) (by rw [hh1, hh2, ha])

theorem TC.rj_perm {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {i j : Fin k} (hi : IsMember R t i) (hj : IsMember R t j) (hp : R.pos t j = R.pos t i) :
    (TC.msAt R t j).Perm (TC.msAt R t i) := by
  apply Multiset.coe_eq_coe.mp
  unfold TC.msAt
  rw [TC.rm_local_coe R t j isMem ((TC.isMem_viewOf _).mpr hj),
    TC.rm_local_coe R t i isMem ((TC.isMem_viewOf _).mpr hi), hp]

/-- Two members at one node compute the same Retrace decision. -/
theorem TC.rj_dret_eq {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (o : View) {i j : Fin k}
    (hi : IsMember R t i) (hj : IsMember R t j) (hp : R.pos t j = R.pos t i) (mode carry G : ℕ) :
    decideRet o (TC.msAt R t j) mode carry G = decideRet o (TC.msAt R t i) mode carry G := by
  apply TC.rj_dret_perm o (TC.rj_perm R t hi hj hp)
  · intro v hv w hw hl
    obtain ⟨y, -, -, rfl⟩ := TC.rm_member_at R t j v hv
    obtain ⟨z, -, -, rfl⟩ := TC.rm_member_at R t j w hw
    rw [TC.rm_lab, TC.rm_lab] at hl
    rw [R.hlab hl]
  · intro v hv w hw h3 h3' hpar he ha
    obtain ⟨y, -, -, rfl⟩ := TC.rm_member_at R t j v hv
    obtain ⟨z, -, -, rfl⟩ := TC.rm_member_at R t j w hw
    rw [TC.rj_help_uniq h h3 h3' hpar he ha]

theorem TC.rj_set_vac (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : (stepSettled deg revN me os).role ≠ 1) :
    ∃ g0 ∈ os, isMem g0 = true ∧ g0.r.mode = 0 ∧ g0.r.head = me.lab ∧ g0.r.stage = 4 ∧
      me.r.tick ≠ g0.r.dtgt := by
  revert h1
  unfold stepSettled
  simp only []
  split
  · intro h; exact absurd rfl h
  · rename_i g0 hg
    split_ifs with hc hv
    · intro _
      have hm := List.mem_of_mem_head? hg
      rw [List.mem_filter] at hm
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc hm
      exact ⟨g0, hm.1, hm.2.1.1, hm.2.1.2, hm.2.2, hc.2, hc.1.2⟩
    · intro h; exact absurd rfl h
    · intro h; exact absurd rfl h

/-- **A settled agent stays settled** when no open DFS decision of its own group stands at its
node. -/
theorem TC.rj_setStays {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (h1 : (R.lt t a).mem.data.val = 1)
    (hc : ∀ g, IsMember R t g → R.pos t g = R.pos t a → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).mode = 0 → (decode (R.lt t g).reg).head = R.lab a →
      (decode (R.lt t a).reg).tick = (decode (R.lt t g).reg).dtgt) :
    (R.lt (t + 1) a).mem.data.val = 1 := by
  by_cases ha : a ∈ R.act t
  swap
  · rw [(R.hidle t a ha).2]; exact h1
  obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t a ha (h.basic.1 a) (h.basic.2.1 a)
  have hstep : stepSettled (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t a)).role = 1 from h1]
  rw [hrol]
  by_contra hne
  rw [← hstep] at hne
  obtain ⟨g0, hg, hm, hmd, hhd, hs, htk⟩ := TC.rj_set_vac _ _ _ _ hne
  obtain ⟨g, -, hpg, rfl⟩ := TC.tk_os_mem R t a g0 hg
  rw [TC.rm_lab] at hhd
  exact htk (hc g ((TC.isMem_viewOf _).mp hm) hpg hs hmd hhd)

/-- **A pending designated agent settles or stays pending.** -/
theorem TC.rj_pendStays {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (hP : TC.Pending R t a) :
    (R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a := by
  have hsc := TC.rj_bd h a
  by_cases ha : a ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t a ha
    right; unfold TC.Pending IsMember; rw [hl]; exact hP
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t a ha (h.basic.1 a) (h.basic.2.1 a)
  obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
  obtain ⟨hm, hs4, hdn, hk⟩ := hP
  have hstep : stepMember (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) = out := by
    rw [← hout]
    rcases hm with h2 | h3
    · simp only [step, show (viewOf (R.lt t a)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t a)).role = 3 from h3]
  have eV : viewOf (R.lt t a) = ⟨R.lab a, (R.lt t a).mem.data.val, decode (R.lt t a).reg⟩ := by
    simp [viewOf, ARun.label_eq R t a]
  have hM := TC.tk_stepMember (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
    (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a))
  rw [hstep, eV] at hM
  unfold TC.TsM at hM
  dsimp only at hM
  have hB1 : (decode (R.lt t a).reg).dnew ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have hB2 : (decode (R.lt t a).reg).dkind ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  rcases hM with ⟨-, -, -, hc'⟩ | hk' | ⟨hk', -, -⟩ | ⟨hs0, -⟩ | ⟨hs3, -⟩ | ⟨hs3, -⟩ |
    ⟨-, -, -, hro, -, hst, -, hdk, hdn', -⟩
  · exfalso; omega
  · subst hk'
    right
    have hreg : decode (R.lt (t + 1) a).reg = decode (R.lt t a).reg := by
      rw [hdec]; exact TC.tk_fin_self (h.basic.1 a) hsc
    unfold TC.Pending IsMember
    rw [hreg, hrol]
    exact ⟨hm, hs4, hdn, hk⟩
  · subst hk'; left; rw [hrol]
  · omega
  · omega
  · omega
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsMember; rw [hrol, hro]; exact hm
    · rw [e_stage, hst]; omega
    · rw [e_dnew, hdn']; omega
    · rw [e_dkind, hdk]; omega

theorem TC.rj_carry {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k) {m cy : ℕ}
    (hc : TC.CarryOk R t a m cy) : TC.CarryOk R (t + 1) a m cy := by
  intro hm hcy
  obtain ⟨c, hT, hp, ha⟩ := hc hm hcy
  obtain ⟨k1, -, e1, e2, -⟩ := TC.tree_keep R hroot hinit ht h c hT
  exact ⟨c, k1, by rw [e1]; exact hp, by rw [e2]; exact ha⟩

/-- **A witness of `J1`/`J2` for one round.** -/
theorem TC.rj_wit {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k) {m cy : ℕ}
    (hT : TC.TreeAg R t a)
    (hs : (R.lt t a).mem.data.val = 1 → (R.lt (t + 1) a).mem.data.val = 1)
    (hsp : (R.lt t a).mem.data.val = 1 ∨ TC.Pending R t a) (hc : TC.CarryOk R t a m cy) :
    TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a = home a ∧
      ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a) ∧
      TC.CarryOk R (t + 1) a m cy := by
  obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hT
  refine ⟨k1, k7, ?_, TC.rj_carry hroot hinit ht h a hc⟩
  rcases hsp with h1 | hP
  · exact Or.inl (hs h1)
  · exact TC.rj_pendStays h a hP

/-- A settled agent that is a member one round later is in DFS mode. -/
theorem TC.rj_set_mem {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (h1 : (R.lt t i).mem.data.val = 1) (hM : IsMember R (t + 1) i) :
    (decode (R.lt (t + 1) i).reg).mode = 0 := by
  by_cases ha : i ∈ R.act t
  swap
  · exfalso; unfold IsMember at hM; rw [(R.hidle t i ha).2] at hM; omega
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
  have hstep : stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t i)).role = 1 from h1]
  have hS := TC.tk_settled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
    (fun h0 => (h.root i (by rw [← TC.rm_lab R t i]; exact h0)).2) (TC.bs_os_lab R t i)
  rw [hstep] at hS
  obtain ⟨-, -, hro⟩ := hS
  have h3 : out.role = 3 := by
    unfold IsMember at hM; rw [hrol] at hM
    rcases hro with e | ⟨e, -⟩ <;> omega
  have hmd := (TC.mh_settled _ _ _ _ (by rw [hstep]; exact h3)).2.1
  rw [hstep] at hmd
  rw [hdec, (TC.rj_fin D k out.reg).2.1, hmd]
  simp


set_option maxHeartbeats 1000000 in
/-- **One round of a member**, for the Retrace records: kept, settled, in DFS mode, arrived
by a recorded move, or a fresh Retrace decision. -/
theorem TC.rj_mem {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) :
    (decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg ∧
      (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i) ∨
    (R.lt (t + 1) i).mem.data.val = 1 ∨
    ((decode (R.lt t i).reg).mode = 0 ∧ (decode (R.lt (t + 1) i).reg).mode = 0) ∨
    ((decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ R.lab i + 1 ≠ (decode (R.lt t i).reg).dnew ∧
      (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧
      R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport ∧
      (decode (R.lt (t + 1) i).reg).stage = 0 ∧
      (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).dmode ∧
      (decode (R.lt (t + 1) i).reg).carry = (decode (R.lt t i).reg).dcarry ∧
      ((decode (R.lt t i).reg).mode = 0 → TC.Acked R t i) ∧
      ((decode (R.lt t i).reg).mode ≠ 0 → ∀ j, IsMember R t j → R.pos t j = R.pos t i →
        (decode (R.lt t j).reg).stage ≠ 0)) ∨
    ((decode (R.lt t i).reg).mode ≠ 0 ∧ (decode (R.lt t i).reg).stage = 0 ∧
      (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i ∧
      ∃ o, (R.lt t o).mem.data.val = 1 ∧ R.pos t o = R.pos t i ∧
        (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
          (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true)).card =
          (decode (R.lt t i).reg).gsz ∧
        (decode (R.lt (t + 1) i).reg).stage = 4 ∧
        (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
        decRec (decode (R.lt (t + 1) i).reg) =
          (decRec (withDec (decode (R.lt t i).reg) (decideRet (viewOf (R.lt t o)) (TC.msAt R t i)
            (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
            (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8))) := by
  have hsc := TC.rj_bd h i
  by_cases ha : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i ha
    exact Or.inl ⟨by rw [hl], by rw [hl], hp⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i ha (h.basic.1 i) (h.basic.2.1 i)
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hi with h2 | h3
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h2]
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h3]
  have hV := TC.rj_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
  rw [hstep] at hV
  obtain ⟨f_st, f_md, f_ca, -, -, -, -, -, -⟩ := TC.rj_fin D k out.reg
  have hlab := TC.rm_lab R t i
  have hB : ∀ x ∈ (decode (R.lt t i).reg).toList, min x (k + D + 8) = x :=
    fun x hx => min_eq_left (hsc x hx)
  rcases hV with hk | h1 | ⟨hmo, hb⟩ | ⟨hs4, hk1, hk6, hdn, hro, hmv, hst, hmd, hca, hown, hemp⟩ |
    ⟨hm0, hs0, hlen, o, ho, hor, he⟩
  · subst hk
    exact Or.inl ⟨by rw [hdec]; exact TC.tk_fin_self (h.basic.1 i) hsc, hrol,
      by rw [hpos]; rfl⟩
  · exact Or.inr (Or.inl (hrol.trans h1))
  · right; right; left
    have hm0 : (decode (R.lt t i).reg).mode = 0 := by
      by_contra hm
      rcases hb hm with ⟨hs, hd⟩ | hs2
      · have := (h.deck i hi hs).2.1 hm
        change (decode (R.lt t i).reg).dkind = 1 at hd
        omega
      · have := h.shape.2.2.2.2.2.1 i hi hm
        change (decode (R.lt t i).reg).stage = 2 at hs2
        omega
    refine ⟨hm0, ?_⟩
    rw [hdec, f_md, hmo]
    change min (decode (R.lt t i).reg).mode _ = 0
    rw [hm0]; simp
  · right; right; right; left
    change (decode (R.lt t i).reg).stage = 4 at hs4
    change (decode (R.lt t i).reg).dkind ≠ 1 at hk1
    change (decode (R.lt t i).reg).dkind ≠ 6 at hk6
    rw [hlab] at hdn
    refine ⟨hs4, hk1, hk6, hdn, hrol.trans hro, by rw [hpos, hmv]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdec, f_st, hst]; simp
    · rw [hdec, f_md, hmd]; exact hB (decode (R.lt t i).reg).dmode (by simp [Reg.toList])
    · rw [hdec, f_ca, hca]; exact hB (decode (R.lt t i).reg).dcarry (by simp [Reg.toList])
    · intro hm0 o hpo hlo hro'
      rcases hown hm0 with ⟨ov, hov, hl, -, htk⟩ | hno
      · obtain ⟨j, -, rfl⟩ := TC.rj_os R t i ov hov
        rw [TC.rm_lab] at hl
        change R.lab j = (decode (R.lt t i).reg).head at hl
        obtain rfl : j = o := R.hlab (hl.trans hlo.symm)
        exact htk
      · refine absurd ⟨by rw [TC.rm_lab]; exact hlo, ?_⟩ (hno _ (TC.rm_mem_view R t i o hpo))
        rcases hro' with h1 | hm'
        · simp [viewOf, h1]
        · simp [(TC.isMem_viewOf _).mpr hm']
    · intro hm j hj hpj
      exact hemp hm (viewOf (R.lt t j))
        (List.mem_filter.mpr ⟨TC.rm_mem_view R t i j hpj, (TC.isMem_viewOf _).mpr hj⟩)
  · right; right; right; right
    obtain ⟨j, hpj, rfl⟩ := TC.rj_os R t i o ho
    change (decode (R.lt t i).reg).mode ≠ 0 at hm0
    change (decode (R.lt t i).reg).stage = 0 at hs0
    have hq : (isMem (viewOf (R.lt t i)) && [0, 4].contains (viewOf (R.lt t i)).r.stage) = true := by
      rw [(TC.isMem_viewOf _).mpr hi]
      change (true && [0, 4].contains (decode (R.lt t i).reg).stage) = true
      rw [hs0]; rfl
    have hc := congrArg Multiset.card (TC.rm_local_coe R t i
      (fun v => isMem v && [0, 4].contains v.r.stage) hq)
    rw [List.filter_filter, List.filter_congr (fun x _ => Bool.and_comm ([0, 4].contains x.r.stage) (isMem x))] at hlen
    rw [Multiset.coe_card, Multiset.card_map, Finset.card_val, hlen] at hc
    have eR : (viewOf (R.lt t i)).r = decode (R.lt t i).reg := rfl
    rw [eR] at he
    refine ⟨hm0, hs0, by rw [hrol, he]; rfl, by rw [hpos, he]; rfl, j, hor, hpj, hc.symm, ?_, ?_, ?_⟩
    · rw [hdec, f_st, he]; simp only [withDec]; omega
    · rw [hdec, f_md, he]
      dsimp only
      rw [TC.rj_wd_mode]
      exact hB (decode (R.lt t i).reg).mode (by simp [Reg.toList])
    · rw [hdec, he, TC.rj_fin_rec]
      unfold TC.msAt
      rfl


/-- With a Retrace member in stage `DEC`, no member holds a DFS decision. -/
theorem TC.rj_C1 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {c : Fin k}
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0) (a : Fin k) :
    ∀ g, IsMember R t g → R.pos t g = R.pos t a → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).mode = 0 → (decode (R.lt t g).reg).head = R.lab a →
      (decode (R.lt t a).reg).tick = (decode (R.lt t g).reg).dtgt := by
  intro g hg _ hsg hmg _
  exfalso
  have := (h.group.2.1 g c hg hc hsg hs).2.1
  omega

/-- With a Retrace member in stage `0`, every DFS decision is acknowledged. -/
theorem TC.rj_C2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {j : Fin k}
    (hj : IsMember R t j) (hs : (decode (R.lt t j).reg).stage = 0)
    (hm : (decode (R.lt t j).reg).mode ≠ 0) (a : Fin k) :
    ∀ g, IsMember R t g → R.pos t g = R.pos t a → (decode (R.lt t g).reg).stage = 4 →
      (decode (R.lt t g).reg).mode = 0 → (decode (R.lt t g).reg).head = R.lab a →
      (decode (R.lt t a).reg).tick = (decode (R.lt t g).reg).dtgt := by
  intro g hg _ hsg hmg hhg
  rcases (h.deck g hg hsg).1 hmg with k1 | k2 | k3 | k6
  · exact h.sync.2 g a hg hsg hmg (Or.inl k1) ⟨j, hj, by omega, by omega⟩ hhg.symm
  · exact h.sync.2 g a hg hsg hmg (Or.inr (Or.inl k2)) ⟨j, hj, by omega, by omega⟩ hhg.symm
  · exact h.sync.2 g a hg hsg hmg (Or.inr (Or.inr k3)) ⟨j, hj, by omega, by omega⟩ hhg.symm
  · exact absurd (h.stop g hg hsg hmg k6 j hj).2.1 hm

open Classical in
theorem TC.rj_memS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i j : Fin k) :
    j ∈ Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true) ↔
    R.pos t j = R.pos t i ∧ IsMember R t j ∧
      ((decode (R.lt t j).reg).stage = 0 ∨ (decode (R.lt t j).reg).stage = 4) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, TC.isMem_viewOf]
  change _ ∧ _ ∧ ([0, 4].contains (decode (R.lt t j).reg).stage) = true ↔ _
  constructor
  · rintro ⟨hp, hm, hc⟩
    refine ⟨hp, hm, ?_⟩
    simpa using hc
  · rintro ⟨hp, hm, hc⟩
    refine ⟨hp, hm, ?_⟩
    rcases hc with e | e <;> rw [e] <;> rfl

open Classical in
/-- **Co-location for a Retrace decision**: a Retrace member in stage `0` whose node holds as many
members in stages `0`/`4` as its group size, with no Retrace record at its node, stands with every
member, except a pending designated one. -/
theorem TC.rj_co {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hm : (decode (R.lt t i).reg).mode ≠ 0)
    (hcnt : (Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
      (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true)).card =
      (decode (R.lt t i).reg).gsz)
    (hF2 : ∀ c, IsMember R t c → (decode (R.lt t c).reg).stage = 4 →
      (decode (R.lt t c).reg).mode ≠ 0 → R.pos t c ≠ R.pos t i) :
    ∀ j, IsMember R t j → (R.pos t j = R.pos t i ∧ (decode (R.lt t j).reg).stage ≠ 4) ∨
      TC.Pending R t j := by
  have memS := TC.rj_memS R t i
  by_cases hall : ∀ c, IsMember R t c → (decode (R.lt t c).reg).stage ≠ 4
  · have hM := h.group.2.2.2 hall i hi
    have hsub : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
        (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true) ⊆
        Finset.univ.filter (fun j => IsMember R t j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((memS j).mp hj).2.1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hM, hcnt])
    intro j hj
    have hjS := (memS j).mp (by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    exact Or.inl ⟨hjS.1, hall j hj⟩
  obtain ⟨c, hc, hsc⟩ : ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 := by
    by_contra hne
    exact hall (fun c hc hs => hne ⟨c, hc, hs⟩)
  by_cases hmc : (decode (R.lt t c).reg).mode = 0
  · -- a DFS record: the group has executed a forward move into Retrace mode
    rcases (h.deck c hc hsc).1 hmc with k1 | k2 | k3 | k6
    rotate_right
    · exact absurd (h.stop c hc hsc hmc k6 i hi).2.1 hm
    all_goals
      have k123 : (decode (R.lt t c).reg).dkind = 1 ∨ (decode (R.lt t c).reg).dkind = 2 ∨
          (decode (R.lt t c).reg).dkind = 3 := by omega
      have hDR : TC.DfsRec R t c := ⟨hc, hsc, hmc, k123⟩
      have hA : TC.Acked R t c := fun o _ hlo _ =>
        h.sync.2 c o hc hsc hmc k123 ⟨i, hi, by omega, by omega⟩ hlo
      obtain ⟨-, hg, hmd, -⟩ := h.dsync.2 c hDR hA i hi (by omega)
      obtain ⟨-, hdm1, hdm2⟩ := h.shape.2.2.2.2.1 c hc hsc hmc
      have hk2 : (decode (R.lt t c).reg).dkind = 2 := by
        by_contra hne; have := hdm2 hne; omega
      have hTg := h.tgt c hc hsc (Or.inl hk2)
      have hP2 : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage ≠ 4 →
          R.pos t j = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport := by
        intro j hj hsj
        have := ((h.dpos c hDR).2 hA j hj hsj).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((decode (R.lt t c).reg).dkind = 1) by omega))] at this
        exact this
      have hPi := hP2 i hi (by omega)
      have hSQ : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
          (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true) =
          Finset.univ.filter (fun j => IsMember R t j ∧ (decode (R.lt t j).reg).stage ≠ 4) := by
        ext j
        rw [memS j, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hj, hs⟩
          refine ⟨Finset.mem_univ _, hj, fun h4 => hTg ?_⟩
          rw [← hPi, ← hp]
          exact (h.dpos c hDR).1 j hj h4
        · rintro ⟨-, hj, hs⟩
          exact ⟨(hP2 j hj hs).trans hPi.symm, hj, Or.inl (h.dsync.2 c hDR hA j hj hs).1⟩
      have hcount := (h.count c hDR).1 hA
      rw [← hSQ, hcnt, hg] at hcount
      have hP4 := Finset.card_eq_zero.mp (by omega : (Finset.univ.filter (fun j => IsMember R t j ∧
        (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dnew ≠ R.lab j + 1)).card = 0)
      intro j hj
      by_cases hsj : (decode (R.lt t j).reg).stage = 4
      · right
        have hdn : (decode (R.lt t j).reg).dnew = R.lab j + 1 := by
          by_contra hne
          have : j ∈ Finset.univ.filter (fun j => IsMember R t j ∧
              (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).dnew ≠ R.lab j + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hsj, hne⟩
          rw [hP4] at this
          exact absurd this (Finset.notMem_empty _)
        have hag := h.sync.1 j c hj hsj hc hsc
        simp only [decRec, List.cons.injEq] at hag
        exact ⟨hj, hsj, hdn, Or.inl (hag.1.trans hk2)⟩
      · exact Or.inl ⟨(hP2 j hj hsj).trans hPi.symm, hsj⟩
  · -- a Retrace record at another node
    have hk := (h.deck c hc hsc).2.1 hmc
    have hRG := h.retg c hc hsc hmc hk
    have hpne := hF2 c hc hsc hmc
    rcases hRG.2.1 i hi (by omega) with ⟨-, hg, hmd, -, -, hp⟩ | ⟨-, -, -, -, -, hp⟩
    swap
    · exact absurd hp.symm hpne
    have hk45 : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 := by
      rcases hk with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · have := (h.rstop c hc hsc hmc e).2.1; omega
    have hsub : Finset.univ.filter (fun j => R.pos t j = R.pos t i ∧
        (isMem (viewOf (R.lt t j)) && [0, 4].contains (viewOf (R.lt t j)).r.stage) = true) ⊆
        Finset.univ.filter (fun j => IsMember R t j ∧
          R.lab j + 1 ≠ (decode (R.lt t c).reg).dnew) := by
      intro j hj
      obtain ⟨hp, hjm, -⟩ := (memS j).mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm, fun e => hpne ?_⟩
      rw [← hp]
      exact (h.rdes c j hc hsc hmc hk hjm e).symm
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hRG.2.2, hcnt, hg])
    have inS : ∀ j, IsMember R t j → R.lab j + 1 ≠ (decode (R.lt t c).reg).dnew →
        R.pos t j = R.pos t i := by
      intro j hj hne
      have : j ∈ Finset.univ.filter (fun j => IsMember R t j ∧
          R.lab j + 1 ≠ (decode (R.lt t c).reg).dnew) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hne⟩
      rw [← heq] at this
      exact ((memS j).mp this).1
    intro j hj
    by_cases e : R.lab j + 1 = (decode (R.lt t c).reg).dnew
    · right
      have ec : R.lab c + 1 = (decode (R.lt t c).reg).dnew := by
        by_contra hne
        exact hpne (inS c hc hne)
      obtain rfl : j = c := R.hlab (by omega)
      exact ⟨hc, hsc, ec.symm, Or.inr hk45⟩
    · exact Or.inl ⟨inS j hj e, fun h4 => hpne ((hRG.1 j hj h4).symm.trans (inS j hj e))⟩


theorem TC.rj_rec_bd {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    (decRec (decode (R.lt t c).reg)).map (fun x => min x (k + D + 8)) =
      decRec (decode (R.lt t c).reg) :=
  sh_map_min_self _ _ (fun x hx => TC.rj_bd h c x (sh_decRec_sub _ x hx))

set_option maxHeartbeats 1000000 in
/-- **A kept Retrace record** (`J2` for a member whose record is the record of `c` at `t`). -/
theorem TC.rj_kj2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc : IsMember R t c) (hs : (decode (R.lt t c).reg).stage = 4)
    (hm : (decode (R.lt t c).reg).mode ≠ 0)
    (hk : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5) (i : Fin k)
    (hp : R.pos (t + 1) i = R.pos t c)
    (hrec : decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t c).reg)) :
    ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
        TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport ∧
      ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a ∨
        (IsMember R (t + 1) a ∧ (decode (R.lt (t + 1) a).reg).stage = 0 ∧
          (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 ∧ R.pos (t + 1) a = R.pos (t + 1) i)) ∧
      TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode
        (decode (R.lt (t + 1) i).reg).dcarry := by
  have hr := hrec
  simp only [decRec, List.cons.injEq] at hr
  obtain ⟨-, ep, en, -, -, -, em, ec, -⟩ := hr
  rw [hp, ep, em, ec, en]
  obtain ⟨a, hT, hh, hsp, hca⟩ := h.mode.2.2.2.2 c hc hm hs hk
  obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hT
  refine ⟨a, k1, k7.trans hh, ?_, TC.rj_carry hroot hinit ht h a hca⟩
  rcases hsp with h1 | hP | ⟨ha, has, hdn, hpa⟩
  · exact Or.inl (TC.rj_setStays h a h1 (TC.rj_C1 h hc hs hm a))
  · rcases TC.rj_pendStays h a hP with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have hkk : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 ∨
      (decode (R.lt t c).reg).dkind = 6 := hk.elim Or.inl (fun e => Or.inr (Or.inl e))
  rcases (h.retg c hc hs hm hkk).2.1 a ha (by omega) with ⟨-, -, -, -, -, hpx⟩ | ⟨-, hg, hmd, hcar, -, -⟩
  · exact absurd (hpx.symm.trans hpa) (h.tgt c hc hs (Or.inr (Or.inr hk)))
  rcases TC.rj_mem h a ha with ⟨eK, eR, eP⟩ | e1 | ⟨em0, -⟩ | ⟨hs4', -⟩ |
    ⟨-, -, eR, -, o, ho1, hpo, -, est, -, erec⟩
  · right; right
    exact ⟨by unfold IsMember; rw [eR]; exact ha, by rw [eK]; exact has, hdn, eP.trans hpa⟩
  · exact Or.inl e1
  · exact absurd (hmd.symm.trans em0) hm
  · omega
  · right; left
    have hRR := h.retr c o hc hs hm ⟨a, ha, has, hpa⟩ (hpo.trans hpa) ho1
    rw [hmd, hcar, hg, TC.rj_dret_eq h (viewOf (R.lt t o)) hc ha hpa,
      TC.rj_withDec_rec _ (decode (R.lt t c).reg), ← hRR, TC.rj_rec_bd h c] at erec
    simp only [decRec, List.cons.injEq] at erec
    obtain ⟨ek', -, en', -⟩ := erec
    refine ⟨by unfold IsMember; rw [eR]; exact ha, est, by rw [en']; exact hdn, ?_⟩
    rw [ek']
    exact Or.inr hk

set_option maxHeartbeats 1000000 in
/-- **Two members decide the same fresh Retrace record**: a stage-`0` member `c` at the node of a
member `i` that decides in this round decides the same record, or keeps its light. -/
theorem TC.rj_tm {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i c : Fin k)
    (hi : IsMember R t i) (hc : IsMember R t c) (hpc : R.pos t c = R.pos t i)
    (hs0 : (decode (R.lt t c).reg).stage = 0) (hmc : (decode (R.lt t c).reg).mode ≠ 0)
    (hg : (decode (R.lt t c).reg).gsz = (decode (R.lt t i).reg).gsz)
    (hmd : (decode (R.lt t c).reg).mode = (decode (R.lt t i).reg).mode)
    (hca : (decode (R.lt t c).reg).carry = (decode (R.lt t i).reg).carry) (o : Fin k)
    (ho1 : (R.lt t o).mem.data.val = 1) (hpo : R.pos t o = R.pos t i)
    (hrec : decRec (decode (R.lt (t + 1) i).reg) =
      (decRec (withDec (decode (R.lt t i).reg) (decideRet (viewOf (R.lt t o)) (TC.msAt R t i)
        (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8)))
    (hdn : (decode (R.lt (t + 1) i).reg).dnew = R.lab c + 1)
    (hk : (decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5)
    (hp : R.pos (t + 1) i = R.pos t i) :
    (R.lt (t + 1) c).mem.data.val = 1 ∨ TC.Pending R (t + 1) c ∨
      (IsMember R (t + 1) c ∧ (decode (R.lt (t + 1) c).reg).stage = 0 ∧
        (decode (R.lt (t + 1) i).reg).dnew = R.lab c + 1 ∧ R.pos (t + 1) c = R.pos (t + 1) i) := by
  rcases TC.rj_mem h c hc with ⟨eK, eR, eP⟩ | e1 | ⟨em0, -⟩ | ⟨hs4', -⟩ |
    ⟨-, -, eR, -, o', ho1', hpo', -, est, -, erec⟩
  · right; right
    exact ⟨by unfold IsMember; rw [eR]; exact hc, by rw [eK]; exact hs0, hdn,
      eP.trans (hpc.trans hp.symm)⟩
  · exact Or.inl e1
  · exact absurd em0 hmc
  · omega
  · right; left
    obtain rfl : o' = o := TC.rj_set_uniq h ho1' ho1 (hpo'.trans (hpc.trans hpo.symm))
    rw [hmd, hca, hg, TC.rj_dret_eq h (viewOf (R.lt t o')) hi hc hpc,
      TC.rj_withDec_rec _ (decode (R.lt t i).reg), ← hrec] at erec
    simp only [decRec, List.cons.injEq] at erec
    obtain ⟨ek', -, en', -⟩ := erec
    refine ⟨by unfold IsMember; rw [eR]; exact hc, est, by rw [en']; exact hdn, ?_⟩
    rw [ek']
    exact Or.inr hk


set_option maxHeartbeats 1000000 in
/-- **The target of a fresh Retrace record**, when the deciding member stands with every member
(`TC.rj_co`): a tree agent at the target, settled, pending, or a helper at the node designated
by the record. -/
theorem TC.rj_fin_wit {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hm : (decode (R.lt t i).reg).mode ≠ 0) (o : Fin k) (ho1 : (R.lt t o).mem.data.val = 1)
    (hpo : R.pos t o = R.pos t i)
    (hco : ∀ j, IsMember R t j → (R.pos t j = R.pos t i ∧ (decode (R.lt t j).reg).stage ≠ 4) ∨
      TC.Pending R t j)
    (hp : R.pos (t + 1) i = R.pos t i)
    (hrec : decRec (decode (R.lt (t + 1) i).reg) =
      (decRec (withDec (decode (R.lt t i).reg) (decideRet (viewOf (R.lt t o)) (TC.msAt R t i)
        (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8)))
    (hk : (decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5)
    (a : Fin k) (hT : TC.TreeAg R t a)
    (hh : home a = TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport)
    (hnew : IsMember R t a → R.pos t a = R.pos t i → (R.lt t a).mem.data.val = 3 →
      (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1)
    (hcar : TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode
      (decode (R.lt (t + 1) i).reg).dcarry) :
    ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
        TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport ∧
      ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a ∨
        (IsMember R (t + 1) a ∧ (decode (R.lt (t + 1) a).reg).stage = 0 ∧
          (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 ∧ R.pos (t + 1) a = R.pos (t + 1) i)) ∧
      TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode
        (decode (R.lt (t + 1) i).reg).dcarry := by
  obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hT
  refine ⟨a, k1, k7.trans hh, ?_, hcar⟩
  by_cases ha1 : (R.lt t a).mem.data.val = 1
  · exact Or.inl (TC.rj_setStays h a ha1 (TC.rj_C2 h hi hs0 hm a))
  have ha : IsMember R t a := by
    have := h.basic.2.1 a
    have hlt : (R.lt t a).mem.data.val < 4 := (R.lt t a).mem.data.isLt
    unfold IsMember; omega
  rcases hco a ha with ⟨hpa, hs4⟩ | hP
  swap
  · rcases TC.rj_pendStays h a hP with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have ha3 : (R.lt t a).mem.data.val = 3 := by
    rcases hT with e | e | e
    · exact absurd e ha1
    · exact e
    · exact absurd e.2.1 hs4
  obtain ⟨hg, hmd, -, hca⟩ := h.group.1 a i ha hi hs4 (by omega)
  have hsa : (decode (R.lt t a).reg).stage = 0 := by
    have := h.shape.2.2.2.2.2.1 a ha (by omega); omega
  exact (TC.rj_tm h i a hi ha hpa hsa (by omega) hg hmd hca o ho1 hpo hrec (hnew ha hpa ha3) hk hp)

set_option maxHeartbeats 2000000 in
/-- **`J2` for a fresh Retrace record** decided with every member at the node (`TC.rj_co`). -/
theorem TC.rj_fj2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hi : IsMember R t i) (hs0 : (decode (R.lt t i).reg).stage = 0)
    (hm : (decode (R.lt t i).reg).mode ≠ 0) (o : Fin k) (ho1 : (R.lt t o).mem.data.val = 1)
    (hpo : R.pos t o = R.pos t i)
    (hco : ∀ j, IsMember R t j → (R.pos t j = R.pos t i ∧ (decode (R.lt t j).reg).stage ≠ 4) ∨
      TC.Pending R t j)
    (hp : R.pos (t + 1) i = R.pos t i)
    (hrec : decRec (decode (R.lt (t + 1) i).reg) =
      (decRec (withDec (decode (R.lt t i).reg) (decideRet (viewOf (R.lt t o)) (TC.msAt R t i)
        (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry
        (decode (R.lt t i).reg).gsz))).map (fun x => min x (k + D + 8)))
    (hk : (decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) :
    ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
        TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport ∧
      ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a ∨
        (IsMember R (t + 1) a ∧ (decode (R.lt (t + 1) a).reg).stage = 0 ∧
          (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 ∧ R.pos (t + 1) a = R.pos (t + 1) i)) ∧
      TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode
        (decode (R.lt (t + 1) i).reg).dcarry := by
  have W := TC.rj_fin_wit hroot hinit ht h i hi hs0 hm o ho1 hpo hco hp hrec hk
  have hbo := TC.rj_bd h o
  have hbi := TC.rj_bd h i
  have hlo := TC.rm_lab R t o
  obtain ⟨DRk, DR4, DR5⟩ := TC.rj_dret (viewOf (R.lt t o)) (TC.msAt R t i)
    (decode (R.lt t i).reg).mode (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz
  have hr := hrec
  simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at hr
  obtain ⟨ek, ep, en, -, -, -, em, ec, -⟩ := hr
  generalize decideRet (viewOf (R.lt t o)) (TC.msAt R t i) (decode (R.lt t i).reg).mode
    (decode (R.lt t i).reg).carry (decode (R.lt t i).reg).gsz = d at DRk DR4 DR5 ek ep en em ec
  have hho : home o = R.pos t i := (h.tree.1 o ho1).symm.trans hpo
  obtain ⟨b, hTb, hhb, -, hcb⟩ := h.mode.2.2.2.1 i hi hm hs0
  obtain rfl : o = b := (h.homes.1 b o hTb (Or.inl ho1) (hhb.trans hho.symm)).symm
  have hd45 : d.kind = 4 ∨ d.kind = 5 := by omega
  have hmem : ∀ c, IsMember R t c → R.pos t c = R.pos t i → viewOf (R.lt t c) ∈ TC.msAt R t i :=
    fun c hc hpc => List.mem_filter.mpr ⟨TC.rm_mem_view R t i c hpc, (TC.isMem_viewOf _).mpr hc⟩
  rcases hd45 with hd4 | hd5
  · obtain ⟨hport, hm1, hfind⟩ := DR4 hd4
    obtain ⟨c, hTc, hpc, hpac⟩ : ∃ c, TC.TreeAg R t c ∧
        (decode (R.lt t c).reg).par = R.lab o + 1 ∧ (decode (R.lt t c).reg).pAt = d.port := by
      by_cases hm1' : (decode (R.lt t i).reg).mode = 1
      · have e : ((decode (R.lt t i).reg).mode == 1) = true := by simp [hm1']
        rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hport
        change d.port + 1 = (decode (R.lt t o).reg).last at hport
        obtain ⟨c, hTc, hpc, hpac⟩ := h.tree.2.2.2.1 o (Or.inl ho1) (by omega)
        exact ⟨c, hTc, hpc, by omega⟩
      · have e : ((decode (R.lt t i).reg).mode == 1) = false := by simpa using hm1'
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (((decode (R.lt t i).reg).mode == 1) = true) by simp [e]))] at hport
        have hm2 : (decode (R.lt t i).reg).mode = 2 := by
          have := (h.shape.2.2.2.2.2.2.2 i hi).1; omega
        obtain ⟨c, hTc, hpc, hpac⟩ := hcb hm2 (by omega)
        exact ⟨c, hTc, hpc, by omega⟩
    have hport' : (decode (R.lt (t + 1) i).reg).dport = d.port := by
      rw [ep]; apply min_eq_left
      by_cases hm1' : (decode (R.lt t i).reg).mode = 1
      · have e : ((decode (R.lt t i).reg).mode == 1) = true := by simp [hm1']
        rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hport
        have := hbo (decode (R.lt t o).reg).last (by simp [Reg.toList])
        change d.port + 1 = (decode (R.lt t o).reg).last at hport
        omega
      · have e : ((decode (R.lt t i).reg).mode == 1) = false := by simpa using hm1'
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (((decode (R.lt t i).reg).mode == 1) = true) by simp [e]))] at hport
        have := hbi (decode (R.lt t i).reg).carry (by simp [Reg.toList])
        omega
    obtain ⟨a', hla', -, hhc, -⟩ := h.tree.2.2.1 c hTc (by omega)
    obtain rfl : o = a' := R.hlab (by omega)
    refine W c hTc (by rw [hhc, hho, hpac, hport', hp]) ?_ ?_
    · intro hc hpc' hc3
      obtain ⟨v, hv, hv3, hvp, hva, hvn⟩ := hfind ⟨viewOf (R.lt t c), hmem c hc hpc', hc3,
        by rw [hlo]; exact hpc, hpac⟩
      obtain ⟨j, hj, -, rfl⟩ := TC.rm_member_at R t i v hv
      rw [hlo] at hvp
      have hvp' : (decode (R.lt t j).reg).par = R.lab o + 1 := hvp
      have hva' : (decode (R.lt t j).reg).pAt = d.port := hva
      have hjc : j = c := TC.rj_help_uniq h hv3 hc3 (by omega) (by omega) (by omega)
      subst hjc
      rw [en, hvn, TC.rm_lab]
      have := R.hlabk j
      omega
    · intro h2 _
      exfalso
      rw [em, hm1] at h2
      omega
  · obtain ⟨hpar, hport, hm2, hcar, hfind⟩ := DR5 hd5
    change 0 < (decode (R.lt t o).reg).par at hpar
    change d.port = (decode (R.lt t o).reg).pPort at hport
    change d.carry' = (decode (R.lt t o).reg).sib at hcar
    obtain ⟨a, hla, hra, -, hha⟩ := h.tree.2.2.1 o (Or.inl ho1) hpar
    have hport' : (decode (R.lt (t + 1) i).reg).dport = d.port := by
      rw [ep, hport]; exact min_eq_left (hbo _ (by simp [Reg.toList]))
    have hTa : TC.TreeAg R t a := by
      rcases hra with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    refine W a hTa (by rw [hha, hho, ← hport, hport', hp]) ?_ ?_
    · intro ha hpa ha3
      have hn := hfind ⟨viewOf (R.lt t a), hmem a ha hpa, ha3, by rw [TC.rm_lab]; exact hla⟩
      rw [en, hn]
      change min (decode (R.lt t o).reg).par _ = _
      have := R.hlabk a
      omega
    · intro _ hcy
      rw [ec, hcar] at hcy
      have hsb := hbo (decode (R.lt t o).reg).sib (by simp [Reg.toList])
      rw [min_eq_left hsb] at hcy
      have hca' : TC.CarryOk R t a 2 (decode (R.lt t o).reg).sib := by
        intro _ hcy'
        obtain ⟨c', hTc', hpar', hpat'⟩ := h.tree.2.2.2.2 o (Or.inl ho1) hcy'
        exact ⟨c', hTc', by rw [hpar']; exact hla.symm, hpat'⟩
      have := TC.rj_carry hroot hinit ht h a hca' rfl hcy
      rw [ec, hcar, min_eq_left hsb]
      exact this


set_option maxHeartbeats 2000000 in
/-- **`J1` at round `t + 1`.** -/
theorem TC.rj_j1 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
      (decode (R.lt (t + 1) i).reg).stage = 0 →
      ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a = R.pos (t + 1) i ∧
        ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a) ∧
        TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).mode
          (decode (R.lt (t + 1) i).reg).carry := by
  intro i hM hm hs
  by_cases h1 : (R.lt t i).mem.data.val = 1
  · exact absurd (TC.rj_set_mem h i h1 hM) hm
  have hi : IsMember R t i := by
    have := h.basic.2.1 i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember; omega
  rcases TC.rj_mem h i hi with ⟨eK, -, eP⟩ | e1 | ⟨-, em0⟩ |
    ⟨hs4, -, hk6, -, -, eP, -, emd, eca, hown, hemp⟩ | ⟨-, -, -, -, o, -, -, -, est, -⟩
  · rw [eK] at hm hs ⊢
    rw [eP]
    obtain ⟨a, hT, hh, hsp, hc⟩ := h.mode.2.2.2.1 i hi hm hs
    obtain ⟨w1, w2, w3, w4⟩ := TC.rj_wit hroot hinit ht h a hT
      (fun ha1 => TC.rj_setStays h a ha1 (TC.rj_C2 h hi hs hm a)) hsp hc
    exact ⟨a, w1, w2.trans hh, w3, w4⟩
  · exfalso; unfold IsMember at hM; omega
  · exact absurd em0 hm
  · rw [eP, emd, eca]
    rw [emd] at hm
    by_cases hm0 : (decode (R.lt t i).reg).mode = 0
    · -- a DFS forward move into Retrace mode
      obtain ⟨-, hdm1, hdm2⟩ := h.shape.2.2.2.2.1 i hi hs4 hm0
      have hk2 : (decode (R.lt t i).reg).dkind = 2 := by
        by_contra hne; exact hm (hdm2 hne)
      have hA := hown hm0
      have hDR : TC.DfsRec R t i := ⟨hi, hs4, hm0, Or.inr (Or.inl hk2)⟩
      have hTg := h.tgt i hi hs4 (Or.inl hk2)
      obtain ⟨a, -, hdn2, hor⟩ := h.mode.2.2.1 i hi hm0 hs4 (Or.inl hk2)
      rcases hor with ⟨hT, hhome⟩ | ⟨-, ha2, has3, -, -⟩
      swap
      · exfalso
        have := (h.dsync.2 i hDR hA a (Or.inl ha2) (by omega)).1
        omega
      have hsp : (R.lt t a).mem.data.val = 1 ∨ TC.Pending R t a := by
        by_cases ha1 : (R.lt t a).mem.data.val = 1
        · exact Or.inl ha1
        have ha : IsMember R t a := by
          have := h.basic.2.1 a
          have hlt : (R.lt t a).mem.data.val < 4 := (R.lt t a).mem.data.isLt
          unfold IsMember; omega
        right
        by_cases has4 : (decode (R.lt t a).reg).stage = 4
        · have hag := h.sync.1 a i ha has4 hi hs4
          simp only [decRec, List.cons.injEq] at hag
          exact ⟨ha, has4, by rw [hag.2.2.1]; exact hdn2 hk2, Or.inl (hag.1.trans hk2)⟩
        · exfalso
          obtain ⟨has0, -, hmda, -⟩ := h.dsync.2 i hDR hA a ha has4
          have hpa := ((h.dpos i hDR).2 hA a ha has4).1
          rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((decode (R.lt t i).reg).dkind = 1) by omega))] at hpa
          obtain ⟨b, hTb, hhb, hspb, -⟩ := h.mode.2.2.2.1 a ha (by rw [hmda]; exact hm) has0
          have hba : b = a := h.homes.1 b a hTb hT (hhb.trans (hpa.trans hhome.symm))
          rw [hba] at hspb
          rcases hspb with e | e
          · exact ha1 e
          · exact has4 e.2.1
      have hs : (R.lt t a).mem.data.val = 1 → (R.lt (t + 1) a).mem.data.val = 1 := fun ha1 =>
        TC.rj_setStays h a ha1 (fun g hg hpg hsg _ _ => absurd ((hhome.symm.trans
          (h.tree.1 a ha1).symm).trans (hpg.symm.trans ((h.dpos i hDR).1 g hg hsg))) hTg)
      obtain ⟨w1, w2, w3, -⟩ := TC.rj_wit hroot hinit ht h a hT hs hsp
        (m := 0) (cy := 0) (fun e => absurd e (by decide))
      exact ⟨a, w1, w2.trans hhome, w3, fun h2 _ => absurd h2 (by omega)⟩
    · -- a Retrace move
      have hk45 : (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5 := by
        rcases (h.deck i hi hs4).2.1 hm0 with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd e hk6
      obtain ⟨a, hT, hh, hsp, hc⟩ := h.mode.2.2.2.2 i hi hm0 hs4 hk45
      have hsp' : (R.lt t a).mem.data.val = 1 ∨ TC.Pending R t a := by
        rcases hsp with e | e | ⟨ha, has, -, hpa⟩
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd has (hemp hm0 a ha hpa)
      obtain ⟨w1, w2, w3, w4⟩ := TC.rj_wit hroot hinit ht h a hT
        (fun ha1 => TC.rj_setStays h a ha1 (TC.rj_C1 h hi hs4 hm0 a)) hsp' hc
      exact ⟨a, w1, w2.trans hh, w3, w4⟩
  · omega

set_option maxHeartbeats 2000000 in
/-- **`J2` at round `t + 1`.** -/
theorem TC.rj_j2 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    ∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
      (decode (R.lt (t + 1) i).reg).stage = 4 →
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) →
      ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
          TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport ∧
        ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a ∨
          (IsMember R (t + 1) a ∧ (decode (R.lt (t + 1) a).reg).stage = 0 ∧
            (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 ∧ R.pos (t + 1) a = R.pos (t + 1) i)) ∧
        TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode
          (decode (R.lt (t + 1) i).reg).dcarry := by
  intro i hM hm hs hk
  by_cases h1 : (R.lt t i).mem.data.val = 1
  · exact absurd (TC.rj_set_mem h i h1 hM) hm
  have hi : IsMember R t i := by
    have := h.basic.2.1 i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    unfold IsMember; omega
  rcases TC.rj_mem h i hi with ⟨eK, -, eP⟩ | e1 | ⟨-, em0⟩ | ⟨-, -, -, -, -, -, est, -⟩ |
    ⟨hm0, hs0, -, eP, o, ho1, hpo, hcnt, -, -, erec⟩
  · have hm' := hm; have hs' := hs; have hk' := hk
    rw [eK] at hm' hs' hk'
    exact TC.rj_kj2 hroot hinit ht h i hi hs' hm' hk' i eP (by rw [eK])
  · exfalso; unfold IsMember at hM; omega
  · exact absurd em0 hm
  · omega
  by_cases hF1 : ∃ c, IsMember R t c ∧ (decode (R.lt t c).reg).stage = 4 ∧
      (decode (R.lt t c).reg).mode ≠ 0 ∧ R.pos t c = R.pos t i
  · -- a Retrace record already stands at the node: the fresh record is that record
    obtain ⟨c, hc, hsc, hmc, hpc⟩ := hF1
    have hkc := (h.deck c hc hsc).2.1 hmc
    rcases (h.retg c hc hsc hmc hkc).2.1 i hi (by omega) with ⟨-, -, hmd, -, -, hpx⟩ |
      ⟨-, hg, hmd, hca, -, -⟩
    · exfalso
      by_cases k6 : (decode (R.lt t c).reg).dkind = 6
      · have := (h.rstop c hc hsc hmc k6).2.1
        omega
      · have k45 : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 := by
          omega
        exact h.tgt c hc hsc (Or.inr (Or.inr k45)) (hpx.symm.trans hpc.symm)
    have hRR := h.retr c o hc hsc hmc ⟨i, hi, hs0, hpc.symm⟩ (hpo.trans hpc.symm) ho1
    rw [hmd, hca, hg, TC.rj_dret_eq h (viewOf (R.lt t o)) hc hi hpc.symm,
      TC.rj_withDec_rec _ (decode (R.lt t c).reg), ← hRR, TC.rj_rec_bd h c] at erec
    have hkc45 : (decode (R.lt t c).reg).dkind = 4 ∨ (decode (R.lt t c).reg).dkind = 5 := by
      have e := erec
      simp only [decRec, List.cons.injEq] at e
      rw [← e.1]; exact hk
    exact TC.rj_kj2 hroot hinit ht h c hc hsc hmc hkc45 i (eP.trans hpc.symm) erec
  · have hco := TC.rj_co h i hi hs0 hm0 hcnt
      (fun c hc hsc hmc hpc => hF1 ⟨c, hc, hsc, hmc, hpc⟩)
    exact TC.rj_fj2 hroot hinit ht h i hi hs0 hm0 o ho1 hpo hco eP erec hk

/-- **`OwnMode` J1 and J2 after one round**: owners at Retrace members' nodes and targets of recorded Retrace moves (kinds 4/5) at round `t + 1`, with their carried siblings. -/
theorem TC.mode_rec_j {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)  :
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
      (decode (R.lt (t + 1) i).reg).stage = 0 →
      ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a = R.pos (t + 1) i ∧
        ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a) ∧
        TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).mode (decode (R.lt (t + 1) i).reg).carry) ∧
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode ≠ 0 →
      (decode (R.lt (t + 1) i).reg).stage = 4 →
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) →
      ∃ a, TC.TreeAg R (t + 1) a ∧ TC.nextHome R (t + 1) home a =
          TC.mvP R.G (R.pos (t + 1) i) (decode (R.lt (t + 1) i).reg).dport ∧
        ((R.lt (t + 1) a).mem.data.val = 1 ∨ TC.Pending R (t + 1) a ∨
          (IsMember R (t + 1) a ∧ (decode (R.lt (t + 1) a).reg).stage = 0 ∧
            (decode (R.lt (t + 1) i).reg).dnew = R.lab a + 1 ∧ R.pos (t + 1) a = R.pos (t + 1) i)) ∧
        TC.CarryOk R (t + 1) a (decode (R.lt (t + 1) i).reg).dmode (decode (R.lt (t + 1) i).reg).dcarry)  := by
  exact ⟨TC.rj_j1 hroot hinit ht h, TC.rj_j2 hroot hinit ht h⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
