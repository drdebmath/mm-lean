module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: helper anchor records are exact within two f-steps (hub task 3549 split)

Piece of `fwd_fresh` (hub task 3549, `Run/SafetyHistFwdFresh.lean`): a fresh forward decision targets an
unvisited node (P25 Lemma 8, probe soundness).  `fwd_fresh` is assembled (compiled) from
`FF.fwd_fresh_source`, `FF.dfs_fresh_target` and the four fact lemmas `FF.locFacts`, `FF.anchorFacts`,
`FF.groupFacts`, `FF.scoutFacts`; definitions in `Run/SafetyHistFwdFreshDefs.lean`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 3/4 (Can Vacate, R3a/R3c), for `rootedRule`: at a full DFS barrier every helper's `(fLab, aPort)` names the owner of its `f`-neighbour and the port back; a settled agent within two `f`-steps; `loop0 = 1` only on a port-`0` loop | `FF.anchorFacts` | PROVED |
| (new run invariant) helpers carry an anchor record (`fLab ≥ 2`); a helper's anchor helper is anchored at a non-helper; an owner's anchor naming an unsettled agent names an acknowledged designee | `FF.ChainOk`, `FF.ch_init`, `FF.ch_succ` | DEFINED / PROVED |
| Alg. 4 (Can Vacate): the vacating test bounds the helper depth and the helpers anchored at the owner | `FF.ch_vac`, `FF.ch_va`, `FF.ch_vb`, `FF.ch_vc` | PROVED |
| one round of an owner: anchor record kept, or the acknowledgement of its group (with the vacating test over all helpers) | `FF.AckS`, `FF.Vac`, `FF.ch_cls` | DEFINED / PROVED |
| an acknowledged designee stays acknowledged until it settles | `FF.ch_lap`, `FF.ch_ackA` | PROVED |
| at a full barrier an anchor is settled or a helper, and its record is exact | `FF.ch_one`, `FF.ch_anc`, `FF.af_of`, `FF.af_main` | PROVED |

Checked before the split by a scratch simulator of `rootedRule` (1590 runs, graphs up to 12 nodes
with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts;
`ownscratch/lane3/3549/SimG.lean`): the facts were never violated (201k full barriers, 465k scout
records, 44k depth-2 anchor chains).  Model: fair SSYNC atomic LCM (finding A1).

Proof (as `FF.lf_main`, #3655): before the end of the start phase there is no helper (`Inv`); after
it the traversal certificate `TC.Cert` (`AnchorsOk`, `HomesOk`, `OwnTree`) runs together with the
ghost-home clause `FF.LfQ` and the new invariant `FF.ChainOk`.  At a full barrier a member is in
stage `3`, so no acknowledged DFS designee exists (`TC.DecSyncOk`), and by `FF.ChainOk` no anchor is
an unsettled agent.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem FF.ch_foldl_ge (g : View → ℕ) : ∀ (l : List View) (a : ℕ),
    a ≤ l.foldl (fun acc h => max acc (g h)) a ∧
      ∀ x ∈ l, g x ≤ l.foldl (fun acc h => max acc (g h)) a
  | [], a => ⟨le_rfl, fun x hx => by simp at hx⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := FF.ch_foldl_ge g l (max a (g y))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem FF.ch_eh_ge (H : List View) (f ℓ op : ℕ) (v : View) (hv : v ∈ H)
    (hf : v.r.fLab = ℓ + 2) : min 3 (1 + ehL H f v.lab v.r.opn) ≤ ehL H (f + 1) ℓ op := by
  rw [ehL.eq_2]
  exact (FF.ch_foldl_ge (fun h => min 3 (1 + ehL H f h.lab h.r.opn)) _ op).2 v
    (List.mem_filter.mpr ⟨hv, by simp [hf]⟩)

theorem FF.ch_eh_one (H : List View) (f ℓ op : ℕ) (v : View) (hv : v ∈ H)
    (hf : v.r.fLab = ℓ + 2) : 1 ≤ ehL H (f + 1) ℓ op :=
  le_trans (by omega) (FF.ch_eh_ge H f ℓ op v hv hf)

theorem FF.ch_eh_two (H : List View) (ℓ op : ℕ) (v w : View) (hv : v ∈ H) (hf : v.r.fLab = ℓ + 2)
    (hw : w ∈ H) (hwf : w.r.fLab = v.lab + 2) : 2 ≤ ehL H 3 ℓ op := by
  have h1 : min 3 (1 + ehL H 2 v.lab v.r.opn) ≤ ehL H 3 ℓ op := FF.ch_eh_ge H 2 ℓ op v hv hf
  have h2 : 1 ≤ ehL H 2 v.lab v.r.opn := FF.ch_eh_one H 1 v.lab v.r.opn w hw hwf
  omega

theorem FF.ch_dl_pos (H : List View) (f l : ℕ) (v : View) (hv : v ∈ H) (hl : v.lab = l) :
    1 ≤ depthL H (f + 1) l := by
  rw [depthL.eq_2]
  split
  · rename_i hn
    have := List.find?_eq_none.mp hn v hv
    simp [hl] at this
  · split_ifs <;> omega

theorem FF.ch_dl_two (H : List View) (huniq : ∀ u ∈ H, ∀ w ∈ H, u.lab = w.lab → u = w)
    (l : ℕ) (v : View) (hv : v ∈ H) (hl : v.lab = l) (h2 : 2 ≤ v.r.fLab) (w : View) (hw : w ∈ H)
    (hwl : w.lab + 2 = v.r.fLab) : 2 ≤ depthL H 3 l := by
  have e : depthL H 3 l = depthL H (2 + 1) l := rfl
  rw [e, depthL.eq_2]
  split
  · rename_i hn
    have := List.find?_eq_none.mp hn v hv
    simp [hl] at this
  · rename_i u hu
    have hum := List.mem_of_find?_eq_some hu
    have hul := List.find?_some hu
    simp only [beq_iff_eq] at hul
    have e2 : u = v := huniq u hum v hv (hul.trans hl.symm)
    subst e2
    rw [ite_eq_left h2]
    have h3 : 1 ≤ depthL H 2 (u.r.fLab - 2) := FF.ch_dl_pos H 1 (u.r.fLab - 2) w hw (by omega)
    omega

theorem FF.ch_vac (H : List View) (ℓ F : ℕ) (op : Bool) (h : vacOK H ℓ F op = true) :
    2 ≤ F ∧ 1 + depthL H 3 (F - 2) + ehL H 3 ℓ (b2n op) ≤ 2 := by
  unfold vacOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem FF.ch_va (H : List View) (huniq : ∀ u ∈ H, ∀ w ∈ H, u.lab = w.lab → u = w) (ℓ F : ℕ)
    (op : Bool) (h : vacOK H ℓ F op = true) (v : View) (hv : v ∈ H) (hvl : v.lab + 2 = F)
    (h2 : 2 ≤ v.r.fLab) (w : View) (hw : w ∈ H) (hwl : w.lab + 2 = v.r.fLab) : False := by
  obtain ⟨-, hb⟩ := FF.ch_vac H ℓ F op h
  have := FF.ch_dl_two H huniq (F - 2) v hv (by omega) h2 w hw hwl
  omega

theorem FF.ch_vb (H : List View) (ℓ F : ℕ) (op : Bool) (h : vacOK H ℓ F op = true) (v : View)
    (hv : v ∈ H) (hvl : v.lab + 2 = F) (w : View) (hw : w ∈ H) (hwf : w.r.fLab = ℓ + 2) : False := by
  obtain ⟨-, hb⟩ := FF.ch_vac H ℓ F op h
  have h1 : 1 ≤ depthL H 3 (F - 2) := FF.ch_dl_pos H 2 (F - 2) v hv (by omega)
  have h2 : 1 ≤ ehL H 3 ℓ (b2n op) := FF.ch_eh_one H 2 ℓ (b2n op) w hw hwf
  omega

theorem FF.ch_vc (H : List View) (ℓ F : ℕ) (op : Bool) (h : vacOK H ℓ F op = true) (v : View)
    (hv : v ∈ H) (hvf : v.r.fLab = ℓ + 2) (w : View) (hw : w ∈ H) (hwf : w.r.fLab = v.lab + 2) :
    False := by
  obtain ⟨-, hb⟩ := FF.ch_vac H ℓ F op h
  have := FF.ch_eh_two H ℓ (b2n op) v w hv hvf hw hwf
  omega

/-! ## The DFS decision: the owner's tick and the vacating rule -/

theorem FF.ch_dd_tick (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.tick = 1 - o.r.tick := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

theorem FF.ch_dd_vac (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hv : (decideDfs deg revN o ms G).vac = true) :
    ∃ op, vacOK (ms.filter (fun h => h.role == 3)) o.lab (decideDfs deg revN o ms G).oreg.fLab op =
      true := by
  revert hv
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> intro hv <;>
    simp only [Bool.and_eq_true, Bool.false_eq_true] at hv <;>
    exact ⟨_, hv.2⟩

/-! ## Steps -/

/-- The shapes of a settled agent's step. -/
def FF.SetOut (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  out = ⟨1, me.r, none⟩ ∨
  ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
    ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
      (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
    me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧ out.move = none ∧
    ((out.role = 1 ∧ out.reg = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg) ∨
     (out.role = 3 ∧ (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).vac = true ∧
      out.reg.fLab = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg.fLab ∧
      out.reg.tick = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg.tick))

theorem FF.ch_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    FF.SetOut deg revN me os (stepSettled deg revN me os) := by
  unfold stepSettled
  simp only []
  split
  · left; rfl
  · rename_i g0 hg
    split_ifs with hc hv
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, Or.inr ⟨rfl, hv, rfl, rfl⟩⟩
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · left; rfl

/-- The shapes of a member's step in stage `DEC`. -/
def FF.M4 (me : View) (o : Out) : Prop :=
  o = ⟨me.role, me.r, none⟩ ∨ o = execute me ∨ (me.r.tick ≠ me.r.dtgt ∧ o.move = none)

theorem FF.ch_m4 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 4) :
    FF.M4 me (stepMember deg revN me os) := by
  by_cases h0 : me.r.mode = 0
  · simp only [stepMember, hst, h0, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
      ite_false]
    split
    all_goals (try split_ifs)
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr ⟨fun e => by simp [e] at *, rfl⟩)
      | (exfalso; simp_all)
  · simp only [stepMember, hst, h0, Nat.reduceBEq, Bool.false_eq_true,
      ite_false, beq_iff_eq]
    split
    · exact Or.inl rfl
    · split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

theorem FF.ch_m0 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 0) :
    (stepMember deg revN me os).move = none := by
  by_cases h0 : me.r.mode = 0
  · simp only [stepMember, hst, h0, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
      ite_false]
    split
    all_goals (try split_ifs)
    all_goals first | rfl | (exfalso; simp_all)
  · simp only [stepMember, hst, h0, Nat.reduceBEq, Bool.false_eq_true,
      ite_false, beq_iff_eq]
    split
    · rfl
    · split_ifs <;> rfl

/-- The step of an unsettled member holding a record in `DEC` (DFS mode). -/
def FF.M4D (me : View) (os : List View) (o : Out) : Prop :=
  o = execute me ∨
  ((∃ v ∈ me :: os, v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true ∧ v.r.tick ≠ me.r.dtgt) ∧
    o = ⟨me.role, me.r, none⟩)

theorem FF.ch_m4d (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 4)
    (hm : me.r.mode = 0) (hr : me.role = 2) : FF.M4D me os (stepMember deg revN me os) := by
  simp only [stepMember, hst, hm, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true,
    ite_false]
  split
  all_goals (try split_ifs)
  all_goals first
    | exact Or.inl rfl
    | (exfalso; simp_all; done)
    | (exfalso
       cases hf : List.find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) (me :: os) with
       | none => exact (‹4 = 4 → List.find? _ _ = none → False› : _) rfl hf
       | some o => exact (‹∀ o, 4 = 4 → List.find? _ _ = some o → False› : _) o rfl hf)
    | (right
       refine ⟨?_, rfl⟩
       obtain ⟨o, heq, ht⟩ : ∃ o, List.find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v))
           (me :: os) = some o ∧ ¬ (o.r.tick == me.r.dtgt) = true := ⟨_, by assumption, by assumption⟩
       have hq := List.find?_some heq
       simp only [Bool.and_eq_true, beq_iff_eq] at hq
       exact ⟨o, List.mem_of_find?_eq_some heq, hq.1, by simpa using hq.2, by simpa using ht⟩)

theorem FF.ch_exec (me : View) (hk : me.r.dkind = 2) :
    (execute me).move = some me.r.dport ∧ (me.lab + 1 = me.r.dnew → (execute me).role = 1) := by
  unfold execute
  simp only [hk]
  split_ifs with h1 h2 h3 <;> simp_all

/-! ## The run invariant -/

/-- **Helper chains** (I2, I3): every helper has an anchor record (`fLab ≥ 2`); the anchor of a
helper's helper anchor is not a helper; an owner's anchor naming an unsettled agent names a
designated member whose record its owner has acknowledged. -/
def FF.ChainOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ h, (R.lt t h).mem.data.val = 3 → 2 ≤ (decode (R.lt t h).reg).fLab) ∧
  (∀ h a b, (R.lt t h).mem.data.val = 3 → R.lab a + 2 = (decode (R.lt t h).reg).fLab →
    (R.lt t a).mem.data.val = 3 → R.lab b + 2 = (decode (R.lt t a).reg).fLab →
    (R.lt t b).mem.data.val ≠ 3) ∧
  (∀ c a, ((R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3) →
    2 ≤ (decode (R.lt t c).reg).fLab → R.lab a + 2 = (decode (R.lt t c).reg).fLab →
    (R.lt t a).mem.data.val = 2 → TC.Acked R t a)

/-- The settled agent `c` vacates in round `t` with the anchor record `F`: every member reads `c` as
its head, and the vacating rule holds over the views of all helpers. -/
def FF.Vac {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k)
    (F : ℕ) : Prop :=
  (∀ j, IsMember R t j → (decode (R.lt t j).reg).head = R.lab c) ∧ (∃ j, IsMember R t j) ∧
  ∃ H : List View, (∀ v ∈ H, ∃ j, (R.lt t j).mem.data.val = 3 ∧ v = viewOf (R.lt t j)) ∧
    (∀ j, (R.lt t j).mem.data.val = 3 → viewOf (R.lt t j) ∈ H) ∧
    ∃ op, vacOK H (R.lab c) F op = true

theorem FF.ch_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) :
    (viewOf (R.lt t c)).lab = R.lab c := by
  simp [viewOf, ARun.label_eq R t c]

theorem FF.ch_fin_tick {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.tick = min r.tick (k + D + 8) := by
  subst h; cases r; simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem FF.ch_bound {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    (decode (R.lt t c).reg).fLab ≤ k + D + 8 ∧ (decode (R.lt t c).reg).tick ≤ k + D + 8 := by
  have hs := sh_run_selfOk R t c
  have hk := h.basic.1 c
  have h1 := hs (decode (R.lt t c).reg).fLab (by simp [Reg.toList])
  have h2 := hs (decode (R.lt t c).reg).tick (by simp [Reg.toList])
  omega

theorem FF.ch_same {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    finish D k (decode (R.lt t c).reg) = decode (R.lt t c).reg := by
  have hs := sh_run_selfOk R t c
  have hk := h.basic.1 c
  exact TC.tk_fin_self hk (fun x hx => by have := hs x hx; omega)

theorem FF.ch_role {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k) :
    (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 2 ∨ (R.lt t c).mem.data.val = 3 := by
  have := h.basic.2.1 c
  have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
  omega

theorem FF.ch_stepS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (o : Fin k)
    (h1 : (R.lt t o).mem.data.val = 1) :
    step (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o))) (viewOf (R.lt t o))
      (sh_osOf (coLights (R.pos t) (R.lt t) o)) =
    stepSettled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o))) (viewOf (R.lt t o))
      (sh_osOf (coLights (R.pos t) (R.lt t) o)) := by
  simp only [step, show (viewOf (R.lt t o)).role = 1 from h1]

theorem FF.ch_stepM {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (o : Fin k)
    (hoM : IsMember R t o) :
    step (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o))) (viewOf (R.lt t o))
      (sh_osOf (coLights (R.pos t) (R.lt t) o)) =
    stepMember (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o))) (viewOf (R.lt t o))
      (sh_osOf (coLights (R.pos t) (R.lt t) o)) := by
  rcases hoM with e | e
  · simp only [step, show (viewOf (R.lt t o)).role = 2 from e]
  · simp only [step, show (viewOf (R.lt t o)).role = 3 from e]

theorem FF.ch_dec_eq {r s : Reg} (he : decRec r = decRec s) :
    r.dkind = s.dkind ∧ r.dport = s.dport ∧ r.dtgt = s.dtgt := by
  simp only [decRec, List.cons.injEq] at he
  exact ⟨he.1, he.2.1, he.2.2.2.1⟩

theorem FF.ch_os_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (c j : Fin k) (hjc : j ≠ c) (hjp : R.pos t j = R.pos t c) :
    viewOf (R.lt t j) ∈ sh_osOf (coLights (R.pos t) (R.lt t) c) :=
  mem_os.mpr ⟨R.lt t j, Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc, hjp⟩), rfl⟩, rfl⟩

theorem FF.ch_huniq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (H : List View) (hH : ∀ v ∈ H, ∃ j, (R.lt t j).mem.data.val = 3 ∧ v = viewOf (R.lt t j)) :
    ∀ u ∈ H, ∀ w ∈ H, u.lab = w.lab → u = w := by
  intro u hu w hw hl
  obtain ⟨i, -, rfl⟩ := hH u hu
  obtain ⟨j, -, rfl⟩ := hH w hw
  rw [FF.ch_lab, FF.ch_lab] at hl
  rw [R.hlab hl]

theorem FF.ch_role2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h2 : (R.lt (t + 1) c).mem.data.val = 2) : (R.lt t c).mem.data.val = 2 := by
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t c ha (h.basic.1 c) (h.basic.2.1 c)
    rcases FF.ch_role R h c with e | e | e
    · have hs := (FF.ch_stepS R t c e).symm.trans hout
      have := TC.bs_stepSettled_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      rw [hs] at this
      omega
    · exact e
    · have hs := (FF.ch_stepM R t c (Or.inr e)).symm.trans hout
      have := TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
      rw [hs] at this
      have e' : (viewOf (R.lt t c)).role = 3 := e
      omega
  · rw [(R.hidle t c ha).2] at h2; exact h2

/-- An owner at `t + 1` was a tree agent at `t` (as in `TC.an_main`). -/
theorem FF.ch_tree_t {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3) :
    TC.TreeAg R t c := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_contra hn
  have hT1 : TC.TreeAg R (t + 1) c := by
    rcases h13 with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
  obtain ⟨hD, -⟩ := TC.tree_fresh R hroot hinit ht h c hT1 hn
  have h2 : (R.lt t c).mem.data.val = 2 := by
    rcases FF.ch_role R h c with e | e | e
    · exact absurd (Or.inl e) hn
    · exact e
    · exact absurd (Or.inr (Or.inl e)) hn
  have h3' : (R.lt (t + 1) c).mem.data.val = 3 := by
    rcases h13 with e | e
    · rcases hD.1 with e' | e'
      · rw [e] at e'; exact absurd e' (by decide)
      · rw [e] at e'; exact absurd e' (by decide)
    · exact e
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
    have hstep := (FF.ch_stepM R t c (Or.inl h2)).symm.trans hout
    have hro := TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hro
    have hr2 : (viewOf (R.lt t c)).role = 2 := h2
    rw [hr2, ← hrol, h3'] at hro
    rcases hro with e | e <;> exact absurd e (by decide)
  · obtain ⟨-, hl⟩ := R.hidle t c ha
    rw [hl, h2] at h3'
    exact absurd h3' (by decide)

set_option maxHeartbeats 1000000 in
/-- A settled owner acknowledging its group: every member stands at its node in `DEC`, DFS mode,
with head the owner (as in `TC.an_ackS`). -/
theorem FF.ch_hall {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (c : Fin k) (hr1 : (R.lt t c).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
      v.r.head == (viewOf (R.lt t c)).lab)).head? = some g0)
    (hdecs : (((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v &&
      v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htick : (viewOf (R.lt t c)).r.tick ≠ g0.r.dtgt) (hg0st : g0.r.stage = 4) :
    (∃ g, IsMember R t g ∧ g0 = viewOf (R.lt t g) ∧ (decode (R.lt t g).reg).stage = 4 ∧
      (decode (R.lt t g).reg).mode = 0 ∧ R.pos t g = R.pos t c ∧
      (decode (R.lt t g).reg).head = R.lab c ∧
      (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt) ∧
    ∀ a, IsMember R t a → R.pos t a = R.pos t c ∧ (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = R.lab c ∧ (decode (R.lt t a).reg).stage = 4 := by
  classical
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hpos, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := FF.ch_lab R t c
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g :=
    TC.ta_notAcked R t g c hpos.symm hghead.symm (Or.inl hr1) htk
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hpos.symm hghead.symm (Or.inl hr1) htk
  rw [hpos] at hrec
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
  have hcount : (Finset.univ.filter (fun j => IsMember R t j)).card =
      (decode (R.lt t g).reg).gsz := by
    rcases hXk with h1 | h1 | h1 | h1
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inl (hk.trans h1)⟩).2 hnackg
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inl (hk.trans h1))⟩).2 hnackg
    · exact (h.count g ⟨hgM, hgs4, hgm0, Or.inr (Or.inr (hk.trans h1))⟩).2 hnackg
    · exact h.grp.2 g hgM hgs4 hgm0 (hk.trans h1) hnackg
  have hS : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab &&
        v.r.stage == 4) (viewOf (R.lt t a))) = true)).card = (decode (R.lt t g).reg).gsz := by
    rw [← hdecs, List.filter_filter, os_filter_length, TC.coLights_filter, Multiset.card_map,
      Finset.card_val]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    simp only [Bool.and_eq_true]
    exact and_congr_right fun _ => and_congr_right fun _ => and_comm
  have hsub : (Finset.univ.filter (fun a => a ≠ c ∧ R.pos t a = R.pos t c ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab &&
        v.r.stage == 4) (viewOf (R.lt t a))) = true)) ⊆
      Finset.univ.filter (fun a => IsMember R t a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
    exact (TC.isMem_viewOf _).mp ha.2.2.1.1.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcount])
  have hall : ∀ a, IsMember R t a → R.pos t a = R.pos t c ∧ (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = R.lab c ∧ (decode (R.lt t a).reg).stage = 4 := by
    intro a ha
    have hm : a ∈ Finset.univ.filter (fun a => IsMember R t a) := by simpa using ha
    rw [← heq] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨hm.2.1, hm.2.2.1.1.2, ?_, hm.2.2.2⟩
    rw [← hlabc]; exact hm.2.2.1.2
  exact ⟨⟨g, hgM, rfl, hgs4, hgm0, hpos, hghead, htk⟩, hall⟩

set_option maxHeartbeats 1000000 in
/-- **An acknowledged designee stays acknowledged** while it has not settled. -/
theorem FF.ch_lap {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a : Fin k)
    (hD : TC.DesigF R t a) (hA : TC.Acked R t a) (h2 : (R.lt (t + 1) a).mem.data.val = 2) :
    TC.Acked R (t + 1) a := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hm0 : (decode (R.lt t a).reg).mode = 0 :=
    h.dsync.1 a hD.1 hD.2.1 (Or.inr (Or.inl hD.2.2.1))
  have hDR : TC.DfsRec R t a := ⟨hD.1, hD.2.1, hm0, Or.inr (Or.inl hD.2.2.1)⟩
  have hr2 : (R.lt t a).mem.data.val = 2 := FF.ch_role2 R h a h2
  have hna : a ∉ R.act t := by
    intro ha
    obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t a ha (hkk a) (hne a)
    have hstep := (FF.ch_stepM R t a hD.1).symm.trans hout
    have hM := FF.ch_m4d (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t a)) (sh_osOf (coLights (R.pos t) (R.lt t) a)) hD.2.1 hm0 hr2
    rw [hstep] at hM
    rcases hM with e | ⟨⟨v, hv, hvl, hvr, hvt⟩, -⟩
    · have := (FF.ch_exec (viewOf (R.lt t a)) hD.2.2.1).2
        (by rw [FF.ch_lab]; exact hD.2.2.2.symm)
      rw [← e] at this
      rw [hrol, this] at h2
      exact absurd h2 (by decide)
    · have hagent : ∃ b, R.pos t b = R.pos t a ∧ v = viewOf (R.lt t b) := by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨a, rfl, rfl⟩
        · obtain ⟨b, -, hpb, rfl⟩ := TC.tk_os_mem R t a v hv'
          exact ⟨b, hpb, rfl⟩
      obtain ⟨b, hpb, rfl⟩ := hagent
      apply hvt
      refine hA b hpb ?_ ?_
      · rw [← FF.ch_lab R t b]; exact hvl
      · simp only [Bool.or_eq_true, beq_iff_eq] at hvr
        rcases hvr with e | e
        · exact Or.inl e
        · exact Or.inr ((TC.isMem_viewOf _).mp e)
  obtain ⟨hpa, hla⟩ := R.hidle t a hna
  intro o hpo hlo hro
  rw [hla] at hlo ⊢
  rw [hpa] at hpo
  have hTg := h.tgt a hD.1 hD.2.1 (Or.inl hD.2.2.1)
  have hAgree : ∀ j, IsMember R t j → (decode (R.lt t j).reg).stage = 4 →
      (decode (R.lt t j).reg).dkind = 2 ∧
      (decode (R.lt t j).reg).dport = (decode (R.lt t a).reg).dport ∧
      (decode (R.lt t j).reg).dtgt = (decode (R.lt t a).reg).dtgt := by
    intro j hj hj4
    obtain ⟨e1, e2, e3⟩ := FF.ch_dec_eq (h.sync.1 j a hj hj4 hD.1 hD.2.1)
    exact ⟨e1.trans hD.2.2.1, e2, e3⟩
  by_cases hoa : o ∈ R.act t
  swap
  · obtain ⟨hpo', hlo'⟩ := R.hidle t o hoa
    rw [hpo'] at hpo
    have hro' : (R.lt t o).mem.data.val = 1 ∨ IsMember R t o := by
      unfold IsMember at hro ⊢; rw [hlo'] at hro; exact hro
    rw [hlo']
    exact hA o hpo hlo hro'
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t o hoa (hkk o) (hne o)
  have htk1 := FF.ch_fin_tick hdec
  have hbo := (FF.ch_bound R h o).2
  rcases FF.ch_role R h o with e | hoM
  · have hstep := (FF.ch_stepS R t o e).symm.trans hout
    have hS := FF.ch_settled (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
      (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o))
    rw [hstep] at hS
    rcases hS with hk | ⟨g0, hg0, -, htk, hg0st, hmv, -⟩
    · rw [hk] at hpos htk1
      have hp : R.pos t o = R.pos t a := hpos.symm.trans hpo
      exact htk1.trans ((min_eq_left hbo).trans (hA o hp hlo (Or.inl e)))
    · exfalso
      rw [hmv] at hpos
      have hp : R.pos t o = R.pos t a := hpos.symm.trans hpo
      have hg0mem := List.mem_of_mem_head? hg0
      rw [List.mem_filter] at hg0mem
      obtain ⟨b, -, -, rfl⟩ := TC.tk_os_mem R t o g0 hg0mem.1
      have hq := hg0mem.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      have hbM : IsMember R t b := (TC.isMem_viewOf _).mp hq.1.1
      obtain ⟨-, -, hdb⟩ := hAgree b hbM hg0st
      exact htk ((hA o hp hlo (Or.inl e)).trans hdb.symm)
  · have hstep := (FF.ch_stepM R t o hoM).symm.trans hout
    by_cases hs4 : (decode (R.lt t o).reg).stage = 4
    · have hpt : R.pos t o = R.pos t a := (h.dpos a hDR).1 o hoM hs4
      have hA' := hA o hpt hlo (Or.inr hoM)
      obtain ⟨hk2, hd2, hd3⟩ := hAgree o hoM hs4
      have hM := FF.ch_m4 (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) hs4
      rw [hstep] at hM
      rcases hM with hk | hk | ⟨htk', -⟩
      · rw [hk] at htk1
        exact htk1.trans ((min_eq_left hbo).trans hA')
      · exfalso
        have hmv := (FF.ch_exec (viewOf (R.lt t o)) hk2).1
        rw [← hk] at hmv
        rw [hmv] at hpos
        apply hTg
        calc TC.mvP R.G (R.pos t a) (decode (R.lt t a).reg).dport
            = TC.mvP R.G (R.pos t o) (decode (R.lt t o).reg).dport := by rw [hpt, hd2]
          _ = R.pos (t + 1) o := hpos.symm
          _ = R.pos t a := hpo
      · exact absurd (hA'.trans hd3.symm) htk'
    · have hst0 := (h.dsync.2 a hDR hA o hoM hs4).1
      have hpt := ((h.dpos a hDR).2 hA o hoM hs4).1
      have hk1 : ¬ (decode (R.lt t a).reg).dkind = 1 := by rw [hD.2.2.1]; decide
      rw [ite_eq_right hk1] at hpt
      have hmv := FF.ch_m0 (R.G.degree (R.pos t o)) (sh_revOf (R.G.rev (R.pos t o)))
        (viewOf (R.lt t o)) (sh_osOf (coLights (R.pos t) (R.lt t) o)) hst0
      rw [hstep] at hmv
      rw [hmv] at hpos
      exfalso
      apply hTg
      calc TC.mvP R.G (R.pos t a) (decode (R.lt t a).reg).dport = R.pos t o := hpt.symm
        _ = R.pos (t + 1) o := hpos.symm
        _ = R.pos t a := hpo

/-- The data of an acknowledgement by the settled agent `c` in round `t`. -/
def FF.AckS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (home : Fin k → Fin n) (c : Fin k) : Prop :=
  (∀ j, IsMember R t j → R.pos t j = R.pos t c ∧ (decode (R.lt t j).reg).mode = 0 ∧
      (decode (R.lt t j).reg).head = R.lab c ∧ (decode (R.lt t j).reg).stage = 4) ∧
    (∃ g, IsMember R t g) ∧
    (∀ j, IsMember R t j → (decode (R.lt t c).reg).tick ≠ (decode (R.lt t j).reg).dtgt) ∧
    R.pos (t + 1) c = R.pos t c ∧
    (decode (R.lt (t + 1) c).reg).tick = 1 - (decode (R.lt t c).reg).tick ∧
    ∃ r : Reg, TC.AnT R t home c r ∧
      (decode (R.lt (t + 1) c).reg).fLab = min r.fLab (k + D + 8) ∧
      ((R.lt (t + 1) c).mem.data.val = 3 → FF.Vac R t c r.fLab)

set_option maxHeartbeats 2000000 in
/-- **One round of an owner**: its anchor record is kept, or it acknowledges its group. -/
theorem FF.ch_cls {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hC1 : ∀ x, (R.lt t x).mem.data.val = 3 → 2 ≤ (decode (R.lt t x).reg).fLab) (c : Fin k)
    (h13 : (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 3) :
    (TC.TreeAg R t c ∧ (decode (R.lt (t + 1) c).reg).fLab = (decode (R.lt t c).reg).fLab ∧
      ((R.lt (t + 1) c).mem.data.val = 3 → (R.lt t c).mem.data.val = 3)) ∨
    ((R.lt t c).mem.data.val = 1 ∧ FF.AckS R t home c) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hTc := FF.ch_tree_t R hroot hinit ht h c h13
  have hbd := FF.ch_bound R h c
  by_cases ha : c ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t c ha
    left; rw [hl]; exact ⟨hTc, rfl, id⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
  obtain ⟨e1, -, -⟩ := TC.an_fin hdec
  have etk := FF.ch_fin_tick hdec
  rcases FF.ch_role R h c with hr1 | h2 | h3
  · have hstep := (FF.ch_stepS R t c hr1).symm.trans hout
    have hS := FF.ch_settled (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hS
    rcases hS with hk | ⟨g0, hg0, hdecs, htick, hg0st, hmv, hcase⟩
    · left
      rw [hk] at e1 hrol
      refine ⟨hTc, e1.trans (min_eq_left hbd.1), fun e => ?_⟩
      rw [hrol] at e; simp at e
    · right
      refine ⟨hr1, ?_⟩
      obtain ⟨⟨g, hgM, rfl, hgs4, hgm0, hgp, hgh, hgt⟩, hall⟩ :=
        FF.ch_hall R h c hr1 g0 hg0 hdecs htick hg0st
      have hAn := TC.an_ackS R h c hr1 _ hg0 hdecs htick hg0st
      generalize hgrp : (sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v &&
        v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab) = grp at hcase hAn hg0
      have hdt : ∀ j, IsMember R t j → (decode (R.lt t c).reg).tick ≠
          (decode (R.lt t j).reg).dtgt := by
        intro j hj
        obtain ⟨-, -, -, hj4⟩ := hall j hj
        obtain ⟨-, -, e3⟩ := FF.ch_dec_eq (h.sync.1 j g hj hj4 hgM hgs4)
        rw [e3]; exact hgt
      have hdtk := FF.ch_dd_tick (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) grp (viewOf (R.lt t g)).r.gsz
      have htk1 : (decode (R.lt t c).reg).tick ≤ 1 ∨ True := Or.inr trivial
      clear htk1
      rw [hmv] at hpos
      refine ⟨hall, ⟨g, hgM⟩, hdt, by simpa [stepTo, toAct] using hpos, ?_, _, hAn, ?_, ?_⟩
      · rw [etk]
        rcases hcase with ⟨-, hr⟩ | ⟨-, -, -, hr⟩
        · rw [hr, hdtk]; exact min_eq_left (by omega)
        · rw [hr, hdtk]; exact min_eq_left (by omega)
      · rw [e1]
        rcases hcase with ⟨-, hr⟩ | ⟨-, -, hr, -⟩
        · rw [hr]
        · rw [hr]
      · intro e3
        rcases hcase with ⟨hro, -⟩ | ⟨-, hv, -, -⟩
        · rw [hrol, hro] at e3; exact absurd e3 (by decide)
        obtain ⟨op, hop⟩ := FF.ch_dd_vac _ _ _ _ _ hv
        refine ⟨fun j hj => (hall j hj).2.2.1, ⟨g, hgM⟩, grp.filter (fun v => v.role == 3),
          fun v hv' => ?_, fun j hj3 => ?_, op, ?_⟩
        · rw [List.mem_filter] at hv'
          have hv1 := hv'.1
          rw [← hgrp, List.mem_filter] at hv1
          obtain ⟨j, -, -, rfl⟩ := TC.tk_os_mem R t c v hv1.1
          exact ⟨j, (beq_iff_eq.mp hv'.2 : _), rfl⟩
        · have hjM : IsMember R t j := Or.inr hj3
          obtain ⟨hp, hm, hh, -⟩ := hall j hjM
          have hjc : j ≠ c := by rintro rfl; rw [hr1] at hj3; exact absurd hj3 (by decide)
          rw [List.mem_filter, ← hgrp, List.mem_filter]
          refine ⟨⟨FF.ch_os_mem R t c j hjc hp, ?_⟩, ?_⟩
          · simp only [Bool.and_eq_true, beq_iff_eq]
            refine ⟨⟨(TC.isMem_viewOf _).mpr hjM, hm⟩, ?_⟩
            rw [FF.ch_lab]; exact hh
          · show ((R.lt t j).mem.data.val == 3) = true
            simpa using hj3
        · rw [← FF.ch_lab R t c]; exact hop
  · left
    have hstep := (FF.ch_stepM R t c (Or.inl h2)).symm.trans hout
    have hM := TC.an_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    have hro := TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hM hro
    have hr2 : (viewOf (R.lt t c)).role = 2 := h2
    rw [hr2, ← hrol] at hro
    refine ⟨hTc, ?_, fun e => by rw [e] at hro; rcases hro with e' | e' <;> exact absurd e' (by decide)⟩
    rcases hM with ⟨hf, -⟩ | ⟨hro', -⟩ | ⟨-, -, -, hr3, -⟩
    · rw [e1, hf.1]; exact min_eq_left hbd.1
    · exfalso
      have e : (R.lt (t + 1) c).mem.data.val = 2 := by rw [hrol, hro']; exact h2
      rcases h13 with e' | e' <;> (rw [e] at e'; exact absurd e' (by decide))
    · exfalso; rw [hr2] at hr3; exact absurd hr3 (by decide)
  · left
    have hstep := (FF.ch_stepM R t c (Or.inr h3)).symm.trans hout
    have hM := TC.an_stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))
    rw [hstep] at hM
    refine ⟨hTc, ?_, fun _ => h3⟩
    rcases hM with ⟨hf, -⟩ | ⟨hro, hs, hdk, hdn, -⟩ | ⟨hs4, hm0, hlh, -, hlen, htk, hreg⟩
    · rw [e1, hf.1]; exact min_eq_left hbd.1
    · exfalso
      obtain ⟨-, -, -, -, -, -, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
      have hlabk := R.hlabk c
      have hlabi := FF.ch_lab R t c
      have hD1 : TC.DesigF R (t + 1) c := by
        refine ⟨Or.inr (by rw [hrol, hro]; exact h3), ?_, ?_, ?_⟩
        · rw [e_stage, hs]; exact TC.an_me (by omega)
        · rw [e_dkind, hdk]; exact TC.an_me (by omega)
        · rw [e_dnew, hdn, hlabi]; exact TC.an_me (by omega)
      have hDt := ((TC.tree_keep R hroot hinit ht h c hTc).2.2.2.2.2.2.2 hD1).1
      exact h.homes.2.2.2 c hDt (h.homes.2.1 c (Or.inr h3))
    · have hlabi := FF.ch_lab R t c
      have hlh' : R.lab c = (decode (R.lt t c).reg).head := by rw [← hlabi]; exact hlh
      have hms : (viewOf (R.lt t c) :: sh_osOf (coLights (R.pos t) (R.lt t) c)).filter isMem =
          TC.msAt R t c := rfl
      have hgz : (viewOf (R.lt t c)).r.gsz = (decode (R.lt t c).reg).gsz := rfl
      rw [hms, hgz] at hreg hlen
      have hA := TC.an_ackH R h c h3 hs4 hm0 hlh' hlen htk
      have hF := hC1 c h3
      rw [e1, hreg]
      suffices key : (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz).oreg.fLab =
          (decode (R.lt t c).reg).fLab by
        rw [key]; exact min_eq_left hbd.1
      have hdfs := TC.an_dfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz
      generalize decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz = X at hA hdfs
      have hlrn : TC.lrn (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (TC.msAt R t c) =
          ((decode (R.lt t c).reg).fLab, (decode (R.lt t c).reg).aPort) := by
        have hne0 : ((viewOf (R.lt t c)).r.fLab == 0) = false := by
          show ((decode (R.lt t c).reg).fLab == 0) = false
          simp; omega
        simp only [TC.lrn, hne0]; rfl
      rcases hdfs with ⟨-, -, hf | hl | ⟨-, hk⟩⟩ | ⟨hl0, hl1, -, -⟩
      · exact hf.1
      · rw [hlrn] at hl; exact (Prod.mk.inj hl).1
      · rw [hlrn] at hk
        have hne1 : ((decode (R.lt t c).reg).fLab == 1) = false := by simp; omega
        simp only [hne1, Bool.and_false] at hk
        exact (Prod.mk.inj hk).1
      · exfalso
        obtain ⟨hd, hm⟩ := hA.2.1 hl1
        have := h.loopz c (Or.inr h3) hl0 hd hm
        omega

theorem FF.ch_ackU {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} (c c' : Fin k) (hc : FF.AckS R t home c) (hc' : FF.AckS R t home c') :
    c = c' := by
  obtain ⟨g, hg⟩ := hc.2.1
  exact R.hlab (((hc.1 g hg).2.2.1).symm.trans (hc'.1 g hg).2.2.1)

/-- **The designee named by an acknowledgement is acknowledged** one round later. -/
theorem FF.ch_ackA {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c a : Fin k)
    (hr1 : (R.lt t c).mem.data.val = 1) (hS : FF.AckS R t home c) (hD : TC.DesigF R t a)
    (h2 : (R.lt (t + 1) a).mem.data.val = 2) : TC.Acked R (t + 1) a := by
  obtain ⟨hall, -, hnt, hpc, htc, -⟩ := hS
  have hT1 := (TC.tree_keep R hroot hinit ht h a (Or.inr (Or.inr hD))).1
  have hD1 : TC.DesigF R (t + 1) a := by
    rcases hT1 with e | e | e
    · rw [h2] at e; exact absurd e (by decide)
    · rw [h2] at e; exact absurd e (by decide)
    · exact e
  obtain ⟨-, hpa, hra⟩ :=
    (TC.tree_keep R hroot hinit ht h a (Or.inr (Or.inr hD))).2.2.2.2.2.2.2 hD1
  obtain ⟨hp, hm, hh, hs⟩ := hall a hD.1
  have hrec := h.recd.2 a c hD.1 hs hm hp.symm hh.symm (Or.inl hr1) (hnt a hD.1)
  have hdt : (decode (R.lt t a).reg).dtgt = 1 - (decode (R.lt t c).reg).tick := by
    have e := congrArg Reg.dtgt hrec
    have e2 := FF.ch_dd_tick (R.G.degree (R.pos t a)) (sh_revOf (R.G.rev (R.pos t a)))
      (viewOf (R.lt t c)) (TC.msAt R t a) (decode (R.lt t a).reg).gsz
    simp only [withDec] at e
    rw [e, e2]; rfl
  intro o hpo hlo hro
  rw [hra] at hlo ⊢
  have hoc : o = c := R.hlab (hlo.trans hh)
  rw [hoc, htc, hdt]

/-- **The run invariant after one round.** -/
theorem FF.ch_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hC : FF.ChainOk R t) : FF.ChainOk R (t + 1) := by
  obtain ⟨hC1, hC2, hC3⟩ := hC
  have h' := TC.cert_succ R hroot hinit ht h
  have hB : 8 ≤ k + D + 8 := by omega
  have hcls := fun c hc => FF.ch_cls R hroot hinit ht h hC1 c hc
  have hns : ∀ o, (R.lt (t + 1) o).mem.data.val = 3 →
      (decode (R.lt (t + 1) o).reg).fLab ≠ R.lab o + 2 :=
    fun o ho e => TC.wk_noSelf R h'.anchors h'.loopz o (Or.inr ho) e
  -- the shape of a helper at `t + 1`
  have hshape : ∀ y, (R.lt (t + 1) y).mem.data.val = 3 →
      ((R.lt t y).mem.data.val = 3 ∧
        (decode (R.lt (t + 1) y).reg).fLab = (decode (R.lt t y).reg).fLab) ∨
      ((R.lt t y).mem.data.val = 1 ∧ FF.AckS R t home y ∧ ∃ r : Reg,
        (decode (R.lt (t + 1) y).reg).fLab = min r.fLab (k + D + 8) ∧ FF.Vac R t y r.fLab) := by
    intro y hy
    rcases hcls y (Or.inr hy) with ⟨-, hF, h3⟩ | ⟨hr1, hS⟩
    · exact Or.inl ⟨h3 hy, hF⟩
    · have hS' := hS
      obtain ⟨-, -, -, -, -, r, -, hF, hV⟩ := hS'
      exact Or.inr ⟨hr1, hS, r, hF, hV hy⟩
  refine ⟨fun x hx => ?_, fun x a b hx hxa ha hab hb => ?_, fun c a hc hF hla ha2 => ?_⟩
  · rcases hshape x hx with ⟨h3, hF⟩ | ⟨-, -, r, hF, -, -, H, -, -, op, hop⟩
    · rw [hF]; exact hC1 x h3
    · have := (FF.ch_vac H _ _ op hop).1
      omega
  · have hlx := R.hlabk x
    have hla' := R.hlabk a
    have hlb := R.hlabk b
    have hxa' : x ≠ a := by rintro rfl; exact hns x hx hxa.symm
    have hab' : a ≠ b := by rintro rfl; exact hns a ha hab.symm
    have mem3 : ∀ y, (R.lt t y).mem.data.val = 3 → ∀ c (r : Reg), FF.Vac R t c r.fLab →
        ∀ H : List View, (∀ j, (R.lt t j).mem.data.val = 3 → viewOf (R.lt t j) ∈ H) →
        viewOf (R.lt t y) ∈ H := fun y hy _ _ _ _ hH => hH y hy
    rcases hshape x hx with ⟨x3, xF⟩ | ⟨-, xS, rx, xF, -, -, Hx, Hx1, Hx2, opx, hopx⟩ <;>
    rcases hshape a ha with ⟨a3, aF⟩ | ⟨-, aS, ra, aF, -, -, Ha, Ha1, Ha2, opa, hopa⟩ <;>
    rcases hshape b hb with ⟨b3, bF⟩ | ⟨-, bS, rb, bF, -, -, Hb, Hb1, Hb2, opb, hopb⟩
    · exact hC2 x a b x3 (by rw [← xF]; exact hxa) a3 (by rw [← aF]; exact hab) b3
    · -- `b` vacates
      apply FF.ch_vc Hb (R.lab b) rb.fLab opb hopb (viewOf (R.lt t a)) (Hb2 a a3) ?_
        (viewOf (R.lt t x)) (Hb2 x x3) ?_
      · show (decode (R.lt t a).reg).fLab = R.lab b + 2
        rw [← aF]; exact hab.symm
      · rw [FF.ch_lab]
        show (decode (R.lt t x).reg).fLab = R.lab a + 2
        rw [← xF]; exact hxa.symm
    · -- `a` vacates
      apply FF.ch_vb Ha (R.lab a) ra.fLab opa hopa (viewOf (R.lt t b)) (Ha2 b b3) ?_
        (viewOf (R.lt t x)) (Ha2 x x3) ?_
      · rw [FF.ch_lab]; omega
      · show (decode (R.lt t x).reg).fLab = R.lab a + 2
        rw [← xF, ← hxa]
    · exact hab' (FF.ch_ackU R a b aS bS)
    · -- `x` vacates
      apply FF.ch_va Hx (FF.ch_huniq R t Hx Hx1) (R.lab x) rx.fLab opx hopx (viewOf (R.lt t a))
        (Hx2 a a3) ?_ ?_ (viewOf (R.lt t b)) (Hx2 b b3) ?_
      · rw [FF.ch_lab]; omega
      · exact hC1 a a3
      · rw [FF.ch_lab]
        show R.lab b + 2 = (decode (R.lt t a).reg).fLab
        rw [← aF]; exact hab
    · -- `x = b` vacates
      have hxb : x = b := FF.ch_ackU R x b xS bS
      subst hxb
      apply FF.ch_vb Hx (R.lab x) rx.fLab opx hopx (viewOf (R.lt t a)) (Hx2 a a3) ?_
        (viewOf (R.lt t a)) (Hx2 a a3) ?_
      · rw [FF.ch_lab]; omega
      · show (decode (R.lt t a).reg).fLab = R.lab x + 2
        rw [← aF]; exact hab.symm
    · exact hxa' (FF.ch_ackU R x a xS aS)
    · exact hxa' (FF.ch_ackU R x a xS aS)
  · have ha2t := FF.ch_role2 R h a ha2
    have hlabk := R.hlabk a
    rcases hcls c hc with ⟨hTc, hFc, -⟩ | ⟨hr1, hS⟩
    · rw [hFc] at hF hla
      rcases FF.ch_role R h c with e | e | e
      · obtain ⟨-, -, a', ha', hla', -⟩ := (h.anchors c (Or.inl e)).1 hF
        have e' : a' = a := R.hlab (by omega)
        subst e'
        have hD : TC.DesigF R t a' := by
          rcases ha' with e1 | e1 | e1
          · rw [ha2t] at e1; exact absurd e1 (by decide)
          · rw [ha2t] at e1; exact absurd e1 (by decide)
          · exact e1
        exact FF.ch_lap R h a' hD (hC3 c a' (Or.inl e) hF hla ha2t) ha2
      · exfalso
        have hDc : TC.DesigF R t c := by
          rcases hTc with e1 | e1 | e1
          · rw [e] at e1; exact absurd e1 (by decide)
          · rw [e] at e1; exact absurd e1 (by decide)
          · exact e1
        obtain ⟨-, hfl, -⟩ := h.dan c hDc
        by_cases hp0 : (decode (R.lt t c).reg).pPort = 0
        · simp only [hp0, ↓reduceIte] at hfl
          obtain ⟨p, hlp, hp13, -⟩ := h.tree.2.2.1 c hTc (by omega)
          have e' : p = a := R.hlab (by omega)
          subst e'
          rcases hp13 with e1 | e1 <;> (rw [ha2t] at e1; exact absurd e1 (by decide))
        · simp only [hp0, ↓reduceIte] at hfl; omega
      · obtain ⟨-, -, a', ha', hla', -⟩ := (h.anchors c (Or.inr e)).1 hF
        have e' : a' = a := R.hlab (by omega)
        subst e'
        have hD : TC.DesigF R t a' := by
          rcases ha' with e1 | e1 | e1
          · rw [ha2t] at e1; exact absurd e1 (by decide)
          · rw [ha2t] at e1; exact absurd e1 (by decide)
          · exact e1
        exact FF.ch_lap R h a' hD (hC3 c a' (Or.inr e) hF hla ha2t) ha2
    · have hS' := hS
      obtain ⟨-, -, -, -, -, r, hAn, hFr, -⟩ := hS'
      have hr : r.fLab = R.lab a + 2 := by omega
      obtain ⟨-, -, a', ha', hla', -⟩ := hAn.1 (by omega)
      have e' : a' = a := R.hlab (by omega)
      subst e'
      have hD : TC.DesigF R t a' := by
        rcases ha' with e1 | e1 | e1
        · rw [ha2t] at e1; exact absurd e1 (by decide)
        · rw [ha2t] at e1; exact absurd e1 (by decide)
        · exact e1
      exact FF.ch_ackA R hroot hinit ht h c a' hr1 hS hD ha2

theorem FF.ch_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) : FF.ChainOk R t0 := by
  have hn3 : ∀ j, (R.lt t0 j).mem.data.val ≠ 3 := by
    intro j e
    rcases TC.init_cases R hinit j with ⟨-, e', -⟩ | ⟨-, e', -⟩ <;> omega
  refine ⟨fun x hx => absurd hx (hn3 x), fun x _ _ hx => absurd hx (hn3 x), fun c a hc hF _ _ => ?_⟩
  exfalso
  rcases TC.init_cases R hinit c with ⟨-, -, e⟩ | ⟨-, e2, -⟩
  · rw [e] at hF; simp at hF
  · rcases hc with e1 | e1 <;> omega

/-- At a full barrier an anchor is never an unsettled designee. -/
theorem FF.ch_one {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hC : FF.ChainOk R t)
    (w : Fin k) (hw : FF.FullBarrier R t w) (c a : Fin k)
    (hc : (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3)
    (hF : 2 ≤ (decode (R.lt t c).reg).fLab) (hla : R.lab a + 2 = (decode (R.lt t c).reg).fLab)
    (hT : TC.TreeAg R t a) :
    (R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3 := by
  rcases hT with e | e | hD
  · exact Or.inl e
  · exact Or.inr e
  rcases FF.ch_role R h a with e | e | e
  · exact Or.inl e
  · exfalso
    have hA := hC.2.2 c a hc hF hla e
    have hm0 := h.dsync.1 a hD.1 hD.2.1 (Or.inr (Or.inl hD.2.2.1))
    have hDR : TC.DfsRec R t a := ⟨hD.1, hD.2.1, hm0, Or.inr (Or.inl hD.2.2.1)⟩
    have hs3 : (decode (R.lt t w).reg).stage = 3 := hw.2.1
    have := (h.dsync.2 a hDR hA w hw.1 (by omega)).1
    omega
  · exact Or.inr e

/-- The anchor record of an owner `c` with home `home c` is exact at a full barrier. -/
theorem FF.ch_anc {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hq : FF.LfQ R t home)
    (hC : FF.ChainOk R t) (w : Fin k) (hw : FF.FullBarrier R t w) (c : Fin k)
    (h3 : (R.lt t c).mem.data.val = 3) :
    ∃ a, FF.AnchorOk R t c (home c) a ∧
      ((R.lt t a).mem.data.val = 1 ∨ (R.lt t a).mem.data.val = 3) := by
  have hF := hC.1 c h3
  obtain ⟨hfp, hap, a, hTa, hla, hha⟩ := (h.anchors c (Or.inr h3)).1 hF
  have hr := FF.ch_one R h hC w hw c a (Or.inr h3) hF hla hTa
  refine ⟨a, ⟨hla, hfp, hap, ?_⟩, hr⟩
  show FF.Loc R t a (TC.mvP R.G (home c) (TC.fPort (decode (R.lt t c).reg)))
  rw [← hha]
  rcases hr with e | e
  · exact Or.inl ⟨e, h.tree.1 a e⟩
  · exact Or.inr (hq a e).1

theorem FF.af_of {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hq : FF.LfQ R t home)
    (hC : FF.ChainOk R t) (w : Fin k) (hw : FF.FullBarrier R t w) : FF.AnchorFacts R t := by
  intro c x hx
  have h3 := hx.1
  have hxh : x = home c := by
    obtain ⟨-, s, hs, hsx, hno⟩ := hx
    exact (hq c h3).2 s x hs hsx hno
  subst hxh
  refine ⟨(h.anchors c (Or.inr h3)).2, ?_⟩
  obtain ⟨a, hA, hr⟩ := FF.ch_anc R h hq hC w hw c h3
  refine ⟨a, hA, ?_⟩
  rcases hr with e | e
  · exact Or.inl e
  · right
    obtain ⟨b, hB, hrb⟩ := FF.ch_anc R h hq hC w hw a e
    refine ⟨home a, b, (hq a e).1, hB, ?_⟩
    rcases hrb with e' | e'
    · exact e'
    · exact absurd e' (hC.2.1 c a b h3 hA.1 e hB.1)

theorem FF.ch_after {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hpre : ∀ s ≤ t0, Inv R s)
    (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc ∧ FF.LfQ R t home ∧ FF.ChainOk R t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨_, _, TC.cert_init R hroot hpre hinit, fun j hj3 => ?_, FF.ch_init R hinit⟩
    exfalso
    rcases TC.init_cases R hinit j with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
  | succ t ht ih =>
    obtain ⟨home, disc, h, hq, hC⟩ := ih
    exact ⟨_, _, TC.cert_succ R hroot hinit ht h, FF.lf_q_succ R hroot hinit ht h hq,
      FF.ch_succ R hroot hinit ht h hC⟩

/-- **Anchors are exact at every full barrier**: `Inv` before the end of the start phase (no
helpers), the certificate and `FF.ChainOk` after it. -/
theorem FF.af_main {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (w : Fin k) (hw : FF.FullBarrier R t w) :
    FF.AnchorFacts R t := by
  classical
  obtain ⟨t1, h1, -⟩ := rootedRule_init R hroot
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := by
    refine ⟨t1, fun i h0 => ?_⟩
    have hr := congrArg View.role (h1.2 i)
    have hv : (viewOf (R.lt t1 i)).role = (R.lt t1 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  by_cases htt : Nat.find hex ≤ t
  · obtain ⟨home, disc, h, hq, hC⟩ := FF.ch_after R hroot hpre hinit t htt
    exact FF.af_of R h hq hC w hw
  · intro j x hx
    exfalso
    have h3 := hx.1
    rcases FF.lf_inv_role R (hpre t (by omega)) j with e | ⟨e, -⟩ | e <;> omega

/-- **Anchors at a full barrier** (I2, I3, I7). -/
theorem FF.anchorFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (w : Fin k) (hgood : ∀ s ≤ t, Good R s)
    (hw : FF.FullBarrier R t w) : FF.AnchorFacts R t := by
  exact (fun _ => FF.af_main R hroot t w hw) hgood

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
