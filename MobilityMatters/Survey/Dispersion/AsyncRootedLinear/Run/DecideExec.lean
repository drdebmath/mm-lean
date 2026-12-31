module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsStepCases

@[expose] public section

/-!
# Runs of `rootedRule`: decision, acknowledgement and execution of a DFS batch in O(1) epochs, given the consistency facts (hub task 3458 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 2/4/5, for `rootedRule` | `rootedRule_decide_of` | PROVED (CONDITIONAL: `MacroInv` after the start phase (#3456) and the three consistency facts (#3530, #3531, #3532) are hypotheses of the statement, discharged by the sibling files), with `E = 3`; standard axioms only |
| (epoch 1) an activated member in stage `RET` records the decision | `DX.decide_act` | PROVED |
| (epoch 2) the activated owner of the head acknowledges | `DX.ack_act` | PROVED |
| (epoch 3) an activated holder executes; arrived members wait for the next barrier | `DX.exec_act`, `DX.exec_step`, `DX.no_decide` | PROVED |

Proof, with the traversal certificate `TC.Cert` at every round and the round lemmas `DSC.*` of
`Run/DfsStepCases.lean`: until the owner flips its tick the group waits at its node (`DX.Wait`,
`DSC.Pre`), which lasts at most two epochs; the flip is the acknowledgement of the common record
(`DSC.ack_round`); then `DX.Exec` holds until the next barrier, also when the record leaves DFS mode
(the last unsettled agent settles), and after the third epoch nobody holds the record: the members
form a barrier at the target node, or none is left.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Progress of one activation -/

/-- A member in stage `RET` that finds the owner of the head and all `gsz` members in stages
`RET`/`DEC` records the decision. -/
theorem DX.sm3 (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 3)
    (hm : me.r.mode = 0)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) ≠ none)
    (hc : (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length =
      me.r.gsz) : (stepMember deg revN me os).reg.stage = 4 := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  have hm' : (me.r.mode == 0) = true := by simp [hm]
  obtain ⟨ov, hov⟩ := Option.ne_none_iff_exists'.mp hf
  simp only [stepMember, h2, hm', hov, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
  split
  · split <;> rfl
  · next hn => exact absurd (beq_iff_eq.mpr hc) hn

/-- The owner of the head, travelling with the group, acknowledges the record once all `gsz`
members are in stage `DEC`. -/
theorem DX.sm4own (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hm : me.r.mode = 0) (hl : me.lab = me.r.head) (hr : me.role = 3)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) ≠ none)
    (hc : (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz)
    (ht : me.r.tick ≠ me.r.dtgt) :
    (stepMember deg revN me os).reg.tick = 1 - me.r.tick := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  have hm' : (me.r.mode == 0) = true := by simp [hm]
  obtain ⟨ov, hov⟩ := Option.ne_none_iff_exists'.mp hf
  simp only [stepMember, h2, hm', hov, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
  split
  · exact DSC.dd_tick _ _ _ _ _
  · next hn =>
    refine absurd ?_ hn
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨beq_iff_eq.mpr hl, beq_iff_eq.mpr hr⟩, beq_iff_eq.mpr hc⟩, bne_iff_ne.mpr ht⟩

/-- A member in stage `DEC` whose record is acknowledged (or whose owner left) executes it. -/
theorem DX.sm4ex (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hm : me.r.mode = 0)
    (hf : ∀ ov, (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) =
      some ov → ov.r.tick = me.r.dtgt)
    (hl : me.lab = me.r.head → me.r.tick = me.r.dtgt) :
    stepMember deg revN me os = execute me := by
  have h2 : (me.r.stage == 2) = false := by simp [hs]
  have hm' : (me.r.mode == 0) = true := by simp [hm]
  rcases hov : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) with _ | ov
  · simp only [stepMember, h2, hm', hov, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
  · simp only [stepMember, h2, hm', hov, ite_true, Bool.false_eq_true, ite_false]; simp only [hs]
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact absurd (hl hc.1.1.1) hc.2
    · split
      · rfl
      · next hn => exact absurd (beq_iff_eq.mpr (hf ov hov)) hn

/-- A settled owner acknowledges once all `gsz` members of its group are in stage `DEC`. -/
theorem DX.ssack (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (g0 : View)
    (hg : (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0)
    (hc : ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
      (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (h4 : g0.r.stage = 4) (ht : me.r.tick ≠ g0.r.dtgt) :
    (stepSettled deg revN me os).reg.tick = 1 - me.r.tick := by
  unfold stepSettled
  simp only [hg]
  split
  · split
    · exact DSC.dd_tick _ _ _ _ _
    · exact DSC.dd_tick _ _ _ _ _
  · next hn =>
    refine absurd ?_ hn
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨beq_iff_eq.mpr hc, bne_iff_ne.mpr ht⟩, beq_iff_eq.mpr h4⟩

open Classical in
/-- When all members stand at `w`'s node and pass `p`, the members `w` reads that pass `p` are all. -/
theorem DX.len_ms {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (w : Fin k)
    (hw : IsMember R u w) (p : View → Bool)
    (hall : ∀ j, IsMember R u j → R.pos u j = R.pos u w ∧ p (viewOf (R.lt u j)) = true) :
    ((TC.msAt R u w).filter p).length = (Finset.univ.filter (fun j => IsMember R u j)).card := by
  have e : (TC.msAt R u w).filter p = TC.msAt R u w := by
    rw [List.filter_eq_self]
    intro v hv
    obtain ⟨j, hj, -, rfl⟩ := TC.ta_member_at R u w v hv
    exact (hall j hj).2
  rw [e, (TC.ta_perm_all R u w hw (fun j hj => (hall j hj).1)).length_eq]
  simp [TC.allMs]

/-! ## Before the acknowledgement -/

/-- The group waits at `x` with the owner `o` of the head: members in stages `RET`/`DEC`. -/
def DX.Wait {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (o : Fin k)
    (x : Fin n) : Prop :=
  R.pos u o = x ∧ ∀ i, IsMember R u i → R.pos u i = x ∧
    ((decode (R.lt u i).reg).stage = 3 ∨ (decode (R.lt u i).reg).stage = 4)

theorem DX.wait_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc)
    {o : Fin k} {h G0 : ℕ} {x : Fin n} (ho : (R.lt t o).mem.data.val ≠ 2)
    (hP : DSC.Pre R t u o h G0) (hP' : DSC.Pre R t (u + 1) o h G0) (hW : DX.Wait R u o x) :
    DX.Wait R (u + 1) o x := by
  obtain ⟨PA, -, -, -, PD, PE, -⟩ := hP
  obtain ⟨W1, W2⟩ := hW
  have hmem : ∀ i, IsMember R (u + 1) i → IsMember R u i := by
    intro i hi; unfold IsMember at hi ⊢; rw [PA i, ← hP'.1 i]; exact hi
  have hpos : ∀ i, IsMember R u i → R.pos (u + 1) i = x := fun i hi =>
    ((DSC.quiet hc i hi (PD i hi).1 (PE i hi)).2.2.2.2.2.2 (Or.inr (W2 i hi).2)).trans (W2 i hi).1
  refine ⟨?_, fun i hi => ⟨hpos i (hmem i hi), ?_⟩⟩
  · rcases DSC.role13 (R.lt u o).mem.data.isLt (hc.basic.2.1 o) (by rw [PA o]; exact ho) with h1 | h3
    · exact (TC.st_srun R hc o h1).1.trans W1
    · exact hpos o (Or.inr h3)
  · have hiu := hmem i hi
    rcases (W2 i hiu).2 with h3 | h4
    · by_cases ha : i ∈ R.act u
      · obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R u i ha (hc.basic.1 i) (hc.basic.2.1 i)
        rw [DP.step_eq23 (show (viewOf (R.lt u i)).role = 2 ∨ (viewOf (R.lt u i)).role = 3 from hiu)]
          at hout
        rw [hdec, (DSC.fin D k out.reg).2.2.2.2.1]
        rcases DSC.mem3 (R.G.degree (R.pos u i)) (sh_revOf (R.G.rev (R.pos u i))) (viewOf (R.lt u i))
          (sh_osOf (coLights (R.pos u) (R.lt u) i)) h3 with e | ⟨-, ov, -, -, -, e, -⟩
        · left
          rw [e] at hout; subst hout
          show min (decode (R.lt u i).reg).stage _ = 3
          rw [h3]; exact min_eq_left (DSC.le_Bc 3 k D (by norm_num))
        · right
          rw [hout] at e
          rw [e]; exact min_eq_left (DSC.le_Bc 4 k D (by norm_num))
      · rw [(R.hidle u i ha).2]; exact Or.inl h3
    · exact Or.inr ((DSC.quiet hc i hiu (PD i hiu).1 (PE i hiu)).2.2.2.2.2.1 h4).1

open Classical in
theorem DX.pre_card {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {o : Fin k} {h G0 : ℕ} (hP : DSC.Pre R t u o h G0)
    (hG : (Finset.univ.filter (fun i => IsMember R t i)).card = G0) :
    (Finset.univ.filter (fun i => IsMember R u i)).card = G0 := by
  rw [← hG]
  exact congrArg Finset.card (Finset.filter_congr (fun i _ => by unfold IsMember; rw [hP.1 i]))

open Classical in
/-- **Epoch 1**: an activated waiting member is in stage `DEC` afterwards. -/
theorem DX.decide_act {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc)
    {o : Fin k} {h G0 : ℕ} {x : Fin n} (hlo : R.lab o = h) (ho : (R.lt t o).mem.data.val ≠ 2)
    (hP : DSC.Pre R t u o h G0) (hW : DX.Wait R u o x)
    (hG : (Finset.univ.filter (fun i => IsMember R t i)).card = G0) (i : Fin k)
    (hi : IsMember R u i) (ha : i ∈ R.act u) : (decode (R.lt (u + 1) i).reg).stage = 4 := by
  have hcard := DX.pre_card hP hG
  obtain ⟨PA, -, -, -, PD, PE, -⟩ := hP
  obtain ⟨W1, W2⟩ := hW
  rcases (W2 i hi).2 with h3 | h4
  swap
  · exact ((DSC.quiet hc i hi (PD i hi).1 (PE i hi)).2.2.2.2.2.1 h4).1
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R u i ha (hc.basic.1 i) (hc.basic.2.1 i)
  rw [DP.step_eq23 (show (viewOf (R.lt u i)).role = 2 ∨ (viewOf (R.lt u i)).role = 3 from hi)] at hout
  have hor := DSC.role13 (R.lt u o).mem.data.isLt (hc.basic.2.1 o) (by rw [PA o]; exact ho)
  have hPo : (fun v : View => v.role == 1 || isMem v) (viewOf (R.lt u o)) = true := by
    show (viewOf (R.lt u o)).role == 1 || isMem (viewOf (R.lt u o)) = true
    rcases hor with e | e
    · have : (viewOf (R.lt u o)).role = 1 := e
      simp [this]
    · have : (viewOf (R.lt u o)).role = 3 := e
      simp [this, isMem]
  have e := DX.sm3 (R.G.degree (R.pos u i)) (sh_revOf (R.G.rev (R.pos u i))) (viewOf (R.lt u i))
    (sh_osOf (coLights (R.pos u) (R.lt u) i)) h3 (PD i hi).1
    (DSC.find_some R u i o _ (fun v => v.role == 1 || isMem v) (W1.trans (W2 i hi).1.symm)
      (hlo.trans (PD i hi).2.1.symm) hPo)
    ((DX.len_ms R u i hi (fun v => [3, 4].contains v.r.stage) (fun j hj =>
      ⟨(W2 j hj).1.trans (W2 i hi).1.symm, by
        have hs : (viewOf (R.lt u j)).r.stage = 3 ∨ (viewOf (R.lt u j)).r.stage = 4 := (W2 j hj).2
        rcases hs with e | e <;> simp [e]⟩)).trans (hcard.trans (PD i hi).2.2.symm))
  rw [hout] at e
  rw [hdec, (DSC.fin D k out.reg).2.2.2.2.1, e]
  exact min_eq_left (DSC.le_Bc 4 k D (by norm_num))

open Classical in
/-- **Epoch 2**: the activated owner flips its tick when all members are in stage `DEC`. -/
theorem DX.ack_act {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc)
    {o : Fin k} {h G0 : ℕ} {x : Fin n} (hlo : R.lab o = h) (ho : (R.lt t o).mem.data.val ≠ 2)
    (hP : DSC.Pre R t u o h G0) (hW : DX.Wait R u o x)
    (hG : (Finset.univ.filter (fun i => IsMember R t i)).card = G0)
    (i0 : Fin k) (hi0 : IsMember R u i0)
    (h4 : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4) (ha : o ∈ R.act u) :
    (decode (R.lt (u + 1) o).reg).tick ≠ (decode (R.lt u o).reg).tick := by
  have hcard := DX.pre_card hP hG
  obtain ⟨PA, -, -, -, PD, PE, -⟩ := hP
  obtain ⟨W1, W2⟩ := hW
  have htk : ∀ i, IsMember R u i →
      (decode (R.lt u o).reg).tick ≠ (decode (R.lt u i).reg).dtgt := by
    intro i hi
    have hnA := PE i hi (h4 i hi)
    unfold TC.Acked at hnA
    push Not at hnA
    obtain ⟨o', -, hlo', -, htk'⟩ := hnA
    have e : o' = o := R.hlab (hlo'.trans ((PD i hi).2.1.trans hlo.symm))
    subst e; exact htk'
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R u o ha (hc.basic.1 o) (hc.basic.2.1 o)
  have key : out.reg.tick = 1 - (decode (R.lt u o).reg).tick := by
    rcases DSC.role13 (R.lt u o).mem.data.isLt (hc.basic.2.1 o) (by rw [PA o]; exact ho) with h1 | h3
    · rw [DP.step_eq1 (show (viewOf (R.lt u o)).role = 1 from h1)] at hout
      have hq : ∀ j, IsMember R u j → (isMem (viewOf (R.lt u j)) && (viewOf (R.lt u j)).r.mode == 0 &&
          (viewOf (R.lt u j)).r.head == (viewOf (R.lt u o)).lab) = true := by
        intro j hj
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨(TC.isMem_viewOf _).mpr hj, beq_iff_eq.mpr (PD j hj).1⟩,
          beq_iff_eq.mpr ((PD j hj).2.1.trans (hlo.symm.trans (DSC.viewOf_lab R u o).symm))⟩
      have hlen : ((sh_osOf (coLights (R.pos u) (R.lt u) o)).filter
          (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt u o)).lab)).length = G0 := by
        rw [TC.st_len_os, ← hcard]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, -, hj⟩
          rw [Bool.and_eq_true, Bool.and_eq_true] at hj
          exact (TC.isMem_viewOf _).mp hj.1.1
        · intro hj
          refine ⟨?_, (W2 j hj).1.trans W1.symm, hq j hj⟩
          rintro rfl
          rcases hj with e | e <;> rw [h1] at e <;> exact absurd e (by decide)
      have hpos : 0 < G0 := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
      rcases hg : ((sh_osOf (coLights (R.pos u) (R.lt u) o)).filter
          (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt u o)).lab)).head? with _ | g0
      · rw [List.head?_eq_none_iff] at hg
        rw [hg] at hlen
        simp only [List.length_nil] at hlen
        omega
      · obtain ⟨g, -, -, rfl, hp⟩ := DSC.grp_mem R u o _ hg
        rw [Bool.and_eq_true, Bool.and_eq_true] at hp
        have hgM : IsMember R u g := (TC.isMem_viewOf _).mp hp.1.1
        have e := DX.ssack (R.G.degree (R.pos u o)) (sh_revOf (R.G.rev (R.pos u o)))
          (viewOf (R.lt u o)) (sh_osOf (coLights (R.pos u) (R.lt u) o)) _ hg (by
            have e1 : ((sh_osOf (coLights (R.pos u) (R.lt u) o)).filter
                (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt u o)).lab)).filter
                (fun v => v.r.stage == 4) = (sh_osOf (coLights (R.pos u) (R.lt u) o)).filter
                (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt u o)).lab) := by
              rw [List.filter_eq_self]
              intro v hv
              rw [List.mem_filter] at hv
              obtain ⟨b, -, -, rfl⟩ := TC.tk_os_mem R u o v hv.1
              have hb := hv.2
              rw [Bool.and_eq_true, Bool.and_eq_true] at hb
              exact beq_iff_eq.mpr (h4 b ((TC.isMem_viewOf _).mp hb.1.1))
            rw [e1, hlen]
            exact (PD g hgM).2.2.symm) (h4 g hgM) (htk g hgM)
        rw [hout] at e; exact e
    · have hoM : IsMember R u o := Or.inr h3
      rw [DP.step_eq23 (show (viewOf (R.lt u o)).role = 2 ∨ (viewOf (R.lt u o)).role = 3 from hoM)]
        at hout
      have hPo : (fun v : View => v.role == 1 || isMem v) (viewOf (R.lt u o)) = true := by
        show (viewOf (R.lt u o)).role == 1 || isMem (viewOf (R.lt u o)) = true
        have : (viewOf (R.lt u o)).role = 3 := h3
        simp [this, isMem]
      have e := DX.sm4own (R.G.degree (R.pos u o)) (sh_revOf (R.G.rev (R.pos u o)))
        (viewOf (R.lt u o)) (sh_osOf (coLights (R.pos u) (R.lt u) o)) (h4 o hoM) (PD o hoM).1
        ((DSC.viewOf_lab R u o).trans (hlo.trans (PD o hoM).2.1.symm)) h3
        (DSC.find_some R u o o _ (fun v => v.role == 1 || isMem v) rfl
          (hlo.trans (PD o hoM).2.1.symm) hPo)
        ((DX.len_ms R u o hoM (fun v => [4].contains v.r.stage) (fun j hj =>
          ⟨(W2 j hj).1.trans W1.symm, by
            have hs : (viewOf (R.lt u j)).r.stage = 4 := h4 j hj
            simp [hs]⟩)).trans (hcard.trans (PD o hoM).2.2.symm)) (htk o hoM)
      rw [hout] at e; exact e
  rw [hdec, (DSC.fin D k out.reg).2.2.2.1, key, min_eq_left (DSC.le_B1 _ _ _)]
  omega

/-! ## After the acknowledgement -/

/-- Member `i` still holds the record `r0` at `x`. -/
def DX.Hold {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (h : ℕ) (r0 : Reg)
    (x : Fin n) (i : Fin k) : Prop :=
  (decode (R.lt u i).reg).stage = 4 ∧ decRec (decode (R.lt u i).reg) = decRec r0 ∧
    (decode (R.lt u i).reg).mode = 0 ∧ (decode (R.lt u i).reg).head = h ∧ R.pos u i = x

/-- Member `i` has executed the record `r0` and waits in stage `ARR` at `y`. -/
def DX.Done {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (r0 : Reg)
    (y : Fin n) (i : Fin k) : Prop :=
  (decode (R.lt u i).reg).stage = 0 ∧ R.lab i + 1 ≠ r0.dnew ∧
    (decode (R.lt u i).reg).gsz = r0.dG ∧ (decode (R.lt u i).reg).mode = r0.dmode ∧
    (decode (R.lt u i).reg).head = r0.dhead ∧ R.pos u i = y

/-- **During the execution** of the acknowledged record `r0`, into DFS or Retrace mode. -/
def DX.Exec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) (o : Fin k)
    (h : ℕ) (r0 : Reg) (x y : Fin n) : Prop :=
  (decode (R.lt u o).reg).tick = r0.dtgt ∧ (R.lt u o).mem.data.val ≠ 2 ∧
    ∀ i, IsMember R u i → DX.Hold R u h r0 x i ∨ DX.Done R u r0 y i

open Classical in
/-- **No arrived member decides in Retrace mode before the next barrier**: a full count at `y` means
that only the designee still holds the record; its home `y` is then unvisited, so no settled agent
stands there. -/
theorem DX.no_decide {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) {o : Fin k}
    {h : ℕ} {r0 : Reg} {x y : Fin n} (hlo : R.lab o = h)
    (hy : r0.dkind ≠ 1 → y = TC.mvP R.G x r0.dport) (hK : r0.dkind = 2)
    (hnb : ¬ Barrier R u) (hX : DX.Exec R u o h r0 x y)
    (i : Fin k) (hi : IsMember R u i) (hi0 : (decode (R.lt u i).reg).stage = 0)
    (a' : Fin k) (hpa : R.pos u a' = R.pos u i) (ha1 : (R.lt u a').mem.data.val = 1)
    (hcard : (Finset.univ.filter (fun j => R.pos u j = R.pos u i ∧ IsMember R u j ∧
        ((decode (R.lt u j).reg).stage = 0 ∨ (decode (R.lt u j).reg).stage = 4))).card =
      (decode (R.lt u i).reg).gsz) : False := by
  obtain ⟨T1, -, P6⟩ := hX
  have hex : ∀ b, IsMember R u b → (decode (R.lt u b).reg).stage ≠ 4 → DX.Done R u r0 y b :=
    fun b hb h4 => (P6 b hb).resolve_left (fun hh => h4 hh.1)
  obtain ⟨-, -, hgi, -, -, hpi⟩ := hex i hi (by rw [hi0]; decide)
  by_cases hhold : ∃ j, IsMember R u j ∧ (decode (R.lt u j).reg).stage = 4
  swap
  · push Not at hhold
    exact hnb ⟨⟨i, hi⟩, fun p q hp hq =>
      ⟨(hex p hp (hhold p hp)).2.2.2.2.2.trans (hex q hq (hhold q hq)).2.2.2.2.2.symm,
        (hex p hp (hhold p hp)).1⟩⟩
  have hholder : ∀ j, IsMember R u j → (decode (R.lt u j).reg).stage = 4 → DX.Hold R u h r0 x j :=
    fun j hj h4 => (P6 j hj).resolve_right (fun hh => DSC.ne_of h4 hh.1 (by decide))
  obtain ⟨j, hj, hj4⟩ := hhold
  obtain ⟨-, hjr, hjm, hjh, hjx⟩ := hholder j hj hj4
  have hk := TC.rg_decRec hjr
  have hy' := hy (by rw [hK]; decide)
  have hyx : y ≠ x := by
    have := hc.tgt j hj hj4 (Or.inl (hk.1.trans hK))
    rw [hjx, hk.2.1, ← hy'] at this
    exact this
  have hDfs : TC.DfsRec R u j := ⟨hj, hj4, hjm, Or.inr (Or.inl (hk.1.trans hK))⟩
  have hAck : TC.Acked R u j := by
    intro o' _ hlo' _
    have : o' = o := R.hlab (hlo'.trans (hjh.trans hlo.symm))
    subst this
    rw [hk.2.2.2.1]; exact T1
  have hcnt := (hc.count j hDfs).1 hAck
  have hBC : (Finset.univ.filter (fun b => IsMember R u b ∧ (decode (R.lt u b).reg).stage ≠ 4)) =
      (Finset.univ.filter (fun b => R.pos u b = R.pos u i ∧ IsMember R u b ∧
        ((decode (R.lt u b).reg).stage = 0 ∨ (decode (R.lt u b).reg).stage = 4))) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb, hb4⟩
      have hd := hex b hb hb4
      exact ⟨hd.2.2.2.2.2.trans hpi.symm, hb, Or.inl hd.1⟩
    · rintro ⟨hp, hb, -⟩
      exact ⟨hb, fun h4 => hyx (hpi.symm.trans (hp.symm.trans (hholder b hb h4).2.2.2.2))⟩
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
  have hnv := hc.homes.2.2.2 j ⟨hj, hj4, hk.1.trans hK, hjd⟩
  have hhome := hc.tree.2.1 j ⟨hj, hj4, hjd, Or.inl (hk.1.trans hK)⟩
  rw [hjx, hk.2.1, ← hy'] at hhome
  exact hnv ⟨u, le_rfl, a', ha1, hpa.trans (hpi.trans hhome.symm)⟩

/-- One round of the execution: holders come from holders only. -/
theorem DX.exec_step {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k}
    {t0 : ℕ} (hinit : InitState R t0) {u : ℕ} (hu : t0 ≤ u)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) {o : Fin k}
    {h : ℕ} {r0 : Reg} {x y : Fin n} (hlo : R.lab o = h)
    (hdn : r0.dkind ≠ 2 → r0.dnew = 0) (hdn2 : r0.dkind = 2 → r0.dnew = r0.dhead + 1)
    (hy : r0.dkind ≠ 1 → y = TC.mvP R.G x r0.dport) (hy1 : r0.dkind = 1 → y = x)
    (hK : r0.dkind = 1 ∨ r0.dkind = 2 ∨ r0.dkind = 3) (hdm : r0.dkind ≠ 2 → r0.dmode = 0)
    (hnb : ¬ Barrier R u) (hX : DX.Exec R u o h r0 x y) :
    DX.Exec R (u + 1) o h r0 x y ∧ ∀ i, IsMember R (u + 1) i →
      (decode (R.lt (u + 1) i).reg).stage = 4 →
      IsMember R u i ∧ (decode (R.lt u i).reg).stage = 4 := by
  have hX0 := hX
  obtain ⟨T1, T2, P6⟩ := hX
  have hne := hc.basic.2.1
  have hhold : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 → DX.Hold R u h r0 x i :=
    fun i hi h4 => (P6 i hi).resolve_right (fun hh => DSC.ne_of h4 hh.1 (by decide))
  have hnoack : ∀ c, (((R.lt u c).mem.data.val = 1 ∧ ∃ g, IsMember R u g ∧ R.pos u g = R.pos u c ∧
            (decode (R.lt u g).reg).mode = 0 ∧ (decode (R.lt u g).reg).head = R.lab c ∧
            (decode (R.lt u g).reg).stage = 4 ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u g).reg).dtgt) ∨
          (IsMember R u c ∧ (decode (R.lt u c).reg).stage = 4 ∧
            (decode (R.lt u c).reg).mode = 0 ∧ (decode (R.lt u c).reg).head = R.lab c ∧
            (decode (R.lt u c).reg).tick ≠ (decode (R.lt u c).reg).dtgt)) → False := by
    intro c hcase
    have hco := DSC.ack_owner4 hlo (fun i hi h4 _ => (hhold i hi h4).2.2.2.1) hcase
    subst hco
    rcases hcase with ⟨-, g, hg, -, -, -, hg4, htk⟩ | ⟨hm, hm4, -, -, htk⟩
    · exact htk (T1.trans (TC.rg_decRec (hhold g hg hg4).2.1).2.2.2.1.symm)
    · exact htk (T1.trans (TC.rg_decRec (hhold c hm hm4).2.1).2.2.2.1.symm)
  have hkeep : ∀ c, ((R.lt u c).mem.data.val ≠ 2 →
        (decode (R.lt (u + 1) c).reg).tick = (decode (R.lt u c).reg).tick) ∧
      ((R.lt u c).mem.data.val = 1 → (R.lt (u + 1) c).mem.data.val = 1) := by
    intro c
    rcases (DSC.f_run R hc c).2 with e | ⟨-, hcase⟩
    · exact e.2.2
    · exact (hnoack c hcase).elim
  have hrole : ∀ c, IsMember R (u + 1) c → IsMember R u c := by
    intro c hc'
    rcases DSC.role_cases (R.lt u c).mem.data.isLt (hne c) with h1 | h23
    · rcases hc' with h | h <;> rw [(hkeep c).2 h1] at h <;> exact absurd h (by decide)
    · exact h23
  have main : ∀ i, IsMember R (u + 1) i →
      ((decode (R.lt u i).reg).stage = 4 ∧ DX.Hold R (u + 1) h r0 x i) ∨
        DX.Done R (u + 1) r0 y i := by
    intro i hi
    have hiu := hrole i hi
    rcases P6 i hiu with ⟨hs4, hr, hm, hh, hp⟩ | ⟨hs0, hl, hg, hm, hh, hp⟩
    · have hk := TC.rg_decRec hr
      rcases TC.gc_run R hc i hiu with ⟨-, -, e3, e4, -, e6, e7, e8, -⟩ |
          ⟨-, -, -, -, hcase⟩ | ⟨hs3, -⟩ | ⟨hs0, -⟩
      · left
        refine ⟨hs4, e6.mpr hs4, (e7 hs4).trans hr, e3.trans hm, e4.trans hh, ?_⟩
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
          refine ⟨hs0', ?_, ?_, ?_, ?_, ?_⟩
          · rw [hdn (by rw [hK1]; decide)]; exact Nat.succ_ne_zero _
          · rw [hg', ← hdG, hk.2.2.2.2.1]
          · rw [hm', hm, hdm (by rw [hK1]; decide)]
          · rw [hh', ← hdH, hk.2.2.2.2.2.1]
          · rw [hp', hp, hy1 hK1]
        · exfalso
          rcases hi with h | h <;> rw [hr1] at h <;> exact absurd h (by decide)
        · refine ⟨hs0', fun e => hdn' (by rw [hk.2.2.1]; exact e.symm), by rw [hg', hk.2.2.2.2.1],
            by rw [hm', hk.2.2.2.2.2.2.1], by rw [hh', hk.2.2.2.2.2.1], ?_⟩
          rw [hp', hp, hk.2.1, hy (by rw [← hk.1]; exact hk1)]
      · exfalso; exact DSC.ne_of hs4 hs3 (by decide)
      · exfalso; exact DSC.ne_of hs4 hs0 (by decide)
    · right
      rcases TC.gc_run R hc i hiu with ⟨-, e2, e3, e4, -, -, -, e8, e9, -⟩ |
          ⟨hs4, -⟩ | ⟨hs3, -⟩ | ⟨-, hm0, -, -, -, -, -, -, -, a', hpa, ha1, hcard, -⟩
      · rcases e9 hs0 with h0 | ⟨-, hm0, ⟨a', hpa, hla, -⟩, hcard⟩
        · refine ⟨h0, hl, e2.trans hg, e3.trans hm, e4.trans hh, ?_⟩
          rcases e8 with e | ⟨-, h12, -⟩
          · exact e.trans hp
          · exfalso
            rcases h12 with h1 | h2
            · exact DSC.ne_of hs0 h1 (by decide)
            · exact DSC.ne_of hs0 h2 (by decide)
        · have hd0 : r0.dmode = 0 := hm.symm.trans hm0
          refine (DSC.no_advance hc hlo hdn hdn2 hy hK hnb ⟨T1, T2⟩ (fun b hb => ?_) i hiu hs0 a'
            hpa hla hcard).elim
          rcases P6 b hb with q | ⟨q1, q2, q3, q4, q5⟩
          · exact Or.inl q
          · exact Or.inr ⟨q1, q2, q3, q4.trans hd0, q5⟩
      · exfalso; exact DSC.ne_of hs0 hs4 (by decide)
      · exfalso; exact DSC.ne_of hs0 hs3 (by decide)
      · exfalso
        have hK2 : r0.dkind = 2 := by
          by_contra hk2
          exact hm0 (hm.trans (hdm hk2))
        exact DX.no_decide hc hlo hy hK2 hnb hX0 i hiu hs0 a' hpa ha1 hcard
  refine ⟨⟨((hkeep o).1 T2).trans T1, fun h2 => T2 (DSC.no_new_two R hinit u hu o h2), fun i hi => ?_⟩,
    fun i hi h4 => ⟨hrole i hi, ?_⟩⟩
  · rcases main i hi with ⟨-, q⟩ | q
    · exact Or.inl q
    · exact Or.inr q
  · rcases main i hi with ⟨q, -⟩ | q
    · exact q
    · exact (DSC.ne_of h4 q.1 (by decide)).elim

/-- Executing a record other than a stop record settles the agent or returns it to stage `ARR`. -/
theorem DX.exec_out (me : View) (h6 : me.r.dkind ≠ 6) :
    (execute me).role = 1 ∨ (execute me).reg.stage = 0 := by
  rcases DSC.exec_cases me with ⟨-, e⟩ | ⟨e6, -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
  · rw [e]; exact Or.inr rfl
  · exact absurd e6 h6
  · rw [e]; exact Or.inl rfl
  · rw [e]; exact Or.inr rfl

/-- **Epoch 3**: an activated holder no longer holds the record. -/
theorem DX.exec_act {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {u : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (hc : TC.Cert R u home disc) {o : Fin k}
    {h : ℕ} {r0 : Reg} {x y : Fin n} (hlo : R.lab o = h) (hn6 : r0.dkind ≠ 6)
    (hX : DX.Exec R u o h r0 x y) (i : Fin k) (hi : IsMember R u i)
    (h4 : (decode (R.lt u i).reg).stage = 4) (ha : i ∈ R.act u) :
    ¬ (IsMember R (u + 1) i ∧ (decode (R.lt (u + 1) i).reg).stage = 4) := by
  obtain ⟨T1, -, P6⟩ := hX
  obtain ⟨-, hr, hm, hh, -⟩ := (P6 i hi).resolve_right (fun q => DSC.ne_of h4 q.1 (by decide))
  have hk := TC.rg_decRec hr
  obtain ⟨out, hout, hdec, hrol, -⟩ := TC.tk_bridge R u i ha (hc.basic.1 i) (hc.basic.2.1 i)
  have hs := DX.sm4ex (R.G.degree (R.pos u i)) (sh_revOf (R.G.rev (R.pos u i)))
    (viewOf (R.lt u i)) (sh_osOf (coLights (R.pos u) (R.lt u) i)) h4 hm (fun ov hov => by
      obtain ⟨a, -, hla, rfl, -⟩ := DSC.find_lab R u i _ (fun v => v.role == 1 || isMem v) hov
      have : a = o := R.hlab (hla.trans (hh.trans hlo.symm))
      subst this
      exact T1.trans hk.2.2.2.1.symm) (fun hl => by
      have : i = o := R.hlab ((DSC.viewOf_lab R u i).symm.trans (hl.trans (hh.trans hlo.symm)))
      subst this
      exact T1.trans hk.2.2.2.1.symm)
  rw [DP.step_eq23 (show (viewOf (R.lt u i)).role = 2 ∨ (viewOf (R.lt u i)).role = 3 from hi),
    hs] at hout
  have ho := DX.exec_out (viewOf (R.lt u i)) (fun e6 => hn6 (hk.1.symm.trans e6))
  rw [hout] at ho
  rintro ⟨hm', h4'⟩
  rw [hdec, (DSC.fin D k out.reg).2.2.2.2.1] at h4'
  unfold IsMember at hm'
  rw [hrol] at hm'
  rcases ho with e | e
  · rw [e] at hm'; exact absurd hm' (by decide)
  · rw [e, Nat.zero_min] at h4'; exact absurd h4' (by decide)

/-- **Decision and execution** of a DFS batch, given the three consistency facts at the `Returned` round (anchor records unique, jobs distinct and in range, an unsettled member). -/
theorem rootedRule_decide_of : ∃ E : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → (∀ u, t0 ≤ u → MacroInv R u) →
    ∀ t, t0 ≤ t → Returned R t →
    (∀ i j, IsMember R t i → IsMember R t j → (R.lt t i).mem.data.val = 3 →
      (R.lt t j).mem.data.val = 3 → 2 ≤ (decode (R.lt t i).reg).fLab →
      (decode (R.lt t i).reg).fLab = (decode (R.lt t j).reg).fLab →
      (decode (R.lt t i).reg).aPort = (decode (R.lt t j).reg).aPort → i = j) →
    ((∀ i j, IsMember R t i → IsMember R t j → 0 < (decode (R.lt t i).reg).job →
      (decode (R.lt t i).reg).job = (decode (R.lt t j).reg).job → i = j) ∧
    (∀ i o, IsMember R t i → R.lab o = (decode (R.lt t i).reg).head →
      0 < (decode (R.lt t i).reg).job →
      (decode (R.lt t i).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
        (fun q => if h : q < D then (R.G.rev (R.pos t i) ⟨q, h⟩).val else 0)
        (decode (R.lt t o).reg)).length)) →
    (∃ i, IsMember R t i ∧ (R.lt t i).mem.data.val = 2) →
    ∀ r, EpochsBy (fun u => R.act (t + u)) E r →
      ∃ t', t < t' ∧ t' ≤ t + r ∧ (AllSettled R t' ∨ (¬ Barrier R (t' - 1) ∧ Barrier R t')) := by
  classical
  refine ⟨3, fun n D k R hroot t0 hinit hinv t ht hret _ _ _ r hr => ?_⟩
  obtain ⟨G, h, hG, hGpos, hposA, hctx, hown⟩ := hret
  obtain ⟨s2, hs2, ⟨s1, hs1, ⟨s0, hs0, -, E1⟩, E2⟩, E3⟩ := hr
  have hcert := DSC.cert_of_init R hroot hinit
  obtain ⟨i0, hi0'⟩ := Finset.card_pos.mp (hG ▸ hGpos)
  have hi0 : IsMember R t i0 := (Finset.mem_filter.mp hi0').2
  obtain ⟨o, hlo, hpo0, -⟩ := hown i0 hi0
  obtain ⟨homeT, discT, hcT⟩ := hcert t ht
  have ho : (R.lt t o).mem.data.val ≠ 2 := by
    rcases hcT.mode.2.1 i0 hi0 (hctx i0 hi0).2.2.2 (by rw [(hctx i0 hi0).1]; decide) o
      (hlo.trans (hctx i0 hi0).2.2.1.symm) with e | e <;> rw [e] <;> decide
  have hP0 : DSC.Pre R t t o h G :=
    ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl,
      fun i hi => ⟨(hctx i hi).2.2.2, (hctx i hi).2.2.1, (hctx i hi).2.1⟩,
      fun i hi h4 => (DSC.ne_of h4 (hctx i hi).1 (by decide)).elim,
      Or.inr ⟨i0, hi0, by rw [(hctx i0 hi0).1]; decide⟩⟩
  have hW0 : DX.Wait R t o (R.pos t i0) :=
    ⟨hpo0, fun i hi => ⟨hposA i i0 hi hi0, Or.inl (hctx i hi).1⟩⟩
  -- epochs 1 and 2: the owner flips its tick
  have hex : ∃ m, m < s2 ∧
      (decode (R.lt (t + m + 1) o).reg).tick ≠ (decode (R.lt (t + m) o).reg).tick := by
    by_contra hno
    push Not at hno
    have hP : ∀ m, m ≤ s2 → DSC.Pre R t (t + m) o h G := fun m hm =>
      DSC.pre_iter R hroot hinit ht hlo ho hP0 (t + m) (by omega) (fun v h1 h2 => by
        have := hno (v - t) (by omega)
        rwa [show t + (v - t) = v by omega] at this)
    have hW : ∀ m, m ≤ s2 → DX.Wait R (t + m) o (R.pos t i0) := by
      intro m
      induction m with
      | zero => exact fun _ => hW0
      | succ m ih =>
        intro hm
        obtain ⟨hm', dc', hcU⟩ := hcert (t + m) (by omega)
        exact DX.wait_step hcU ho (hP m (by omega)) (hP (m + 1) hm) (ih (by omega))
    have hmem : ∀ m, m ≤ s2 → ∀ i, IsMember R (t + m) i ↔ IsMember R t i := by
      intro m hm i; unfold IsMember; rw [(hP m hm).1 i]
    have h4s : ∀ i, IsMember R t i → ∀ m, s1 ≤ m → m ≤ s2 →
        (decode (R.lt (t + m) i).reg).stage = 4 := by
      intro i hi
      obtain ⟨v, hv1, hv2, hva⟩ := E1 i
      have hstart : (decode (R.lt (t + (v + 1)) i).reg).stage = 4 := by
        obtain ⟨hm', dc', hcU⟩ := hcert (t + v) (by omega)
        exact DX.decide_act hcU hlo ho (hP v (by omega)) (hW v (by omega)) hG i
          ((hmem v (by omega) i).mpr hi) hva
      have hstay : ∀ m, v + 1 ≤ m → m ≤ s2 → (decode (R.lt (t + m) i).reg).stage = 4 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact fun _ => hstart
        | succ m hm ih =>
          intro hm2
          obtain ⟨hm', dc', hcU⟩ := hcert (t + m) (by omega)
          have hPm := hP m (by omega)
          have him := (hmem m (by omega) i).mpr hi
          exact ((DSC.quiet hcU i him (hPm.2.2.2.2.1 i him).1 (hPm.2.2.2.2.2.1 i him)).2.2.2.2.2.1
            (ih (by omega))).1
      exact fun m h1 h2 => hstay m (by omega) h2
    obtain ⟨v, hv1, hv2, hva⟩ := E2 o
    obtain ⟨hm', dc', hcU⟩ := hcert (t + v) (by omega)
    exact DX.ack_act hcU hlo ho (hP v (by omega)) (hW v (by omega)) hG i0
      ((hmem v (by omega) i0).mpr hi0)
      (fun i hi => h4s i ((hmem v (by omega) i).mp hi) v hv1 (by omega)) hva (hno v hv2)
  -- the acknowledgement round `a`
  have hspec := Nat.find_spec hex
  have hmin : ∀ v, t ≤ v → v < t + Nat.find hex →
      (decode (R.lt (v + 1) o).reg).tick = (decode (R.lt v o).reg).tick := by
    intro v h1 h2
    have := Nat.find_min hex (show v - t < Nat.find hex by omega)
    push Not at this
    rw [show t + (v - t) = v by omega] at this
    exact this (by omega)
  generalize Nat.find hex = m at hspec hmin
  obtain ⟨hms, hflip⟩ := hspec
  have hta : t ≤ t + m := Nat.le_add_right _ _
  have ha2 : t + m + 1 ≤ t + s2 := by omega
  generalize t + m = a at hflip hmin hta ha2
  obtain ⟨PA, -, -, -, PD, PE, -⟩ := DSC.pre_iter R hroot hinit ht hlo ho hP0 a hta hmin
  obtain ⟨homeA, discA, hcA⟩ := hcert a (by omega)
  have ho_a : (R.lt a o).mem.data.val ≠ 2 := by rw [PA o]; exact ho
  obtain ⟨w, hw, hpw, hall, -, -, htk, hpo, ho'⟩ := DSC.ack_round hcA hlo ho_a PD PE hflip
  have F1 := DSC.dd_tick (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G
  have F4 := DSC.dd_k2 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G
  have F5 := DSC.dd_k3 (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G
  generalize decideDfs (R.G.degree (R.pos a w)) (sh_revOf (R.G.rev (R.pos a w)))
    (viewOf (R.lt a o)) (TC.msAt R a w) G = d at hall F1 F4 F5
  obtain ⟨AA1, AA2, AA3, -⟩ := DSC.after_ack hcA hlo PD PE hall hw hpw (htk.trans F1.symm) hpo ho'
  have e := (hall w hw).2.2
  have hkd : (decode (R.lt a w).reg).dkind = d.kind := congrArg Reg.dkind e
  have hnd : (decode (R.lt a w).reg).dnew = d.new := congrArg Reg.dnew e
  have hhd' : (decode (R.lt a w).reg).dhead = d.head' := congrArg Reg.dhead e
  have hw4 := (hall w hw).2.1
  have hwm := (PD w hw).1
  have hn6 : (decode (R.lt a w).reg).dkind ≠ 6 := (hinv a (by omega)).2.2.2.2.2.1 w hw hw4
  have hK : (decode (R.lt a w).reg).dkind = 1 ∨ (decode (R.lt a w).reg).dkind = 2 ∨
      (decode (R.lt a w).reg).dkind = 3 := by
    rcases (hcA.deck w hw hw4).1 hwm with h1 | h2 | h3 | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exact absurd h6 hn6
  have hdm := (hcA.shape.2.2.2.2.1 w hw hw4 hwm).2.2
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
  obtain ⟨y, hy, hy1⟩ : ∃ y : Fin n, ((decode (R.lt a w).reg).dkind ≠ 1 →
      y = TC.mvP R.G (R.pos a o) (decode (R.lt a w).reg).dport) ∧
      ((decode (R.lt a w).reg).dkind = 1 → y = R.pos a o) :=
    ⟨if (decode (R.lt a w).reg).dkind = 1 then R.pos a o
      else TC.mvP R.G (R.pos a o) (decode (R.lt a w).reg).dport,
      fun h1 => ite_eq_right h1, fun h1 => ite_eq_left h1⟩
  -- epoch 3: the record is executed
  by_contra hcon
  have hX : ∀ u, a + 1 ≤ u → u ≤ t + r →
      ¬ Barrier R u ∧ DX.Exec R u o h (decode (R.lt a w).reg) (R.pos a o) y := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      refine fun _ => ⟨fun hB => ?_, AA2, AA3, fun i hi => Or.inl ⟨(AA1 i hi).1, (AA1 i hi).2.1,
        (AA1 i hi).2.2.1, (AA1 i hi).2.2.2.1, (AA1 i hi).2.2.2.2⟩⟩
      obtain ⟨⟨i, hi⟩, hb2⟩ := hB
      exact DSC.ne_of (AA1 i hi).1 (hb2 i i hi hi).2 (by decide)
    | succ u hu ih =>
      intro hu'
      obtain ⟨hnb, hXu⟩ := ih (by omega)
      obtain ⟨hm', dc', hcU⟩ := hcert u (by omega)
      exact ⟨fun hB => hcon ⟨u + 1, by omega, hu', Or.inr ⟨by simpa using hnb, hB⟩⟩,
        (DX.exec_step hinit (by omega) hcU hlo hdn hdn2 hy hy1 hK hdm hnb hXu).1⟩
  have hmono : ∀ i, ∀ u v, a + 1 ≤ u → u ≤ v → v ≤ t + r →
      (IsMember R v i ∧ (decode (R.lt v i).reg).stage = 4) →
      IsMember R u i ∧ (decode (R.lt u i).reg).stage = 4 := by
    intro i u v hu huv
    induction v, huv using Nat.le_induction with
    | base => exact fun _ q => q
    | succ v hv ih =>
      intro hv' q
      obtain ⟨hnb, hXv⟩ := hX v (by omega) (by omega)
      obtain ⟨hm', dc', hcU⟩ := hcert v (by omega)
      exact ih (by omega)
        ((DX.exec_step hinit (by omega) hcU hlo hdn hdn2 hy hy1 hK hdm hnb hXv).2 i q.1 q.2)
  have hno4 : ∀ i, IsMember R (t + r) i → (decode (R.lt (t + r) i).reg).stage ≠ 4 := by
    intro i hi h4
    obtain ⟨v, hv1, hv2, hva⟩ := E3 i
    have q1 := hmono i (t + v) (t + r) (by omega) (by omega) le_rfl ⟨hi, h4⟩
    have q2 := hmono i (t + v + 1) (t + r) (by omega) (by omega) le_rfl ⟨hi, h4⟩
    obtain ⟨hm', dc', hcU⟩ := hcert (t + v) (by omega)
    exact DX.exec_act hcU hlo hn6 (hX (t + v) (by omega) (by omega)).2 i q1.1 q1.2 hva q2
  obtain ⟨hnb, -, -, P6⟩ := hX (t + r) (by omega) le_rfl
  have hdone : ∀ i, IsMember R (t + r) i → DX.Done R (t + r) (decode (R.lt a w).reg) y i :=
    fun i hi => (P6 i hi).resolve_left (fun q => hno4 i hi q.1)
  by_cases hmem : ∃ i, IsMember R (t + r) i
  · exact hnb ⟨hmem, fun i j hi hj =>
      ⟨(hdone i hi).2.2.2.2.2.trans (hdone j hj).2.2.2.2.2.symm, (hdone i hi).1⟩⟩
  · push Not at hmem
    refine hcon ⟨t + r, by omega, le_rfl, Or.inl (fun i => ?_)⟩
    obtain ⟨-, hne, -⟩ := hinv (t + r) (by omega)
    rcases DSC.role_cases (R.lt (t + r) i).mem.data.isLt (hne i) with h1 | h23
    · exact h1
    · exact absurd h23 (hmem i)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
