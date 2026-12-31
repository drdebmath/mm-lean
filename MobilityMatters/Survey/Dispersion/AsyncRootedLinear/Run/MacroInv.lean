module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroGroup
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroOwner
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMove

@[expose] public section

/-!
# Runs of `rootedRule`: the run invariant after the start phase (hub task 3446 split)

| source | Lean name | status |
|---|---|---|
| (definition) run invariant read by the timing lemmas | `MacroInv` | DEFINED |
| (definition) scouts back at the head in stage `RET` | `Returned` | DEFINED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 4-6 (correctness of the DFS, anchors, Retrace), for `rootedRule` | `macroInv_run` | PROVED here from hub subtasks 3516 (`macroInv_group_run`, C2), 3517 (`macroInv_owner_run`, C3/C4), 3518 (`macroInv_move_run`, C5/C6); C0/C1 by `basic_run` (here, from `Run/Init.lean`) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
/-- **The run invariant** after the start phase (the facts the timing lemmas read): (C0) every
agent's team size is `k`; (C1) nobody is fresh; (C2) at a barrier the members agree on the group
size `G` (= the number of members), on the mode `m ≤ 2`, on the head (DFS) or the carried
sibling pointer (Retrace); (C3) at a DFS barrier the owner of the head stands at the node,
settled or travelling with the group; (C4) at a Retrace barrier a settled agent stands at the
node; (C5) no member ever records the stop decision (kind `6`); (C6) a recorded move (kinds
`2`-`5`) leaves through a valid port to another node. -/
def MacroInv {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i, (decode (R.lt t i).reg).kk = k) ∧
  (∀ i, (R.lt t i).mem.data.val ≠ 0) ∧
  (Barrier R t → ∃ G m, (Finset.univ.filter (fun i => IsMember R t i)).card = G ∧ m ≤ 2 ∧
    ∀ i j, IsMember R t i → IsMember R t j →
      (decode (R.lt t i).reg).gsz = G ∧ (decode (R.lt t i).reg).mode = m ∧
      (m = 0 → (decode (R.lt t i).reg).head = (decode (R.lt t j).reg).head) ∧
      (m ≠ 0 → (decode (R.lt t i).reg).carry = (decode (R.lt t j).reg).carry)) ∧
  (Barrier R t → ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    ∃ o, R.lab o = (decode (R.lt t i).reg).head ∧ R.pos t o = R.pos t i ∧
      ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o)) ∧
  (Barrier R t → ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0 →
    ∃ o, R.pos t o = R.pos t i ∧ (R.lt t o).mem.data.val = 1) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    (decode (R.lt t i).reg).dkind ≠ 6) ∧
  (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 4 →
    (decode (R.lt t i).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
    ∃ h : (decode (R.lt t i).reg).dport < D,
      (decode (R.lt t i).reg).dport < R.G.degree (R.pos t i) ∧
        R.G.nbr (R.pos t i) ⟨(decode (R.lt t i).reg).dport, h⟩ ≠ R.pos t i)

open Classical in
/-- **Scouts returned** (DFS mode): the `G > 0` members stand on one node, all in stage `RET`
(`3`), with group size `G` (= the number of members), a common head `h` and mode `0`, and the
owner of `h` stands at that node, settled or travelling with the group. -/
def Returned {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∃ G h, (Finset.univ.filter (fun i => IsMember R t i)).card = G ∧ 0 < G ∧
    (∀ i j, IsMember R t i → IsMember R t j → R.pos t i = R.pos t j) ∧
    (∀ i, IsMember R t i → (decode (R.lt t i).reg).stage = 3 ∧
      (decode (R.lt t i).reg).gsz = G ∧ (decode (R.lt t i).reg).head = h ∧
      (decode (R.lt t i).reg).mode = 0) ∧
    ∀ i, IsMember R t i → ∃ o, R.lab o = h ∧ R.pos t o = R.pos t i ∧
      ((R.lt t o).mem.data.val = 1 ∨ IsMember R t o)

/-! Helpers (hub task 3456): clauses C0, C1 (`basic_run`, PROVED here); C2 (#3516), C3/C4 (#3517),
C5/C6 (#3518) are the sibling subtasks. -/

theorem walk_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).role = me.role := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals rfl

theorem execute_role (me : View) : (execute me).role = 1 ∨ (execute me).role = me.role := by
  unfold execute
  simp only []
  split_ifs <;> simp

theorem stepMember_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepMember deg revN me os).role = 1 ∨ (stepMember deg revN me os).role = me.role := by
  unfold stepMember
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first | exact Or.inr (walk_role _ _ _ _) | exact execute_role _ | simp

theorem stepSettled_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (stepSettled deg revN me os).role = 1 ∨ (stepSettled deg revN me os).role = 3 := by
  unfold stepSettled
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp

theorem step_role (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h1 : 1 ≤ me.role) (h3 : me.role ≤ 3) :
    1 ≤ (step deg revN me os).role ∧ (step deg revN me os).role ≤ 3 := by
  obtain h | h | h : me.role = 1 ∨ me.role = 2 ∨ me.role = 3 := by omega
  · simp only [step, h]
    rcases stepSettled_role deg revN me os with h' | h' <;> omega
  · simp only [step, h]
    rcases stepMember_role deg revN me os with h' | h' <;> omega
  · simp only [step, h]
    rcases stepMember_role deg revN me os with h' | h' <;> omega

theorem roleFin_val {x : ℕ} (h : x < rootedDs) : (roleFin x).val = x := by
  simp [roleFin, h]

theorem rule_basic {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (h1 : 1 ≤ own.mem.data.val)
    (h3 : own.mem.data.val ≤ 3) :
    (decode (rootedRule D deg rv own others).1.reg).kk = (decode own.reg).kk ∧
      1 ≤ (rootedRule D deg rv own others).1.mem.data.val ∧
      (rootedRule D deg rv own others).1.mem.data.val ≤ 3 := by
  have hr := step_role deg (fun q => if h : q < D then (rv ⟨q, h⟩).val else 0) (viewOf own)
    (((others.map toKey).sort (· ≤ ·)).map fromKey) h1 h3
  have hne : ((viewOf own).role == 0) = false := by
    show (own.mem.data.val == 0) = false
    simp; omega
  have hlt : (step deg (fun q => if h : q < D then (rv ⟨q, h⟩).val else 0) (viewOf own)
    (((others.map toKey).sort (· ≤ ·)).map fromKey)).role < rootedDs := by
    show _ < 4; omega
  simp only [rootedRule, decode_encode, finish, Reg.clamp_kk, teamSize, hne, roleFin_val hlt]
  refine ⟨?_, hr.1, hr.2⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact min_eq_left (by omega)

/-- C0 and C1 with the role bound, after the start phase. -/
theorem basic_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0) :
    ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧ 1 ≤ (R.lt u i).mem.data.val ∧
      (R.lt u i).mem.data.val ≤ 3 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro i
    have hv := hinit.2 i
    have hk : (decode (R.lt t0 i).reg).kk = (viewOf (R.lt t0 i)).r.kk := rfl
    have hro : (R.lt t0 i).mem.data.val = (viewOf (R.lt t0 i)).role := rfl
    have e2 := tgtView_role_ne k (R.lab i)
    have e3 : (tgtView k (R.lab i)).role < 4 := tgtView_role_lt k (R.lab i)
    have hk' : (decode (R.lt t0 i).reg).kk = k := by rw [hk, hv]; exact tgtView_kk k (R.lab i)
    have hro' : (R.lt t0 i).mem.data.val = (tgtView k (R.lab i)).role := by rw [hro, hv]; rfl
    refine ⟨hk', ?_, ?_⟩ <;> omega
  | succ u _ ih =>
    intro i
    by_cases ha : i ∈ R.act u
    · have e := (R.hact u i ha).2
      obtain ⟨h0, h1, h3⟩ := ih i
      have hb := rule_basic (deg := R.G.degree (R.pos u i)) (rv := R.G.rev (R.pos u i))
        (others := coLights (R.pos u) (R.lt u) i) h1 h3
      generalize rootedRule D (R.G.degree (R.pos u i)) (R.G.rev (R.pos u i)) (R.lt u i)
        (coLights (R.pos u) (R.lt u) i) = out at e hb
      rw [e]
      exact ⟨hb.1.trans h0, hb.2.1, hb.2.2⟩
    · rw [(R.hidle u i ha).2]
      exact ih i

/-- **The invariant holds after the start phase** on every run from a rooted start. -/
theorem macroInv_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ u, t0 ≤ u → MacroInv R u := by
  have hb := basic_run R hinit
  have hg := macroInv_group_run R hroot hinit hb
  have ho := macroInv_owner_run R hroot hinit hb hg
  have hm := macroInv_move_run R hroot hinit hb hg ho
  intro u hu
  exact ⟨fun i => (hb u hu i).1, fun i => by have := (hb u hu i).2.1; omega, hg u hu,
    (ho u hu).1, (ho u hu).2, (hm u hu).1, (hm u hu).2⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
