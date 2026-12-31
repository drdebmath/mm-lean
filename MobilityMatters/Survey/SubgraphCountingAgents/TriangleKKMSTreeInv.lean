module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

@[expose] public section

/-!
# Token-head rule, piece P5: parent and child ports inside the groups (I3)

Piece P5 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P5 | `tree_inv` | PROVED |
| own variant: what one unit does to the tree fields of a node | `unit_tx` (about the definition `Tx`) | PROVED |
| own variant: one unit keeps I3 and `Nx` | `tree_unit` | PROVED |

**Proof.**  Induction on the unit.  `Tx` compares the record of a settler after slot 0 with its record
before slot 5: the tree fields are kept, or the token of the own group arrived (in pass 1 with a new
child port), or the node was captured (no child ports, pass 1).  `Nx` says that the port found by a
finished probe does not lead into the own group, so a token of pass 1 that arrives in its own group
came back from a child.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSTreeInv

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## What one unit does to the tree fields of a node -/

/-- The token of the settler `h` in round `B` goes through its port `p` to the node `v`, where it
enters by the port `pin`. -/
structure Arr (R : PhaseRun tkRule w k) (B : ℕ) (v : Fin w.n) (h : Fin k) (p : ℕ) (fw : Bool)
    (pin : ℕ) : Prop where
  hd : Hd R B h
  tg : tgt (rc R B h) = some (p, fw)
  out : Lead w (R.pos B h) p v
  back : Lead w v pin (R.pos B h)

/-- **The tree fields of the settler `i` of the node `v`**, whose record is `m`, against round `B`:
nothing changed (or a pass ended at the root); the token of the own group arrived; or a token captured
the node. -/
inductive Tx (R : PhaseRun tkRule w k) (B : ℕ) (i : Fin k) (v : Fin w.n) (m : St) : Prop
  | keep (hs : Se R B i) (hv : R.pos B i = v) (hg : toLex (m.gl, m.gb) = gp R B i)
      (hpar : m.par = (rc R B i).par) (hkids : m.kids = (rc R B i).kids)
      (hh : m.head = true → Hd R B i ∧ ((m.pass = (rc R B i).pass ∧ m.pdone = (rc R B i).pdone ∧
        m.nxt = (rc R B i).nxt) ∨ (2 ≤ m.pass ∧ (rc R B i).par = 0)))
  | arr (hs : Se R B i) (hv : R.pos B i = v) (hg : toLex (m.gl, m.gb) = gp R B i)
      (hpar : m.par = (rc R B i).par) (hh : m.head = true) (h : Fin k) (p : ℕ) (fw : Bool) (pin : ℕ)
      (ha : Arr R B v h p fw pin) (hgh : gp R B h = gp R B i)
      (hc : ((rc R B h).pass = 1 ∧ m.pass = 1 ∧ m.pdone = false ∧
          m.kids = (rc R B i).kids ||| pbit pin) ∨
        ((rc R B h).pass ≠ 1 ∧ 2 ≤ m.pass ∧ m.kids = (rc R B i).kids))
  | cap (hh : m.head = true) (hkids : m.kids = 0) (hps : m.pass = 1) (hpd : m.pdone = false)
      (hl : Se R B i → gp R B i < toLex (m.gl, m.gb)) (hv : Se R B i → R.pos B i = v)
      (hc : (m.par = 0 ∧ ∀ a, Se R B a → (rc R B a).gb = m.gb → (rc R B a).gl < m.gl) ∨
        ∃ h p fw, Arr R B v h p fw m.par ∧ gp R B h = toLex (m.gl, m.gb))

/-- The settlers of the label of a token have at most its level. -/
theorem dom_gl {R : PhaseRun tkRule w k} {B : ℕ} (hI : Inv R B) {h a : Fin k} (hh : Hd R B h)
    (ha : Se R B a) (hb : (rc R B a).gb = (rc R B h).gb) : (rc R B a).gl ≤ (rc R B h).gl := by
  have := hI.tok.dom h a (Or.inl hh) ha (by rw [tg_se R hh.1]; exact hb)
  rw [tg_se R hh.1] at this
  exact TriangleKKMSPointers.lex_fst this

/-- The two parts of a group. -/
theorem gp_eq {R : PhaseRun tkRule w k} {B : ℕ} {i : Fin k} {l b : ℕ}
    (h : toLex (l, b) = gp R B i) : l = (rc R B i).gl ∧ b = (rc R B i).gb :=
  ⟨congrArg (fun q => (ofLex q).1) h, congrArg (fun q => (ofLex q).2) h⟩

/-- No group has decreased. -/
theorem Tx.le {R : PhaseRun tkRule w k} {B : ℕ} {i : Fin k} {v : Fin w.n} {m : St}
    (hT : Tx R B i v m) (hs : Se R B i) : gp R B i ≤ toLex (m.gl, m.gb) := by
  cases hT with
  | keep _ _ hg => exact hg.ge
  | arr _ _ hg => exact hg.ge
  | cap _ _ _ _ hl => exact (hl hs).le

/-- A node with a token has the largest level of its label. -/
theorem Tx.dom {R : PhaseRun tkRule w k} {B : ℕ} (hI : Inv R B) {i : Fin k} {v : Fin w.n} {m : St}
    (hT : Tx R B i v m) (hh : m.head = true) {a : Fin k} (ha : Se R B a)
    (hb : (rc R B a).gb = m.gb) : (rc R B a).gl ≤ m.gl := by
  cases hT with
  | keep _ _ hg _ _ h =>
    obtain ⟨g1, g2⟩ := gp_eq hg
    rw [g1]; exact dom_gl hI (h hh).1 ha (hb.trans g2)
  | arr _ _ hg _ _ h _ _ _ hA hgh =>
    obtain ⟨g1, g2⟩ := gp_eq (hg.trans hgh.symm)
    rw [g1]; exact dom_gl hI hA.hd ha (hb.trans g2)
  | cap _ _ _ _ _ _ hc =>
    rcases hc with ⟨-, h⟩ | ⟨h, _, _, hA, hgh⟩
    · exact (h a ha hb).le
    · obtain ⟨g1, g2⟩ := gp_eq hgh.symm
      rw [g1]; exact dom_gl hI hA.hd ha (hb.trans g2)

/-- **A token arrives** at a node that does not hold a token of this label. -/
theorem Tx.receive {R : PhaseRun tkRule w k} {B : ℕ} (hI : Inv R B) {i : Fin k} {v : Fin w.n}
    {m : St} (hT : Tx R B i v m) {h : Fin k} {p : ℕ} {fw : Bool} {pin l b ps : ℕ}
    (hA : Arr R B v h p fw pin) (hl : l = (rc R B h).gl) (hb : b = (rc R B h).gb)
    (hps : ps = (rc R B h).pass) (h1 : 1 ≤ ps) (hn : m.head = true → m.gb ≠ b) (deg : ℕ)
    (fw' : Bool) : Tx R B i v (TriangleKKMSRule.receive deg m l b fw' ps pin) := by
  have hv : Se R B i → R.pos B i = v := by
    intro hs
    cases hT with
    | keep _ h => exact h
    | arr _ h => exact h
    | cap _ _ _ _ _ h => exact h hs
  have hgh : gp R B h = toLex (l, b) := by rw [hl, hb]; rfl
  unfold TriangleKKMSRule.receive
  split
  · rename_i hlt
    have hlt : toLex (m.gl, m.gb) < toLex (l, b) := glt_iff.mp hlt
    split
    · refine .cap rfl rfl rfl rfl (fun hs => ((hT.le hs).trans_lt hlt).trans ?_) hv
        (Or.inl ⟨rfl, fun a ha hab => ?_⟩)
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self l))
      · have := dom_gl hI hA.hd ha (Eq.trans hab hb)
        show _ < l + 1
        omega
    · exact .cap rfl rfl rfl rfl (fun hs => (hT.le hs).trans_lt hlt) hv
        (Or.inr ⟨h, p, fw, hA, hgh⟩)
  · split
    · rename_i _ he
      obtain ⟨e1, e2⟩ := he
      cases hT with
      | keep hs hv hg hpar hkids _ =>
        have hgi : gp R B h = gp R B i := by rw [hgh, ← hg, e1, e2]
        split
        · rename_i h2
          exact .arr hs hv hg hpar rfl h p fw pin hA hgi
            (Or.inl ⟨hps.symm.trans h2, h2, rfl, congrArg (· ||| pbit pin) hkids⟩)
        · rename_i h2
          exact .arr hs hv hg hpar rfl h p fw pin hA hgi
            (Or.inr ⟨fun h => h2 (hps.trans h), (by omega : 2 ≤ ps), hkids⟩)
      | arr _ _ _ _ hh => exact absurd e2 (hn hh)
      | cap hh => exact absurd e2 (hn hh)
    · exact hT

/-- The level-up. -/
theorem Tx.levelup {R : PhaseRun tkRule w k} {B : ℕ} (hI : Inv R B) {i : Fin k} {v : Fin w.n}
    {m : St} (hT : Tx R B i v m) (z : Option Ag) (hz : z ≠ none → m.head = true) :
    Tx R B i v (TriangleKKMSRule.levelup z m) := by
  cases z with
  | none => exact hT
  | some z =>
    have hh := hz (by simp)
    refine .cap rfl rfl rfl rfl (fun hs => (hT.le hs).trans_lt ?_) (fun hs => ?_)
      (Or.inl ⟨rfl, fun a ha hab => ?_⟩)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self m.gl))
    · cases hT with
      | keep _ h => exact h
      | arr _ h => exact h
      | cap _ _ _ _ _ h => exact h hs
    · have := hT.dom hI hh ha hab
      show _ < m.gl + 1
      omega

/-- The end of a pass needs a finished probe and the root. -/
theorem tgt_zero {m : St} (h : (tgt m).map Prod.fst = some 0) :
    (m.pass = 1 → m.pdone = true) ∧ m.par = 0 := by
  unfold tgt at h
  split at h
  · simp at h
  · rename_i h1
    refine ⟨fun h2 => ?_, ?_⟩
    · by_contra h3
      exact h1 ⟨h2, by simpa using h3⟩
    · split at h
      · rename_i h2
        exact absurd (Option.some.inj h) h2
      · exact Option.some.inj h

/-- The end of a pass. -/
theorem Tx.endpass {R : PhaseRun tkRule w k} {B : ℕ} (hps : ∀ h, Hd R B h → 1 ≤ (rc R B h).pass)
    {i : Fin k} {v : Fin w.n} {m : St} (hT : Tx R B i v m) (deg : ℕ) :
    Tx R B i v (TriangleKKMSRule.endpass deg m) := by
  unfold TriangleKKMSRule.endpass
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := tgt_zero h.2
    split
    · cases hT with
      | keep hs hv hg hpar hkids hh =>
        obtain ⟨a, b⟩ := hh h.1
        have := hps i a
        refine .keep hs hv hg hpar hkids fun _ => ⟨a, Or.inr ⟨?_, hpar.symm.trans h2⟩⟩
        show 2 ≤ m.pass + 1
        rcases b with b | b <;> omega
      | arr hs hv hg hpar hh h p fw pin hA hgh hc =>
        rcases hc with ⟨-, c1, c2, -⟩ | ⟨c1, c2, c3⟩
        · rw [h1 c1] at c2; simp at c2
        · exact .arr hs hv hg hpar hh h p fw pin hA hgh (Or.inr ⟨c1, Nat.le_succ_of_le c2, c3⟩)
      | cap _ _ c1 c2 => rw [h1 c1] at c2; simp at c2
    · cases hT with
      | keep a b c d e f => exact .keep a b c d e f
      | arr a b c d e f g h i j l n => exact .arr a b c d e f g h i j l n
      | cap a b c d e f g => exact .cap a b c d e f g
  · exact hT

/-- The tree fields after slot 5, with the token of a settler that goes itself. -/
theorem tx5 (R : PhaseRun tkRule w k) {B : ℕ} (hI : Inv R B) (h9 : B % 9 = 5) {i : Fin k}
    (hs : Se R B i) : Tx R B i (R.pos B i) (rc R (B + 1) i) ∧
    ((rc R (B + 1) i).away = true → ∃ p fw, Arr R B (R.pos (B + 1) i) i p fw (rc R (B + 1) i).entry ∧
      (rc R (B + 1) i).tl = (rc R B i).gl ∧ (rc R (B + 1) i).tb = (rc R B i).gb ∧
      (rc R (B + 1) i).tp = (rc R B i).pass) := by
  have ha := (hI.rest.calm i).2.2.1
  rcases slot5_node R hI h9 hs with ⟨h, -⟩ | ⟨p, fw, u, hh, ht, hl, ⟨z, -, -, e, -⟩ | ⟨-, e, e1, e2, e3⟩⟩
  · rw [(h i rfl).1]
    exact ⟨.keep hs rfl rfl rfl rfl fun h => ⟨⟨hs, h⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      fun h => absurd (ha.symm.trans h) (by simp)⟩
  · rw [e]
    exact ⟨.keep hs rfl rfl rfl rfl fun h => absurd h (by simp),
      fun h => absurd (ha.symm.trans h) (by simp)⟩
  · rw [e1, e2]
    exact ⟨.keep hs rfl rfl rfl rfl fun h => ⟨⟨hs, hh⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      fun _ => ⟨p, fw, ⟨⟨hs, hh⟩, ht, hl, e3⟩, rfl, rfl, rfl⟩⟩

/-- The tree fields after slot 6. -/
theorem tx6 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B)
    (hps : ∀ h, Hd R B h → 1 ≤ (rc R B h).pass) {i : Fin k} (hs : Se R B i) :
    Tx R B i (R.pos B i) (rc R (B + 1 + 1) i) := by
  have h9 := F.h9
  obtain ⟨h5, -⟩ := tx5 R F.inv h9 hs
  cases ha : (rc R (B + 1) i).away with
  | true =>
    rcases (slot6_visitor R F.go (by omega) hs ha).2 with ⟨-, e, he⟩ | ⟨j, -, -, e, he⟩
    · rw [he]
      cases h5 with
      | keep a b c d e f => exact .keep a b c d e f
      | arr a b c d e f g h i j l n => exact .arr a b c d e f g h i j l n
      | cap a b c d e f g => exact .cap a b c d e f g
    · rcases slot5_node R F.inv h9 hs with ⟨h, -⟩ | ⟨p, fw, u, -, -, -, ⟨z, -, -, e5, -⟩ | ⟨-, e', e5, -⟩⟩
      · rw [he, (h i rfl).1]
        exact .keep hs rfl rfl rfl rfl fun h => absurd h (by simp)
      · rw [he, e5]
        exact .keep hs rfl rfl rfl rfl fun h => absurd h (by simp)
      · rw [he, e5]
        exact .keep hs rfl rfl rfl rfl fun h => absurd h (by simp)
  | false =>
    have hs1 : Se R (B + 1) i := by unfold Se; rw [F.go.role]; exact hs
    have hho : Ho R (B + 1) i := ⟨hs1, ha⟩
    have hpi := (F.go.ho hho).2
    have h6 : Tx R B i (R.pos B i) (tick (rc R (B + 1) i)) := by
      cases h5 with
      | keep a b c d e f => exact .keep a b c d e f
      | arr a b c d e f g h i j l n => exact .arr a b c d e f g h i j l n
      | cap a b c d e f g => exact .cap a b c d e f g
    rcases (slot6_home R F.go.clk (by omega) hho).2 with ⟨-, he⟩ | ⟨b, hb, hba, hbt, hbp, -, he⟩
    · rw [he]; exact h6
    · have hbB : Se R B b := by unfold Se at hb ⊢; rwa [F.go.role] at hb
      obtain ⟨p, fw, hA, t1, t2, t3⟩ := (tx5 R F.inv h9 hbB).2 hba
      rw [hbp, hpi] at hA
      rw [he]
      refine h6.receive F.inv hA t1 t2 t3 (t3 ▸ hps b hA.hd) (fun hh hgb => ?_) _ _
      have hor := (F.go.se b hbB).2.2.2.2.2.resolve_left fun h => by rw [hba] at h; simp at h
      have : i = b := F.go.tok.uniq i b (Or.inl ⟨hs1, hh⟩) (Or.inl ⟨hb, hor.2.1⟩) (by
        rw [tg_se R hs1, tg_se R hb]
        exact Eq.trans hgb hor.2.2.2.2.1)
      rw [this, hba] at ha; simp at ha

/-- A token that a zombie carries, and its origin. -/
def Zc (R : PhaseRun tkRule w k) (B t : ℕ) : Prop :=
  ∀ c, TriangleKKMSPointers.Cy R t c → ∃ h p fw, Arr R B (R.pos t c) h p fw (rc R t c).entry ∧
    (rc R t c).tl = (rc R B h).gl ∧ (rc R t c).tb = (rc R B h).gb ∧
    (rc R t c).tp = (rc R B h).pass

/-- The carried tokens after slot 6. -/
theorem zc6 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) : Zc R B (B + 1 + 1) := by
  intro c hc
  have h9 := F.h9
  have hr : (rc R (B + 1) c).role ≤ 1 := by rw [F.go.role, ← F.r2]; exact hc.1
  have hz : Zo R B c := by
    rcases F.inv.rest.role c with h | h
    · have h2 := hc.1; rw [F.r2] at h2; unfold Se at h; omega
    · exact h
  obtain ⟨e, ep⟩ := slot6_zo R F.go.clk (by omega) hr
  have ht : (rc R (B + 1) c).tk = true := by have := hc.2; rw [e] at this; exact this
  obtain ⟨j, hj, hjp⟩ := F.inv.rest.host c
  have calm := (F.inv.rest.calm c).2.1
  rw [e, ep]
  rcases slot5_node R F.inv h9 hj with
    ⟨h, -⟩ | ⟨p, fw, u, hh, htg, hl, ⟨z, hzz, -, -, -, hall⟩ | ⟨hl, -⟩⟩
  · rw [(h c hjp.symm).1] at ht
    exact absurd (calm.symm.trans ht) (by simp)
  · obtain ⟨e', e1, e2, e3⟩ := hall c hz hjp.symm
    by_cases hxz : c = z
    · rw [ite_eq_left hxz] at e1
      rw [e1, e2]
      exact ⟨j, p, fw, ⟨⟨hj, hh⟩, htg, hl, e3⟩, rfl, rfl, rfl⟩
    · rw [ite_eq_right hxz] at e1
      rw [e1] at ht
      exact absurd (calm.symm.trans ht) (by simp)
  · exact absurd hjp.symm (hl c hz)

/-- Slots 7 and 8 keep the carried tokens. -/
theorem zc78 {R : PhaseRun tkRule w k} {B t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hZ : Zc R B t) : Zc R B (t + 1) := by
  intro c hc
  have hr : (rc R t c).role ≤ 1 := by rw [← role78 R hM h9]; exact hc.1
  have hc' : TriangleKKMSPointers.Cy R t c := by
    rcases tkn78 R hM h9 (Or.inr hc) with h | h
    · have := h.1; unfold Se at this; omega
    · exact h
  obtain ⟨e, ep⟩ := stay78 R hM h9 hr (Or.inr ⟨c, hc', rfl⟩)
  rw [e, ep]
  exact hZ c hc'

/-- Slots 7 and 8 keep the tree fields. -/
theorem tx78 {R : PhaseRun tkRule w k} {B t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {i : Fin k} {v : Fin w.n} (hT : Tx R B i v (rc R t i)) :
    Tx R B i v (rc R (t + 1) i) := by
  obtain ⟨a, g, l, e, he⟩ := rec78 R hM h9 i
  rw [he]
  cases hT with
  | keep a b c d e f => exact .keep a b c d e f
  | arr a b c d e f g h i j l n => exact .arr a b c d e f g h i j l n
  | cap a b c d e f g => exact .cap a b c d e f g

/-- **One unit for the tree fields**: from slot 5 to the next rest round. -/
theorem unit_tx {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B)
    (hps : ∀ h, Hd R B h → 1 ≤ (rc R B h).pass) {i : Fin k}
    (hi : Se R (B + 1 + 1 + 1 + 1 + 1) i) :
    Tx R B i (R.pos (B + 1 + 1 + 1 + 1 + 1) i) (rc R (B + 1 + 1 + 1 + 1 + 1) i) := by
  have h9 := F.h9
  have hZ := zc78 F.m3 (by omega) (zc78 F.m2 (by omega) (zc6 F))
  have hS : ∀ j, Se R B j → Tx R B j (R.pos B j) (rc R (B + 1 + 1 + 1 + 1) j) ∧
      R.pos (B + 1 + 1 + 1 + 1) j = R.pos B j := by
    intro j hj
    obtain ⟨a1, a2, -⟩ := F.mo j hj
    obtain ⟨b1, b2, -⟩ := (run_slot78 R F.m2 (by omega)).2 j a1
    obtain ⟨-, c2, -⟩ := (run_slot78 R F.m3 (by omega)).2 j b1
    exact ⟨tx78 F.m3 (by omega) (tx78 F.m2 (by omega) (tx6 F hps hj)), c2.trans (b2.trans a2)⟩
  obtain ⟨m, N⟩ := nod_se F.m4 (by omega) hi
  rw [pos0 F.m4 (by omega)]
  have key : Tx R B i (R.pos (B + 1 + 1 + 1 + 1) i) m := by
    have hown := N.own
    unfold owner0 at hown
    cases hp : psi (al R (B + 1 + 1 + 1 + 1) i) with
    | some s =>
      obtain ⟨j, hj, rfl, hho⟩ := psi_some R hp
      obtain rfl : j = i := N.uq j hj hho.1
      rw [hp] at hown
      have hjB : Se R B j := by have := hho.1; unfold Se at this ⊢; rwa [F.r4] at this
      obtain ⟨t1, t2⟩ := hS j hjB
      rw [← t2] at t1
      rcases best0_spec R (B + 1 + 1 + 1 + 1) j with ⟨hb0, -⟩ | ⟨b, hb0, hbp, hbr, hbt, -⟩
      · rw [hb0] at hown
        have : rc R (B + 1 + 1 + 1 + 1) j = m := congrArg Prod.snd (Option.some.inj hown)
        rw [← this]; exact t1
      · rw [hb0] at hown
        have hm : TriangleKKMSRule.receive (w.G.degree (R.pos (B + 1 + 1 + 1 + 1) j))
            (rc R (B + 1 + 1 + 1 + 1) j) (rc R (B + 1 + 1 + 1 + 1) b).tl
            (rc R (B + 1 + 1 + 1 + 1) b).tb (rc R (B + 1 + 1 + 1 + 1) b).tf
            (rc R (B + 1 + 1 + 1 + 1) b).tp (rc R (B + 1 + 1 + 1 + 1) b).entry = m :=
          congrArg Prod.snd (Option.some.inj hown)
        obtain ⟨h, p, fw, hA, e1, e2, e3⟩ := hZ b ⟨hbr, hbt⟩
        rw [hbp] at hA
        rw [← hm]
        refine t1.receive F.inv hA e1 e2 e3 (e3 ▸ hps h hA.hd) (fun hh hgb => ?_) _ _
        have : j = b := F.m4.tok.uniq j b (Or.inl ⟨hho.1, hh⟩) (Or.inr ⟨hbr, hbt⟩) (by
          rw [tg_se R hho.1, tg_zo R hbr]; exact hgb)
        have h2 := hho.1
        unfold Se at h2
        rw [this] at h2; omega
    | none =>
      rw [hp] at hown
      have hn4 : ¬ Se R (B + 1 + 1 + 1 + 1) i := fun hs => psi_none R hp rfl ⟨hs, F.m4.away trivial i hs⟩
      have hn : ¬ Se R B i := fun hs => hn4 (by unfold Se at hs ⊢; rwa [F.r4])
      dsimp only at hown
      split at hown
      · simp at hown
      · have hown := Option.some.inj hown
        have hz := congrArg Prod.fst hown
        have hm := congrArg Prod.snd hown
        dsimp only at hz hm
        rw [hz] at hm
        rcases best0_spec R (B + 1 + 1 + 1 + 1) i with ⟨hb0, -⟩ | ⟨b, hb0, hbp, hbr, hbt, -⟩
        · rw [hb0] at hm
          subst hm
          refine .cap rfl rfl rfl rfl (fun h => absurd h hn) (fun h => absurd h hn)
            (Or.inl ⟨rfl, fun a ha hab => ?_⟩)
          obtain ⟨c, hc, hcl⟩ := F.inv.tok.labS a ha
          have : i = c := R.hlab (Eq.trans hab.symm hcl)
          exact absurd (this ▸ hc) hn
        · rw [hb0] at hm
          subst hm
          obtain ⟨h, p, fw, hA, e1, e2, -⟩ := hZ b ⟨hbr, hbt⟩
          rw [hbp] at hA
          refine .cap rfl rfl rfl rfl (fun h => absurd h hn) (fun h => absurd h hn)
            (Or.inr ⟨h, p, fw, hA, ?_⟩)
          show toLex (_, _) = toLex ((rc R (B + 1 + 1 + 1 + 1) b).tl, (rc R (B + 1 + 1 + 1 + 1) b).tb)
          rw [e1, e2]
  have := (key.levelup F.inv _ (mate0_head (l := al R (B + 1 + 1 + 1 + 1) i)
    (p := (R.lab i, m)))).endpass hps (w.G.degree (R.pos (B + 1 + 1 + 1 + 1) i))
  rw [N.new]
  cases this with
  | keep a b c d e f => exact .keep a b c d e f
  | arr a b c d e f g h i j l n => exact .arr a b c d e f g h i j l n
  | cap a b c d e f g => exact .cap a b c d e f g

/-! ## One unit keeps the tree -/

/-- The port that a finished probe found does not lead into the group of the token. -/
def Nx (R : PhaseRun tkRule w k) (t : ℕ) : Prop :=
  ∀ h, Hd R t h → (rc R t h).pass = 1 → (rc R t h).pdone = true →
    ∀ j, Nb R t h (rc R t h).nxt j → gp R t j ≠ gp R t h

/-- `bk` is the port that leads back. -/
theorem bk_lead (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} {p : ℕ} {u : Fin w.n}
    (h : Lead w (R.pos t i) p u) : Lead w u (bk R t i p) (R.pos t i) := by
  obtain ⟨h0, h1, q, hq, rfl⟩ := h
  have hD : p - 1 < w.D := by have := q.isLt; omega
  have hqq : (⟨p - 1, hD⟩ : Fin w.D) = q := Fin.ext (by show p - 1 = q.val; omega)
  have hv : q.val < w.G.degree (R.pos t i) := by omega
  unfold bk
  rw [dite_eq_left hD, hqq]
  have h2 := w.G.rev_valid _ _ hv
  exact ⟨by omega, by omega, w.G.rev (R.pos t i) q, rfl, w.G.rev_spec _ _ hv⟩

/-- A port of a node with the bitmask `pbit`. -/
theorem testBit_pbit {pin q : ℕ} : (pbit pin).testBit q = true ↔ pin = q + 1 := by
  unfold pbit
  split
  · simp; omega
  · rw [Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    omega

/-- A port leads to one settler. -/
theorem nb_unique {R : PhaseRun tkRule w k} {t : ℕ} (hI : Inv R t) {i j j' : Fin k} {p : ℕ}
    (h : Nb R t i p j) (h' : Nb R t i p j') : j = j' :=
  hI.rest.inj j j' h.2.1 h'.2.1 ((nb_lead R h).unique (nb_lead R h'))

/-- The way from `x` to `i`, or to a place where the way to the root is cut. -/
def Way (R : PhaseRun tkRule w k) (t : ℕ) (x i : Fin k) : Prop :=
  Relation.ReflTransGen (Up R t) x i ∨
    ∃ z, Relation.ReflTransGen (Up R t) x z ∧ (rc R t z).par ≠ 0 ∧ ¬ ∃ y, Up R t z y

/-- What one unit gives: the tree fields, homes and groups. -/
structure Un (R : PhaseRun tkRule w k) (B t : ℕ) : Prop where
  iB : Inv R B
  it : Inv R t
  mo : ∀ i, Se R B i → Se R t i ∧ R.pos t i = R.pos B i ∧ gp R B i ≤ gp R t i
  tx : ∀ i, Se R t i → Tx R B i (R.pos t i) (rc R t i)

/-- Neighbours stay. -/
theorem Un.nb {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) {i j : Fin k} {p : ℕ}
    (hi : Se R B i) (h : Nb R B i p j) : Nb R t i p j := by
  have hl := nb_lead R h
  obtain ⟨a, b, -⟩ := H.mo j h.2.1
  refine lead_nb R a ?_
  rw [b, (H.mo i hi).2.1]; exact hl

/-- The source of an arriving token is a neighbour. -/
theorem Un.src {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) {i h : Fin k} {p pin : ℕ}
    {fw : Bool} (hA : Arr R B (R.pos t i) h p fw pin) : Nb R t i pin h := by
  obtain ⟨a, b, -⟩ := H.mo h hA.hd.1
  exact lead_nb R a (b.symm ▸ hA.back)

/-- A settler without a token keeps its group and its tree fields. -/
theorem Un.old {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) {i : Fin k} (hi : Se R t i)
    (hh : ¬ Hd R t i) : Se R B i ∧ gp R t i = gp R B i := by
  cases H.tx i hi with
  | keep a _ c => exact ⟨a, c⟩
  | arr _ _ _ _ h => exact absurd ⟨hi, h⟩ hh
  | cap h => exact absurd ⟨hi, h⟩ hh

/-- A settler that keeps its group keeps its parent and its children. -/
theorem Un.same {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) {i : Fin k} (hi : Se R B i)
    (hg : gp R t i = gp R B i) : (rc R t i).par = (rc R B i).par ∧
      ∀ q, (rc R B i).kids.testBit q = true → (rc R t i).kids.testBit q = true := by
  cases H.tx i (H.mo i hi).1 with
  | keep _ _ _ d e => exact ⟨d, fun q h => by rw [e]; exact h⟩
  | arr _ _ _ d _ _ _ _ _ _ _ c =>
    refine ⟨d, fun q h => ?_⟩
    rcases c with ⟨-, -, -, c⟩ | ⟨-, -, c⟩
    · rw [c, Nat.testBit_or, h, Bool.true_or]
    · rw [c]; exact h
  | cap _ _ _ _ l => exact absurd hg.symm (l hi).ne

/-- **Parents after the unit**: an old edge, or the edge of a captured node to the source of the
token. -/
theorem Un.up {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) (hT : TreeInv R B) {i j : Fin k}
    (hi : Se R t i) (hu : Up R t i j) : Se R B j ∧ gp R t j = gp R B j ∧
      ((Se R B i ∧ gp R t i = gp R B i ∧ Up R B i j) ∨
        ¬ (Se R B i ∧ gp R t i = gp R B i)) := by
  have old : Se R B i → gp R t i = gp R B i → (rc R t i).par = (rc R B i).par →
      Se R B j ∧ gp R t j = gp R B j ∧ ((Se R B i ∧ gp R t i = gp R B i ∧ Up R B i j) ∨
        ¬ (Se R B i ∧ gp R t i = gp R B i)) := by
    intro hs hg hp
    have hn := hu.1
    rw [hp] at hn
    obtain ⟨j', h1, h2⟩ := hT.par i hs (nb_lead R hn).1
    obtain rfl := nb_unique H.it hn (H.nb hs h1)
    have h3 : gp R B j = gp R B i :=
      le_antisymm (((H.mo j h1.2.1).2.2.trans hu.2.le).trans hg.le) h2
    exact ⟨h1.2.1, hu.2.trans (hg.trans h3.symm), Or.inl ⟨hs, hg, h1, h3⟩⟩
  cases H.tx i hi with
  | keep a _ c d => exact old a c d
  | arr a _ c d => exact old a c d
  | cap _ _ _ _ l _ c =>
    rcases c with ⟨c, -⟩ | ⟨h, p, fw, hA, hg⟩
    · exact absurd c (nb_lead R hu.1).1
    · obtain rfl := nb_unique H.it hu.1 (H.src hA)
      exact ⟨hA.hd.1, hu.2.trans hg.symm, Or.inr fun h => (l h.1).ne h.2.symm⟩

/-- An old edge stays, when the parent keeps its group. -/
theorem Un.up' {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) {i j : Fin k} (hi : Se R B i)
    (hg : gp R t i = gp R B i) (hu : Up R B i j) (hj : gp R t j = gp R B j) : Up R t i j := by
  refine ⟨?_, hj.trans (hu.2.trans hg.symm)⟩
  rw [(H.same hi hg).1]
  exact H.nb hi hu.1

/-- **A way to the root** stays, or it is cut. -/
theorem Un.way {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) (hT : TreeInv R B) {x i : Fin k}
    (hx : Se R B x) (hg : gp R t x = gp R B x) (h : Way R B x i) : Way R t x i := by
  have key : ∀ y, Relation.ReflTransGen (Up R B) x y →
      (Relation.ReflTransGen (Up R t) x y ∧ Se R B y ∧ gp R t y = gp R B y) ∨
      ∃ z, Relation.ReflTransGen (Up R t) x z ∧ (rc R t z).par ≠ 0 ∧ ¬ ∃ y, Up R t z y := by
    intro y hy
    induction hy with
    | refl => exact Or.inl ⟨.refl, hx, hg⟩
    | tail _ hu ih =>
      rename_i y z _
      rcases ih with ⟨h1, h2, h3⟩ | h
      · by_cases hz : gp R t z = gp R B z
        · exact Or.inl ⟨h1.tail (H.up' h2 h3 hu hz), hu.1.2.1, hz⟩
        · refine Or.inr ⟨y, h1, ?_, ?_⟩
          · rw [(H.same h2 h3).1]; exact (nb_lead R hu.1).1
          · rintro ⟨y', hy'⟩
            have hn := hy'.1
            rw [(H.same h2 h3).1] at hn
            obtain rfl := nb_unique H.it hn (H.nb h2 hu.1)
            exact hz (hy'.2.trans (h3.trans hu.2.symm))
      · exact Or.inr h
  rcases h with h | ⟨z, h, h1, h2⟩
  · rcases key i h with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · rcases key z h with ⟨h3, h4, h5⟩ | h
    · refine Or.inr ⟨z, h3, ?_, ?_⟩
      · rw [(H.same h4 h5).1]; exact h1
      · rintro ⟨y, hy⟩
        rcases (H.up hT (H.mo z h4).1 hy).2.2 with ⟨-, -, h6⟩ | h6
        · exact h2 ⟨y, h6⟩
        · exact h6 ⟨h4, h5⟩
    · exact Or.inr h

/-- A token of pass 1 that arrives in its own group came back from a child. -/
theorem Un.child {R : PhaseRun tkRule w k} {B t : ℕ} (H : Un R B t) (hN : Nx R B)
    {i h : Fin k} {p pin : ℕ} {fw : Bool} (hi : Se R B i) (hA : Arr R B (R.pos t i) h p fw pin)
    (hg : gp R B h = gp R B i) (hp : (rc R B h).pass = 1) :
    Up R B h i ∧ bk R B h (rc R B h).par = pin := by
  have ho := hA.out
  have hb := hA.back
  rw [(H.mo i hi).2.1] at ho hb
  have hpar : p = (rc R B h).par := by
    have ht := hA.tg
    unfold tgt at ht
    split at ht
    · simp at ht
    · rename_i h1
      have hd : (rc R B h).pdone = true := by
        by_contra h3
        exact h1 ⟨hp, by simpa using h3⟩
      split at ht
      · have e : tport (rc R B h) = p := congrArg Prod.fst (Option.some.inj ht)
        have e' : tport (rc R B h) = (rc R B h).nxt := by unfold tport; rw [ite_eq_left hp]
        rw [← e, e'] at ho
        exact absurd hg.symm (hN h hA.hd hp hd i (lead_nb R hi ho))
      · exact (congrArg Prod.fst (Option.some.inj ht)).symm
  subst hpar
  exact ⟨⟨lead_nb R hi ho, hg.symm⟩, lead_inj (bk_lead R ho) hb⟩

/-- **One unit keeps I3 and `Nx`.** -/
theorem tree_unit {R : PhaseRun tkRule w k} {B t : ℕ} (hT : TreeInv R B) (H : Un R B t)
    (hN : Nx R B) : TreeInv R t ∧ Nx R t := by
  have bkeq : ∀ i, Se R B i → ∀ p, bk R t i p = bk R B i p := by
    intro i hi p; unfold bk; rw [(H.mo i hi).2.1]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- parents
    intro i hi h0
    have old : Se R B i → gp R t i = gp R B i → (rc R t i).par = (rc R B i).par →
        ∃ j, Nb R t i (rc R t i).par j ∧ gp R t i ≤ gp R t j := by
      intro hs hg hp
      rw [hp] at h0 ⊢
      obtain ⟨j, h1, h2⟩ := hT.par i hs h0
      exact ⟨j, H.nb hs h1, hg.le.trans (h2.trans (H.mo j h1.2.1).2.2)⟩
    cases H.tx i hi with
    | keep a _ c d => exact old a c d
    | arr a _ c d => exact old a c d
    | cap _ _ _ _ _ _ c =>
      rcases c with ⟨c, -⟩ | ⟨h, p, fw, hA, hg⟩
      · exact absurd c h0
      · exact ⟨h, H.src hA, hg.symm.le.trans (H.mo h hA.hd.1).2.2⟩
  · -- children
    intro i hi q hq
    have old : Se R B i → gp R t i = gp R B i → (rc R B i).kids.testBit q = true →
        ∃ j, Nb R t i (q + 1) j ∧ gp R t i ≤ gp R t j ∧
          (gp R t j = gp R t i → (rc R t j).par = bk R t i (q + 1)) := by
      intro hs hg hb
      obtain ⟨j, h1, h2, h3⟩ := hT.kid i hs q hb
      have h4 := (H.mo j h1.2.1).2.2
      refine ⟨j, H.nb hs h1, hg.le.trans (h2.trans h4), fun h5 => ?_⟩
      have h6 : gp R B j = gp R B i := le_antisymm (h4.trans (h5.trans hg).le) h2
      rw [(H.same h1.2.1 (h5.trans (hg.trans h6.symm))).1, bkeq i hs]
      exact h3 h6
    cases H.tx i hi with
    | keep a _ c _ e => rw [e] at hq; exact old a c hq
    | arr a _ c _ _ h p fw pin hA hg d =>
      rcases d with ⟨d1, -, -, d⟩ | ⟨-, -, d⟩
      · rw [d, Nat.testBit_or, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact old a c hq
        · obtain rfl := testBit_pbit.mp hq
          have h4 := (H.mo h hA.hd.1).2.2
          have hn := H.src hA
          refine ⟨h, hn, (Eq.trans c hg.symm).le.trans h4, fun h5 => ?_⟩
          obtain ⟨hu, -⟩ := H.child hN a hA hg d1
          rw [(H.same hA.hd.1 (h5.trans (Eq.trans c hg.symm))).1]
          have e1 := nb_lead R hu.1
          have e2 := bk_lead R (nb_lead R hn)
          rw [(H.mo h hA.hd.1).2.1, (H.mo i a).2.1] at e2
          exact lead_inj e1 e2
      · rw [d] at hq; exact old a c hq
    | cap _ e => rw [e] at hq; simp at hq
  · -- depth
    classical
    obtain ⟨d, hd⟩ := hT.depth
    refine ⟨fun i => if Se R B i ∧ gp R t i = gp R B i then d i else
      if h : ∃ j, Nb R t i (rc R t i).par j then d h.choose + 1 else 0, fun i j hi hu => ?_⟩
    obtain ⟨h1, h2, h3⟩ := H.up hT hi hu
    have ej : (if Se R B j ∧ gp R t j = gp R B j then d j else
      if h : ∃ j', Nb R t j (rc R t j).par j' then d h.choose + 1 else 0) = d j := ite_eq_left ⟨h1, h2⟩
    dsimp only
    rw [ej]
    rcases h3 with ⟨a, b, c⟩ | h3
    · rw [ite_eq_left ⟨a, b⟩]; exact hd i j a c
    · have hex : ∃ j, Nb R t i (rc R t i).par j := ⟨j, hu.1⟩
      rw [ite_eq_right h3, dite_eq_left hex, nb_unique H.it hex.choose_spec hu.1]
  · -- the token
    intro h' i j hh hi hgi hu
    change _ ∨ (_ ∧ Way R t h' i)
    obtain ⟨j1, j2, h3⟩ := H.up hT hi hu
    have hold : i ≠ h' → Se R B i ∧ gp R t i = gp R B i := fun hne =>
      H.old hi fun h => hne (hd_eq H.it h hh hgi)
    -- the case of a token `h` before the unit
    have bit : ∀ h, Hd R B h → Se R B i → gp R t i = gp R B i → gp R B i = gp R B h →
        (rc R t j).kids.testBit (bk R t i (rc R t i).par - 1) = true ∨
          ((rc R B h).pass = 1 ∧ Way R B h i) ∧ Up R B i j := by
      intro h hd a b c
      have hu' : Up R B i j := by
        rcases h3 with ⟨-, -, h⟩ | h
        · exact h
        · exact absurd ⟨a, b⟩ h
      rcases hT.bit h i j hd a c hu' with h4 | h4
      · left
        rw [bkeq i a, (H.same a b).1]
        exact (H.same j1 j2).2 _ h4
      · exact Or.inr ⟨h4, hu'⟩
    cases H.tx h' hh.1 with
    | keep a _ c d _ f =>
      obtain ⟨hd, f⟩ := f hh.2
      have hgg : Se R B i ∧ gp R t i = gp R B i := by
        by_cases e : i = h'
        · rw [e]; exact ⟨a, c⟩
        · exact hold e
      rcases bit h' hd hgg.1 hgg.2 (hgg.2.symm.trans (hgi.trans c)) with h4 | ⟨⟨h4, h5⟩, hu'⟩
      · exact Or.inl h4
      · right
        rcases f with ⟨f, -⟩ | ⟨-, f⟩
        · exact ⟨f.trans h4, H.way hT a c h5⟩
        · exfalso
          have no : ∀ y, ¬ Up R B h' y := fun y hy => (nb_lead R hy.1).1 f
          have only : ∀ y, Relation.ReflTransGen (Up R B) h' y → h' = y := by
            intro y hy
            rcases hy.cases_head with e | ⟨c, h, -⟩
            · exact e
            · exact absurd h (no c)
          rcases h5 with h5 | ⟨x, h5, h6, -⟩
          · rw [← only i h5] at hu'; exact no j hu'
          · rw [← only x h5] at h6; exact h6 f
    | arr a _ c d _ h p fw pin hA hg f =>
      have hgg : Se R B i ∧ gp R t i = gp R B i := by
        by_cases e : i = h'
        · rw [e]; exact ⟨a, c⟩
        · exact hold e
      rcases bit h hA.hd hgg.1 hgg.2 (hgg.2.symm.trans (hgi.trans (Eq.trans c hg.symm))) with
        h4 | ⟨⟨h4, h5⟩, hu'⟩
      · exact Or.inl h4
      · obtain ⟨-, f1, -, f2⟩ := f.resolve_right fun f => f.1 h4
        obtain ⟨hc, hb⟩ := H.child hN a hA hg h4
        have hd1 : ∀ y, Up R B h y → y = h' := fun y hy => nb_unique H.iB hy.1 hc.1
        have fin : Way R B h' i → Way R t h' i := H.way hT a c
        rcases h5 with h5 | ⟨x, h5, h6, h7⟩
        · rcases h5.cases_head with e | ⟨y, h, h8⟩
          · left
            subst e
            obtain rfl := hd1 j hu'
            rw [bkeq h hgg.1, (H.same hgg.1 hgg.2).1, hb, f2, Nat.testBit_or, Bool.or_eq_true]
            right
            have := hA.back.1
            exact testBit_pbit.mpr (by omega)
          · rw [hd1 y h] at h8
            exact Or.inr ⟨f1, fin (Or.inl h8)⟩
        · rcases h5.cases_head with e | ⟨y, h, h8⟩
          · subst e; exact absurd ⟨h', hc⟩ h7
          · rw [hd1 y h] at h8
            exact Or.inr ⟨f1, fin (Or.inr ⟨x, h8, h6, h7⟩)⟩
    | cap _ _ e _ _ _ f =>
      rcases f with ⟨f1, f2⟩ | ⟨h, p, fw, hA, hg⟩
      · exfalso
        by_cases e : i = h'
        · subst e; exact (nb_lead R hu.1).1 f1
        · obtain ⟨a, b⟩ := hold e
          obtain ⟨g1, g2⟩ := gp_eq (B := B) (i := i) (hgi.symm.trans b)
          have := f2 i a g2.symm
          omega
      · by_cases e' : i = h'
        · subst e'; exact Or.inr ⟨e, Or.inl .refl⟩
        · obtain ⟨a, b⟩ := hold e'
          rcases bit h hA.hd a b (b.symm.trans (hgi.trans hg.symm)) with h4 | ⟨⟨h4, h5⟩, hu'⟩
          · exact Or.inl h4
          · refine Or.inr ⟨e, ?_⟩
            have hn := H.src hA
            by_cases hgh : gp R t h = gp R B h
            · have hup : Up R t h' h := ⟨hn, hgh.trans hg⟩
              rcases H.way hT hA.hd.1 hgh h5 with h6 | ⟨x, h6, h7⟩
              · exact Or.inl (.head hup h6)
              · exact Or.inr ⟨x, .head hup h6, h7⟩
            · refine Or.inr ⟨h', .refl, (nb_lead R hn).1, ?_⟩
              rintro ⟨y, hy⟩
              obtain rfl := nb_unique H.it hy.1 hn
              exact hgh (hy.2.trans hg.symm)
  · -- the port of a finished probe
    intro h hh hp hpd j hj hg
    have hne : ¬ Hd R t j := fun h' => by
      obtain rfl := hd_eq H.it h' hh hg
      exact lead_ne (nb_lead R hj) rfl
    obtain ⟨j1, j2⟩ := H.old hj.2.1 hne
    cases H.tx h hh.1 with
    | keep a _ c _ _ f =>
      obtain ⟨hd, ⟨f1, f2, f3⟩ | ⟨f, -⟩⟩ := f hh.2
      · have hl := nb_lead R hj
        rw [f3, (H.mo h a).2.1, (H.mo j j1).2.1] at hl
        exact hN h hd (f1.symm.trans hp) (f2.symm.trans hpd) j (lead_nb R j1 hl)
          (j2.symm.trans (hg.trans c))
      · omega
    | arr _ _ _ _ _ _ _ _ _ _ _ f =>
      rcases f with ⟨-, -, f, -⟩ | ⟨-, f, -⟩
      · rw [hpd] at f; simp at f
      · omega
    | cap _ _ _ f => rw [hpd] at f; simp at f

/-! ## All rest rounds -/

/-- The first rest round: every settler is a root without children. -/
theorem tree_zero (R : PhaseRun tkRule w k) (h0 : Start R) : TreeInv R (rest 0) ∧ Nx R (rest 0) := by
  have hz : ∀ x, rc R 0 x = {} := fun x => by unfold rc; rw [h0 x]; exact dec_zero
  have key : ∀ i, Se R (0 + 1) i → (rc R (0 + 1) i).par = 0 ∧ (rc R (0 + 1) i).kids = 0 ∧
      (rc R (0 + 1) i).pdone = false := by
    intro i hi
    obtain ⟨m, N⟩ := nod_se (start_mid R h0) rfl hi
    have hm : m.par = 0 ∧ m.kids = 0 ∧ m.pdone = false ∧ m.pass = 1 := by
      have hown := N.own
      unfold owner0 at hown
      cases hp : psi (al R 0 i) with
      | some s =>
        obtain ⟨j, -, -, hho⟩ := psi_some R hp
        have := hho.1
        unfold Se at this
        rw [hz] at this; simp at this
      | none =>
        rw [hp] at hown
        dsimp only at hown
        split at hown
        · simp at hown
        · have hm := congrArg Prod.snd (Option.some.inj hown)
          dsimp only at hm
          rcases best0_spec R 0 i with ⟨hb0, -⟩ | ⟨b, -, -, -, hbt, -⟩
          · rw [hb0] at hm
            subst hm
            exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [hz] at hbt; simp at hbt
    have h2 : ∀ z, (levelup z m).par = 0 ∧ (levelup z m).kids = 0 ∧ (levelup z m).pdone = false ∧
        (levelup z m).pass = 1 := by
      intro z
      cases z with
      | none => exact hm
      | some z => exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := h2 (mate0 (al R 0 i) (R.lab i, m))
    have h3 : endpass (w.G.degree (R.pos 0 i)) (levelup (mate0 (al R 0 i) (R.lab i, m)) m) =
        levelup (mate0 (al R 0 i) (R.lab i, m)) m := by
      unfold endpass
      refine ite_eq_right fun h => ?_
      have := (tgt_zero h.2).1 a4
      rw [a3] at this; simp at this
    rw [N.new, h3]
    exact ⟨a1, a2, a3⟩
  have hu : ∀ i j, Se R (0 + 1) i → ¬ Up R (0 + 1) i j := fun i j hi h =>
    (nb_lead R h.1).1 (key i hi).1
  refine ⟨⟨fun i hi h => absurd (key i hi).1 h, fun i hi q hq => ?_,
    ⟨fun _ => 0, fun i j hi h => absurd h (hu i j hi)⟩, fun h i j _ hi _ h' => absurd h' (hu i j hi)⟩,
    fun h hh _ hp => ?_⟩
  · have hq : (rc R (0 + 1) i).kids.testBit q = true := hq
    rw [(key i hi).2.1] at hq; simp at hq
  · have hp : (rc R (0 + 1) h).pdone = true := hp
    rw [(key h hh.1).2.2] at hp; simp at hp

/-- The probe keeps I3. -/
theorem tree_probe {R : PhaseRun tkRule w k} {T B : ℕ} (hT : TreeInv R T)
    (hp : R.pos B = R.pos T) (hf : ∀ i, fr (rc R B i) = fr (rc R T i)) : TreeInv R B := by
  have E := eqs_of hp hf
  have e1 : ∀ i, (rc R T i).par = (rc R B i).par := fun i =>
    (fr_get (hf i) St.par fun _ => rfl).symm
  have e2 : ∀ i, (rc R T i).kids = (rc R B i).kids := fun i =>
    (fr_get (hf i) St.kids fun _ => rfl).symm
  have e3 : Up R T = Up R B := funext fun i => funext fun j => by unfold Up; rw [E.nb, E.gp, e1]
  have e4 : bk R T = bk R B := funext fun i => funext fun p => by unfold bk; rw [hp]
  obtain ⟨h1, h2, h3, h4⟩ := hT
  simp only [E.se, E.hd, E.nb, E.gp, E.pass, e1, e2, e3, e4] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- I3 with `Nx` at every rest round before pass 3. -/
theorem tree_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U →
    TreeInv R (rest U) ∧ Nx R (rest U)
  | 0, _ => tree_zero R h0
  | U + 1, hU => by
    have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
    obtain ⟨hT, hN⟩ := tree_rest R h0 hU'
    obtain ⟨F, hp, hf⟩ := fr_unit R h0 hU
    have E := eqs_of hp hf
    have hI := inv_rest R h0 hU'
    have hm : rest U % 9 = 1 := by unfold rest; omega
    have hps : ∀ h, Hd R (rest U + 4) h → 1 ≤ (rc R (rest U + 4) h).pass := by
      intro h hh
      rw [← E.hd] at hh
      rw [← E.pass]
      exact (pi_rest R h0 hU').ps h hh
    have hNB : Nx R (rest U + 4) := by
      intro h hh h1 hd j hj
      rw [← E.hd] at hh
      rw [← E.pass] at h1
      rw [← E.nb] at hj
      rw [← E.gp]
      cases hd0 : (rc R (rest U) h).pdone with
      | true =>
        have hpr : probing (rc R (rest U) h) = false := by
          rw [← Bool.not_eq_true, probing_iff, hd0]; simp
        rw [(np_keep R hI hm hpr).2] at hj
        exact hN h hh h1 hd0 j hj
      | false => exact (probe_closed R h0 hU' hh h1 hd0 hd).2.2 j hj
    have hUn : Un R (rest U + 4) (rest (U + 1)) := by
      refine ⟨F.inv, inv_rest R h0 hU, fun i hi => ?_, fun i hi => ?_⟩
      · rw [← E.se] at hi
        rw [hp, ← E.gp]
        exact home_mono R h0 hU hi
      · rw [rest_succ] at hi ⊢
        exact unit_tx F hps hi
    exact tree_unit (tree_probe hT hp hf) hUn hNB

theorem tree_inv (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) :
    TreeInv R (rest U) := (tree_rest R h0 hU).1

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSTreeInv
