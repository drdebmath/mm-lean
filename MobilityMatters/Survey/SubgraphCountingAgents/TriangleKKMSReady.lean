module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSTreeInv

@[expose] public section

/-!
# Token-head rule, piece P6: a token in pass 3 means one group and an exact tree (I6)

Piece P6 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P6 | `ready_of_pass3` | PROVED |

Helpers, not statements of a paper: `unit_cu` (the cursor of a token in pass 2 or 3 through one
unit), `sp_unit` (one unit read at two rest rounds), and `qh_rest`, the history of the group of a
token.  In pass 1 (`Q1`) every settler that was ever in the group hangs on the way from the token to
the root, and off this way all its neighbours were in the group; in pass 2 (`Q2`) every subtree that
the token has passed was in the group at the end of pass 1.  So at the end of pass 2 the tree of the
group covers the connected graph (`all_at`), and `one_group` keeps the group.  The hypothesis
`2 ≤ w.n` is part of the contract; the proof does not need it.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSReady

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSTreeInv

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## The cursor of a token through one unit -/

/-- **The cursor before slot 0**: the token at `i` is the old one, or it probes, or it arrived in pass
2 or 3 from `h` and points to the next child. -/
def Cv (R : PhaseRun tkRule w k) (B : ℕ) (i : Fin k) (v : Fin w.n) (m : St) : Prop :=
  m.head = true →
    (Hd R B i ∧ Keep (rc R B i) m ∧ m.kids = (rc R B i).kids) ∨ (m.pass = 1 ∧ m.pdone = false) ∨
    ∃ h p fw pin, Arr R B v h p fw pin ∧ gp R B h = gp R B i ∧ Se R B i ∧
      toLex (m.gl, m.gb) = gp R B i ∧ m.par = (rc R B i).par ∧ m.kids = (rc R B i).kids ∧
      m.pass = (rc R B h).pass ∧ m.pass ≠ 1 ∧
      m.cur = nextKid (w.G.degree v) m.kids (if fw then 0 else pin)

/-- What an arrival in pass 2 or 3 does to the pass and the cursor, with the end of the pass. -/
def Ce (d ps q : ℕ) (m : St) : Prop :=
  (m.pass = ps ∧ m.cur = nextKid d m.kids q) ∨
    (m.pass = ps + 1 ∧ m.par = 0 ∧ nextKid d m.kids q = 0 ∧ m.cur = nextKid d m.kids 0)

/-- **The cursor after the unit** of a token in pass 2 or 3. -/
def Cu (R : PhaseRun tkRule w k) (B : ℕ) (i : Fin k) (v : Fin w.n) (m : St) : Prop :=
  m.head = true → 2 ≤ m.pass →
    (Hd R B i ∧ toLex (m.gl, m.gb) = gp R B i ∧ m.par = (rc R B i).par ∧
      m.kids = (rc R B i).kids ∧ ((m.pass = (rc R B i).pass ∧ m.cur = (rc R B i).cur) ∨
        (tgt (rc R B i) = some (0, false) ∧ m.pass = (rc R B i).pass + 1 ∧
          m.cur = nextKid (w.G.degree v) m.kids 0))) ∨
    ∃ h p fw pin, Arr R B v h p fw pin ∧ gp R B h = gp R B i ∧ Se R B i ∧
      toLex (m.gl, m.gb) = gp R B i ∧ m.par = (rc R B i).par ∧ m.kids = (rc R B i).kids ∧
      (rc R B h).pass ≠ 1 ∧ Ce (w.G.degree v) (rc R B h).pass (if fw then 0 else pin) m

/-- `Cv` reads only the fields of the tree and the token. -/
theorem Cv.congr {R : PhaseRun tkRule w k} {B : ℕ} {i : Fin k} {v : Fin w.n} {m m' : St}
    (h : Cv R B i v m) (e : Keep m m') (ek : m'.kids = m.kids) : Cv R B i v m' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  intro hh
  rcases h (e1 ▸ hh) with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨h, p, fw, pin, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · exact Or.inl ⟨a, ⟨e1.trans b.head, e2.trans b.pass, e3.trans b.pdone, e4.trans b.nxt,
      e5.trans b.cur, e6.trans b.par, e7.trans b.gl, e8.trans b.gb⟩, ek.trans c⟩
  · exact Or.inr (Or.inl ⟨e2.trans a, e3.trans b⟩)
  · refine Or.inr (Or.inr ⟨h, p, fw, pin, a1, a2, a3, ?_, e6.trans a5, ek.trans a6, e2.trans a7,
      ?_, ?_⟩)
    · rw [e7, e8]; exact a4
    · rw [e2]; exact a8
    · rw [e5, ek]; exact a9

/-- A token arrives. -/
theorem Cv.receive {R : PhaseRun tkRule w k} {B : ℕ} {i : Fin k} {v : Fin w.n}
    {m : St} (hC : Cv R B i v m) (hT : Tx R B i v m) {h : Fin k} {p : ℕ} {fw : Bool}
    {pin l b ps : ℕ} (hA : Arr R B v h p fw pin) (hl : l = (rc R B h).gl) (hb : b = (rc R B h).gb)
    (hps : ps = (rc R B h).pass) (hn : m.head = true → m.gb ≠ b) :
    Cv R B i v (TriangleKKMSRule.receive (w.G.degree v) m l b fw ps pin) := by
  have hgh : gp R B h = toLex (l, b) := by rw [hl, hb]; rfl
  unfold TriangleKKMSRule.receive
  split
  · split
    · exact fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)
  · split
    · rename_i _ he
      obtain ⟨e1, e2⟩ := he
      split
      · rename_i h1
        exact fun _ => Or.inr (Or.inl ⟨h1, rfl⟩)
      · rename_i h1
        cases hT with
        | keep hs hv hg hpar hkids _ =>
          exact fun _ => Or.inr (Or.inr ⟨h, p, fw, pin, hA, by rw [hgh, ← hg, e1, e2], hs, hg, hpar,
            hkids, hps, h1, rfl⟩)
        | arr _ _ _ _ hh => exact absurd e2 (hn hh)
        | cap hh => exact absurd e2 (hn hh)
    · exact hC

/-- The level-up. -/
theorem Cv.levelup {R : PhaseRun tkRule w k} {B : ℕ} {i : Fin k} {v : Fin w.n} {m : St}
    (hC : Cv R B i v m) (z : Option Ag) : Cv R B i v (TriangleKKMSRule.levelup z m) := by
  cases z with
  | none => exact hC
  | some z => exact fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- The move at the end of a pass. -/
theorem tgt_end {m : St} (h : (tgt m).map Prod.fst = some 0) :
    tgt m = some (0, false) ∧ tport m = 0 := by
  unfold tgt at h ⊢
  split at h
  · simp at h
  · rename_i h1
    rw [ite_eq_right h1]
    split at h
    · rename_i h2
      exact absurd (Option.some.inj h) h2
    · rename_i h2
      rw [ite_eq_right h2]
      have : m.par = 0 := Option.some.inj h
      exact ⟨by rw [this], not_not.mp h2⟩

/-- The end of a pass. -/
theorem Cv.endpass {R : PhaseRun tkRule w k} {B : ℕ} {i : Fin k} {v : Fin w.n} {m : St}
    (hC : Cv R B i v m) : Cu R B i v (TriangleKKMSRule.endpass (w.G.degree v) m) := by
  have base : Cu R B i v m := by
    intro hh h2
    rcases hC hh with ⟨a, b, c⟩ | ⟨a, -⟩ | ⟨h, p, fw, pin, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    · exact Or.inl ⟨a, by rw [b.gl, b.gb]; rfl, b.par, c, Or.inl ⟨b.pass, b.cur⟩⟩
    · omega
    · exact Or.inr ⟨h, p, fw, pin, a1, a2, a3, a4, a5, a6, a7 ▸ a8, Or.inl ⟨a7, a9⟩⟩
  unfold TriangleKKMSRule.endpass
  split
  · rename_i hz
    split
    · intro _ _
      obtain ⟨z1, z2⟩ := tgt_end hz.2
      obtain ⟨z3, z4⟩ := tgt_zero hz.2
      rcases hC hz.1 with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨h, p, fw, pin, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      · exact Or.inl ⟨a, by show toLex (m.gl, m.gb) = _; rw [b.gl, b.gb]; rfl, b.par, c,
          Or.inr ⟨b.next_move.symm.trans z1, congrArg (· + 1) b.pass, rfl⟩⟩
      · rw [z3 a] at b; simp at b
      · refine Or.inr ⟨h, p, fw, pin, a1, a2, a3, a4, a5, a6, a7 ▸ a8, Or.inr ⟨congrArg (· + 1) a7,
          z4, ?_, rfl⟩⟩
        unfold tport at z2
        rw [ite_eq_right a8] at z2
        exact a9.symm.trans z2
    · exact base
  · exact base

/-- The cursor after slot 5, and the direction of a token that goes itself. -/
theorem cv5 (R : PhaseRun tkRule w k) {B : ℕ} (hI : Inv R B) (h9 : B % 9 = 5) {i : Fin k}
    (hs : Se R B i) : Cv R B i (R.pos B i) (rc R (B + 1) i) ∧
    ((rc R (B + 1) i).away = true → ∃ p, tgt (rc R B i) = some (p, (rc R (B + 1) i).tf)) := by
  have ha := (hI.rest.calm i).2.2.1
  rcases slot5_node R hI h9 hs with ⟨h, -⟩ | ⟨p, fw, u, hh, ht, hl, ⟨z, -, -, e, -⟩ | ⟨-, e, e1, e2, e3⟩⟩
  · rw [(h i rfl).1]
    exact ⟨fun h => Or.inl ⟨⟨hs, h⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      fun h => absurd (ha.symm.trans h) (by simp)⟩
  · rw [e]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (ha.symm.trans h) (by simp)⟩
  · rw [e1]
    exact ⟨fun h => Or.inl ⟨⟨hs, hh⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      fun _ => ⟨p, ht⟩⟩

/-- The cursor after slot 6. -/
theorem cv6 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {i : Fin k} (hs : Se R B i) :
    Cv R B i (R.pos B i) (rc R (B + 1 + 1) i) := by
  have h9 := F.h9
  obtain ⟨h5, -⟩ := cv5 R F.inv h9 hs
  obtain ⟨t5, -⟩ := tx5 R F.inv h9 hs
  cases ha : (rc R (B + 1) i).away with
  | true =>
    rcases (slot6_visitor R F.go (by omega) hs ha).2 with ⟨-, e, he⟩ | ⟨j, -, -, e, he⟩
    · rw [he]
      exact h5.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    · rw [he]
      exact fun h => absurd h (by simp)
  | false =>
    have hs1 : Se R (B + 1) i := by unfold Se; rw [F.go.role]; exact hs
    have hho : Ho R (B + 1) i := ⟨hs1, ha⟩
    have hpi := (F.go.ho hho).2
    have h6 : Cv R B i (R.pos B i) (tick (rc R (B + 1) i)) :=
      h5.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    have t6 : Tx R B i (R.pos B i) (tick (rc R (B + 1) i)) := by
      cases t5 with
      | keep a b c d e f => exact .keep a b c d e f
      | arr a b c d e f g h i j l n => exact .arr a b c d e f g h i j l n
      | cap a b c d e f g => exact .cap a b c d e f g
    rcases (slot6_home R F.go.clk (by omega) hho).2 with ⟨-, he⟩ | ⟨b, hb, hba, hbt, hbp, -, he⟩
    · rw [he]; exact h6
    · have hbB : Se R B b := by unfold Se at hb ⊢; rwa [F.go.role] at hb
      obtain ⟨p, fw, hA, t1, t2, t3⟩ := (tx5 R F.inv h9 hbB).2 hba
      obtain ⟨p', hp'⟩ := (cv5 R F.inv h9 hbB).2 hba
      have hfw : fw = (rc R (B + 1) b).tf :=
        congrArg Prod.snd (Option.some.inj (hA.tg.symm.trans hp'))
      rw [hbp, hpi, hfw] at hA
      rw [he, hpi]
      refine h6.receive t6 hA t1 t2 t3 (fun hh hgb => ?_)
      have hor := (F.go.se b hbB).2.2.2.2.2.resolve_left fun h => by rw [hba] at h; simp at h
      have : i = b := F.go.tok.uniq i b (Or.inl ⟨hs1, hh⟩) (Or.inl ⟨hb, hor.2.1⟩) (by
        rw [tg_se R hs1, tg_se R hb]
        exact Eq.trans hgb hor.2.2.2.2.1)
      rw [this, hba] at ha; simp at ha

/-- A token that a zombie carries, its origin and its direction. -/
def Zd (R : PhaseRun tkRule w k) (B t : ℕ) : Prop :=
  ∀ c, TriangleKKMSPointers.Cy R t c → ∃ h p, Arr R B (R.pos t c) h p (rc R t c).tf (rc R t c).entry ∧
    (rc R t c).tl = (rc R B h).gl ∧ (rc R t c).tb = (rc R B h).gb ∧
    (rc R t c).tp = (rc R B h).pass

/-- The carried tokens after slot 6. -/
theorem zd6 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) : Zd R B (B + 1 + 1) := by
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
      exact ⟨j, p, ⟨⟨hj, hh⟩, htg, hl, e3⟩, rfl, rfl, rfl⟩
    · rw [ite_eq_right hxz] at e1
      rw [e1] at ht
      exact absurd (calm.symm.trans ht) (by simp)
  · exact absurd hjp.symm (hl c hz)

/-- Slots 7 and 8 keep the carried tokens. -/
theorem zd78 {R : PhaseRun tkRule w k} {B t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hZ : Zd R B t) : Zd R B (t + 1) := by
  intro c hc
  have hr : (rc R t c).role ≤ 1 := by rw [← role78 R hM h9]; exact hc.1
  have hc' : TriangleKKMSPointers.Cy R t c := by
    rcases tkn78 R hM h9 (Or.inr hc) with h | h
    · have := h.1; unfold Se at this; omega
    · exact h
  obtain ⟨e, ep⟩ := stay78 R hM h9 hr (Or.inr ⟨c, hc', rfl⟩)
  rw [e, ep]
  exact hZ c hc'

/-- Slots 7 and 8 keep the cursor. -/
theorem cv78 {R : PhaseRun tkRule w k} {B t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {i : Fin k} {v : Fin w.n} (hC : Cv R B i v (rc R t i)) :
    Cv R B i v (rc R (t + 1) i) := by
  obtain ⟨a, g, l, e, he⟩ := rec78 R hM h9 i
  rw [he]
  exact hC.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

/-- **One unit for the cursor**: from slot 5 to the next rest round. -/
theorem unit_cu {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B)
    (hps : ∀ h, Hd R B h → 1 ≤ (rc R B h).pass) {i : Fin k}
    (hi : Se R (B + 1 + 1 + 1 + 1 + 1) i) :
    Cu R B i (R.pos (B + 1 + 1 + 1 + 1 + 1) i) (rc R (B + 1 + 1 + 1 + 1 + 1) i) := by
  have h9 := F.h9
  have hZ := zd78 F.m3 (by omega) (zd78 F.m2 (by omega) (zd6 F))
  have hS : ∀ j, Se R B j → (Cv R B j (R.pos B j) (rc R (B + 1 + 1 + 1 + 1) j) ∧
      Tx R B j (R.pos B j) (rc R (B + 1 + 1 + 1 + 1) j)) ∧
      R.pos (B + 1 + 1 + 1 + 1) j = R.pos B j := by
    intro j hj
    obtain ⟨a1, a2, -⟩ := F.mo j hj
    obtain ⟨b1, b2, -⟩ := (run_slot78 R F.m2 (by omega)).2 j a1
    obtain ⟨-, c2, -⟩ := (run_slot78 R F.m3 (by omega)).2 j b1
    exact ⟨⟨cv78 F.m3 (by omega) (cv78 F.m2 (by omega) (cv6 F hj)),
      tx78 F.m3 (by omega) (tx78 F.m2 (by omega) (tx6 F hps hj))⟩, c2.trans (b2.trans a2)⟩
  obtain ⟨m, N⟩ := nod_se F.m4 (by omega) hi
  rw [pos0 F.m4 (by omega)]
  have key : Cv R B i (R.pos (B + 1 + 1 + 1 + 1) i) m := by
    have hown := N.own
    unfold owner0 at hown
    cases hp : psi (al R (B + 1 + 1 + 1 + 1) i) with
    | some s =>
      obtain ⟨j, hj, rfl, hho⟩ := psi_some R hp
      obtain rfl : j = i := N.uq j hj hho.1
      rw [hp] at hown
      have hjB : Se R B j := by have := hho.1; unfold Se at this ⊢; rwa [F.r4] at this
      obtain ⟨⟨c1, t1⟩, t2⟩ := hS j hjB
      rw [← t2] at t1 c1
      rcases best0_spec R (B + 1 + 1 + 1 + 1) j with ⟨hb0, -⟩ | ⟨b, hb0, hbp, hbr, hbt, -⟩
      · rw [hb0] at hown
        have : rc R (B + 1 + 1 + 1 + 1) j = m := congrArg Prod.snd (Option.some.inj hown)
        rw [← this]; exact c1
      · rw [hb0] at hown
        have hm : TriangleKKMSRule.receive (w.G.degree (R.pos (B + 1 + 1 + 1 + 1) j))
            (rc R (B + 1 + 1 + 1 + 1) j) (rc R (B + 1 + 1 + 1 + 1) b).tl
            (rc R (B + 1 + 1 + 1 + 1) b).tb (rc R (B + 1 + 1 + 1 + 1) b).tf
            (rc R (B + 1 + 1 + 1 + 1) b).tp (rc R (B + 1 + 1 + 1 + 1) b).entry = m :=
          congrArg Prod.snd (Option.some.inj hown)
        obtain ⟨h, p, hA, e1, e2, e3⟩ := hZ b ⟨hbr, hbt⟩
        rw [hbp] at hA
        rw [← hm]
        refine c1.receive t1 hA e1 e2 e3 (fun hh hgb => ?_)
        have : j = b := F.m4.tok.uniq j b (Or.inl ⟨hho.1, hh⟩) (Or.inr ⟨hbr, hbt⟩) (by
          rw [tg_se R hho.1, tg_zo R hbr]; exact hgb)
        have h2 := hho.1
        unfold Se at h2
        rw [this] at h2; omega
    | none =>
      rw [hp] at hown
      dsimp only at hown
      split at hown
      · simp at hown
      · have hm := congrArg Prod.snd (Option.some.inj hown)
        dsimp only at hm
        subst hm
        refine fun _ => Or.inr (Or.inl ?_)
        unfold fresh0
        split <;> exact ⟨rfl, rfl⟩
  have := (key.levelup (mate0 (al R (B + 1 + 1 + 1 + 1) i) (R.lab i, m))).endpass
  rw [N.new]
  exact this

/-! ## One unit between two rest rounds -/

/-- The neighbours of the token `h` are all in its group; or a finished probe has said so before. -/
def Clo (R : PhaseRun tkRule w k) (T : ℕ) (h : Fin k) : Prop :=
  ((rc R T h).pdone = true ∧ (rc R T h).nxt = 0) ∨
    ∀ p, p ≠ 0 → p ≤ w.G.degree (R.pos T h) → ∃ j, Nb R T h p j ∧ gp R T j = gp R T h

/-- **Where the token of `x` in round `T'` comes from**, with the tree fields and the cursor; `T` is
the rest round before `T'`. -/
inductive Mv (R : PhaseRun tkRule w k) (T T' : ℕ) (x : Fin k) : Prop
  | stay (hd : Hd R T x) (hg : gp R T' x = gp R T x) (hp : (rc R T' x).pass = (rc R T x).pass)
      (hc : 2 ≤ (rc R T' x).pass → (rc R T' x).cur = (rc R T x).cur ∧
        (rc R T' x).kids = (rc R T x).kids)
      (hq : (rc R T' x).pass = 1 → (rc R T' x).pdone = true → (rc R T' x).nxt = 0 → Clo R T x)
  | fin1 (hd : Hd R T x) (hg : gp R T' x = gp R T x) (hp : (rc R T x).pass = 1)
      (hp' : (rc R T' x).pass = 2) (hk : (rc R T' x).kids = (rc R T x).kids)
      (hpar : (rc R T x).par = 0) (hq : Clo R T x)
      (hc : (rc R T' x).cur = nextKid (w.G.degree (R.pos T' x)) (rc R T' x).kids 0)
  | fin2 (hd : Hd R T x) (hg : gp R T' x = gp R T x) (hp : 2 ≤ (rc R T x).pass)
      (hp' : (rc R T' x).pass = (rc R T x).pass + 1) (hk : (rc R T' x).kids = (rc R T x).kids)
      (hpar : (rc R T x).par = 0) (hc0 : (rc R T x).cur = 0)
      (hc : (rc R T' x).cur = nextKid (w.G.degree (R.pos T' x)) (rc R T' x).kids 0)
  | birth (hpar : (rc R T' x).par = 0) (hp : (rc R T' x).pass = 1) (hd : (rc R T' x).pdone = false)
      (hl : ∀ a, Se R T a → (rc R T a).gb = (rc R T' x).gb → (rc R T a).gl < (rc R T' x).gl)
  | cap (h : Fin k) (hd : Hd R T h) (hg : gp R T h = gp R T' x) (hp : (rc R T' x).pass = 1)
      (hpd : (rc R T' x).pdone = false) (hn : Nb R T' x (rc R T' x).par h)
      (ho : ¬ (Se R T x ∧ gp R T x = gp R T' x))
      (h2 : (rc R T h).pass ≠ 1 → ((rc R T h).cur ≠ 0 ∧ Lead w (R.pos T h) (rc R T h).cur (R.pos T' x)) ∨
        ((rc R T h).cur = 0 ∧ Lead w (R.pos T h) (rc R T h).par (R.pos T' x)))
  | back (h : Fin k) (hd : Hd R T h) (hg : gp R T h = gp R T x) (hg' : gp R T' x = gp R T x)
      (hph : (rc R T h).pass = 1) (hp : (rc R T' x).pass = 1) (hpd : (rc R T' x).pdone = false)
      (hu : Up R T h x) (hq : Clo R T h)
      (hk : (rc R T' x).kids.testBit (bk R T h (rc R T h).par - 1) = true)
  | walk (h : Fin k) (hd : Hd R T h) (hg : gp R T h = gp R T x) (hs : Se R T x)
      (hg' : gp R T' x = gp R T x) (hph : (rc R T h).pass ≠ 1)
      (hk : (rc R T' x).kids = (rc R T x).kids) (q : ℕ)
      (hm : ((rc R T h).cur ≠ 0 ∧ Nb R T h (rc R T h).cur x ∧ q = 0) ∨
        ((rc R T h).cur = 0 ∧ Up R T h x ∧ q = bk R T h (rc R T h).par))
      (hc : Ce (w.G.degree (R.pos T' x)) (rc R T h).pass q (rc R T' x))

/-- **What one unit does**, read at the two rest rounds `T` and `T'`. -/
structure Sp (R : PhaseRun tkRule w k) (T T' : ℕ) : Prop where
  iT : Inv R T
  iT' : Inv R T'
  tr : TreeInv R T
  mo : ∀ i, Se R T i → Se R T' i ∧ R.pos T' i = R.pos T i ∧ gp R T i ≤ gp R T' i
  same : ∀ i, Se R T i → gp R T' i = gp R T i → (rc R T' i).par = (rc R T i).par ∧
    ∀ q, (rc R T i).kids.testBit q = true → (rc R T' i).kids.testBit q = true
  up : ∀ i j, Se R T' i → Up R T' i j → Se R T j ∧ gp R T' j = gp R T j ∧
    ((Se R T i ∧ gp R T' i = gp R T i ∧ Up R T i j) ∨ ¬ (Se R T i ∧ gp R T' i = gp R T i))
  old : ∀ i, Se R T' i → ¬ Hd R T' i → Se R T i ∧ gp R T' i = gp R T i ∧
    (rc R T' i).kids = (rc R T i).kids
  hd : ∀ x, Hd R T' x → Mv R T T' x

/-- The move of a token in pass 2 or 3. -/
theorem tgt_walk {m : St} {p : ℕ} {fw : Bool} (h1 : m.pass ≠ 1) (h : tgt m = some (p, fw)) :
    (m.cur ≠ 0 ∧ p = m.cur ∧ fw = true) ∨ (m.cur = 0 ∧ p = m.par ∧ fw = false) := by
  unfold tgt tport at h
  rw [ite_eq_right (fun h2 => h1 h2.1), ite_eq_right h1] at h
  split at h
  · rename_i h2
    have := Option.some.inj h
    exact Or.inl ⟨h2, (congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
  · rename_i h2
    have := Option.some.inj h
    exact Or.inr ⟨not_not.mp h2, (congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

/-- One unit before pass 3, read at the rest rounds. -/
theorem sp_unit (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) :
    Sp R (rest U) (rest (U + 1)) := by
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
  have H : Un R (rest U + 4) (rest (U + 1)) := by
    refine ⟨F.inv, inv_rest R h0 hU, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← E.se] at hi
      rw [hp, ← E.gp]
      exact home_mono R h0 hU hi
    · rw [rest_succ] at hi ⊢
      exact unit_tx F hps hi
  have hC : ∀ i, Se R (rest (U + 1)) i →
      Cu R (rest U + 4) i (R.pos (rest (U + 1)) i) (rc R (rest (U + 1)) i) := fun i hi => by
    rw [rest_succ] at hi ⊢
    exact unit_cu F hps hi
  have hTB := tree_probe hT hp hf
  have e1 : ∀ i, (rc R (rest U + 4) i).par = (rc R (rest U) i).par := fun i =>
    fr_get (hf i) St.par fun _ => rfl
  have e2 : ∀ i, (rc R (rest U + 4) i).kids = (rc R (rest U) i).kids := fun i =>
    fr_get (hf i) St.kids fun _ => rfl
  have e3 : ∀ i, (rc R (rest U + 4) i).cur = (rc R (rest U) i).cur := fun i =>
    fr_get (hf i) St.cur fun _ => rfl
  have e4 : Up R (rest U) = Up R (rest U + 4) := funext fun i => funext fun j => by
    unfold Up; rw [E.nb, E.gp, e1]
  have e5 : bk R (rest U + 4) = bk R (rest U) := funext fun i => funext fun p => by
    unfold bk; rw [hp]
  have hgd := E.gp
  have hhd := E.hd
  have hse := E.se
  have hpa := E.pass
  -- a finished probe with no port found
  have clo : ∀ x, Hd R (rest U + 4) x → (rc R (rest U + 4) x).pass = 1 →
      (rc R (rest U + 4) x).pdone = true → (rc R (rest U + 4) x).nxt = 0 → Clo R (rest U) x := by
    intro x hx h1 h2 h3
    rw [← hhd] at hx
    rw [← hpa] at h1
    cases hd0 : (rc R (rest U) x).pdone with
    | true =>
      have hpr : probing (rc R (rest U) x) = false := by
        rw [← Bool.not_eq_true, probing_iff, hd0]; simp
      exact Or.inl ⟨hd0, (np_keep R hI hm hpr).2.symm.trans h3⟩
    | false => exact Or.inr ((probe_closed R h0 hU' hx h1 hd0 h2).1 h3)
  refine ⟨hI, H.it, hT, fun i hi => home_mono R h0 hU hi, fun i hi hg => ?_, fun i j hi hu => ?_,
    fun i hi hh => ?_, fun x hx => ?_⟩
  · rw [hse] at hi
    rw [hgd] at hg
    have := H.same hi hg
    rw [e1, e2] at this
    exact this
  · have := H.up hTB hi hu
    rw [hse, hgd, e4]
    exact this
  · rw [hse, hgd]
    cases H.tx i hi with
    | keep a _ c _ e => exact ⟨a, c, e.trans (e2 i)⟩
    | arr _ _ _ _ h => exact absurd ⟨hi, h⟩ hh
    | cap h => exact absurd ⟨hi, h⟩ hh
  · by_cases h1 : (rc R (rest (U + 1)) x).pass = 1
    · cases H.tx x hx.1 with
      | keep a _ c d e f =>
        obtain ⟨g, f⟩ := f hx.2
        obtain ⟨f1, f2, f3⟩ := f.resolve_right fun h => by omega
        refine .stay (hhd ▸ g) (hgd ▸ c) (f1.trans (hpa x).symm) (fun h => by omega)
          fun _ h2 h3 => clo x g (f1.symm.trans h1) (f2.symm.trans h2) (f3.symm.trans h3)
      | arr a _ c d _ h p fw pin hA hg f =>
        obtain ⟨f1, -, f2, f3⟩ := f.resolve_right fun h => by omega
        obtain ⟨g1, g2⟩ := H.child hNB a hA hg f1
        have hz : (rc R (rest U + 4) h).pdone = true ∧ (rc R (rest U + 4) h).nxt = 0 := by
          have ht := hA.tg
          unfold tgt at ht
          split at ht
          · simp at ht
          · rename_i h4
            refine ⟨?_, ?_⟩
            · by_contra h3
              exact h4 ⟨f1, by simpa using h3⟩
            · by_contra h3
              have e' : tport (rc R (rest U + 4) h) = (rc R (rest U + 4) h).nxt := by
                unfold tport; rw [ite_eq_left f1]
              rw [e', ite_eq_left h3] at ht
              have hpp := congrArg Prod.fst (Option.some.inj ht)
              dsimp only at hpp
              have hd : (rc R (rest U + 4) h).pdone = true := by
                by_contra h3
                exact h4 ⟨f1, by simpa using h3⟩
              have ho := hA.out
              rw [(H.mo x a).2.1, ← hpp] at ho
              exact hNB h hA.hd f1 hd x (lead_nb R a ho) hg.symm
        refine .back h (hhd ▸ hA.hd) (hgd ▸ hg) (hgd ▸ c) ((hpa h).trans f1) h1 f2 (e4 ▸ g1)
          (clo h hA.hd f1 hz.1 hz.2) ?_
        rw [← e5, ← e1, g2, f3, Nat.testBit_or, Bool.or_eq_true]
        right
        have := hA.back.1
        exact testBit_pbit.mpr (by omega)
      | cap _ _ e f l _ c =>
        rcases c with ⟨c1, c2⟩ | ⟨h, p, fw, hA, hg⟩
        · refine .birth c1 h1 f fun a ha hb => ?_
          rw [E.gl]
          rw [hse] at ha
          rw [E.gb] at hb
          exact c2 a ha hb
        · refine .cap h (hhd ▸ hA.hd) (hgd ▸ hg) h1 f (H.src hA) (fun hh => ?_) fun h2 => ?_
          · rw [hse, hgd] at hh
            exact (l hh.1).ne hh.2
          · rw [← e3, ← e1, ← hp]
            rw [hpa] at h2
            have ho := hA.out
            rcases tgt_walk h2 hA.tg with ⟨a, b, -⟩ | ⟨a, b, -⟩
            · exact Or.inl ⟨a, b ▸ ho⟩
            · exact Or.inr ⟨a, b ▸ ho⟩
    · have h2 : 2 ≤ (rc R (rest (U + 1)) x).pass := by
        have := (pi_rest R h0 hU).ps x hx
        omega
      rcases hC x hx.1 hx.2 h2 with ⟨g, c, d, e, ⟨f1, f2⟩ | ⟨f1, f2, f3⟩⟩ |
        ⟨h, p, fw, pin, hA, g1, g2, g3, g4, g5, g6, g7⟩
      · exact .stay (hhd ▸ g) (hgd ▸ c) (f1.trans (hpa x).symm)
          (fun _ => ⟨f2.trans (e3 x), e.trans (e2 x)⟩) fun h => absurd h h1
      · have hz : (tgt (rc R (rest U + 4) x)).map Prod.fst = some 0 := by rw [f1]; rfl
        obtain ⟨z1, z2⟩ := tgt_zero hz
        obtain ⟨-, z3⟩ := tgt_end hz
        unfold tport at z3
        by_cases h3 : (rc R (rest U + 4) x).pass = 1
        · rw [ite_eq_left h3] at z3
          exact .fin1 (hhd ▸ g) (hgd ▸ c) ((hpa x).trans h3) (by omega) (e.trans (e2 x))
            ((e1 x).symm.trans z2) (clo x g h3 (z1 h3) z3) f3
        · rw [ite_eq_right h3] at z3
          have h4 := hps x g
          exact .fin2 (hhd ▸ g) (hgd ▸ c) (by rw [hpa]; omega) (by rw [hpa]; exact f2)
            (e.trans (e2 x)) ((e1 x).symm.trans z2) ((e3 x).symm.trans z3) f3
      · have ho := hA.out
        have hb := hA.back
        rw [(H.mo x g2).2.1] at ho hb
        refine .walk h (hhd ▸ hA.hd) (hgd ▸ g1) (hse ▸ g2) (hgd ▸ g3) (by rw [hpa]; exact g6)
          (g5.trans (e2 x)) (if fw then 0 else pin) ?_ (by rw [hpa]; exact g7)
        rw [← e3, E.nb, e4, ← e5, ← e1]
        rcases tgt_walk g6 hA.tg with ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨a, b ▸ lead_nb R g2 ho, by rw [c]; rfl⟩
        · subst b
          refine Or.inr ⟨a, ⟨lead_nb R g2 ho, g1.symm⟩, ?_⟩
          rw [c]
          exact lead_inj hb (bk_lead R ho)

/-! ## The history of a group -/

/-- The settler `i` is in the group `G` at the rest round of `V`. -/
def At (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (V : ℕ) (i : Fin k) : Prop :=
  Se R (rest V) i ∧ gp R (rest V) i = G

/-- The settler `i` was in the group `G` at some rest round up to `U`. -/
def Hw (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (i : Fin k) : Prop := ∃ V ≤ U, At R G V i

/-- `j` was behind a child port of `i`, while `i` was in the group `G`, up to `U`. -/
def Hk (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (i j : Fin k) : Prop :=
  ∃ V ≤ U, At R G V i ∧ ∃ q, (rc R (rest V) i).kids.testBit q = true ∧ Nb R (rest V) i (q + 1) j

/-- All neighbours of `i` have been in the group `G` up to `U`. -/
def Cl (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (i : Fin k) : Prop :=
  ∀ p, p ≠ 0 → p ≤ w.G.degree (R.pos (rest U) i) → ∃ j, Nb R (rest U) i p j ∧ Hw R G U j

/-- The way from `h` to the root is cut: a parent on it went to a larger group. -/
def Cut (R : PhaseRun tkRule w k) (T : ℕ) (h : Fin k) : Prop :=
  ∃ z, Relation.ReflTransGen (Up R T) h z ∧ (rc R T z).par ≠ 0 ∧ ¬ ∃ y, Up R T z y

/-- Homes stay and groups do not decrease, over many units. -/
theorem mono_le (R : PhaseRun tkRule w k) (h0 : Start R) {V U : ℕ} (hVU : V ≤ U) (hU : Pre R U)
    {i : Fin k} (hi : Se R (rest V) i) : Se R (rest U) i ∧
      R.pos (rest U) i = R.pos (rest V) i ∧ gp R (rest V) i ≤ gp R (rest U) i := by
  induction U, hVU using Nat.le_induction with
  | base => exact ⟨hi, rfl, le_rfl⟩
  | succ U _ ih =>
    obtain ⟨a, b, c⟩ := ih fun V hV => hU V (Nat.lt_succ_of_lt hV)
    obtain ⟨a', b', c'⟩ := home_mono R h0 hU a
    exact ⟨a', b'.trans b, c.trans c'⟩

/-- Neighbours stay. -/
theorem nb_le (R : PhaseRun tkRule w k) (h0 : Start R) {V U : ℕ} (hVU : V ≤ U) (hU : Pre R U)
    {i j : Fin k} {p : ℕ} (hi : Se R (rest V) i) (h : Nb R (rest V) i p j) :
    Nb R (rest U) i p j := by
  obtain ⟨a, b, -⟩ := mono_le R h0 hVU hU h.2.1
  refine lead_nb R a ?_
  rw [b, (mono_le R h0 hVU hU hi).2.1]
  exact nb_lead R h

/-- Neighbours were neighbours before, when they had their homes. -/
theorem nb_ge (R : PhaseRun tkRule w k) (h0 : Start R) {V U : ℕ} (hVU : V ≤ U) (hU : Pre R U)
    {i j : Fin k} {p : ℕ} (hi : Se R (rest V) i) (hj : Se R (rest V) j) (h : Nb R (rest U) i p j) :
    Nb R (rest V) i p j := by
  refine lead_nb R hj ?_
  rw [← (mono_le R h0 hVU hU hi).2.1, ← (mono_le R h0 hVU hU hj).2.1]
  exact nb_lead R h

/-- Between two rounds in one group a settler is in this group. -/
theorem at_mid (R : PhaseRun tkRule w k) (h0 : Start R) {G : ℕ ×ₗ ℕ} {V V' U : ℕ} (h1 : V ≤ V')
    (h2 : V' ≤ U) (hU : Pre R U) {i : Fin k} (hV : At R G V i) (hi : At R G U i) :
    At R G V' i := by
  obtain ⟨a, -, c⟩ := mono_le R h0 h1 (fun W hW => hU W (hW.trans_le h2)) hV.1
  obtain ⟨-, -, c'⟩ := mono_le R h0 h2 hU a
  exact ⟨a, le_antisymm (c'.trans hi.2.le) (hV.2.ge.trans c)⟩

/-- In one group the parent port stays and child ports are only added. -/
theorem keep_le (R : PhaseRun tkRule w k) (h0 : Start R) {G : ℕ ×ₗ ℕ} {V U : ℕ} (hVU : V ≤ U)
    (hU : Pre R U) {i : Fin k} (hV : At R G V i) (hi : At R G U i) :
    (rc R (rest U) i).par = (rc R (rest V) i).par ∧ ∀ q,
      (rc R (rest V) i).kids.testBit q = true → (rc R (rest U) i).kids.testBit q = true := by
  induction U, hVU using Nat.le_induction with
  | base => exact ⟨rfl, fun _ h => h⟩
  | succ U hle ih =>
    have hm := at_mid R h0 hle (Nat.le_succ U) hU hV hi
    obtain ⟨a, b⟩ := ih (fun V hV => hU V (Nat.lt_succ_of_lt hV)) hm
    obtain ⟨a', b'⟩ := (sp_unit R h0 hU).same i hm.1 (hi.2.trans hm.2.symm)
    exact ⟨a'.trans a, fun q h => b' q (b q h)⟩

/-- The history of a group only grows. -/
theorem Hw.mono {R : PhaseRun tkRule w k} {G : ℕ ×ₗ ℕ} {U : ℕ} {i : Fin k} (h : Hw R G U i) :
    Hw R G (U + 1) i := by
  obtain ⟨V, a, b⟩ := h; exact ⟨V, Nat.le_succ_of_le a, b⟩

/-- The child ports of the history only grow. -/
theorem Hk.mono {R : PhaseRun tkRule w k} {G : ℕ ×ₗ ℕ} {U : ℕ} {i j : Fin k} (h : Hk R G U i j) :
    Hk R G (U + 1) i j := by
  obtain ⟨V, a, b⟩ := h; exact ⟨V, Nat.le_succ_of_le a, b⟩

/-- A settler of the past is a settler now. -/
theorem Hw.se {R : PhaseRun tkRule w k} (h0 : Start R) {G : ℕ ×ₗ ℕ} {U : ℕ} (hU : Pre R U)
    {i : Fin k} (h : Hw R G U i) : Se R (rest U) i := by
  obtain ⟨V, a, b⟩ := h; exact (mono_le R h0 a hU b.1).1

/-- A checked node stays checked. -/
theorem Cl.mono {R : PhaseRun tkRule w k} (h0 : Start R) {G : ℕ ×ₗ ℕ} {U : ℕ} (hU : Pre R (U + 1))
    {i : Fin k} (hi : Se R (rest U) i) (h : Cl R G U i) : Cl R G (U + 1) i := by
  intro p hp hd
  rw [(mono_le R h0 (Nat.le_succ U) hU hi).2.1] at hd
  obtain ⟨j, a, b⟩ := h p hp hd
  exact ⟨j, nb_le R h0 (Nat.le_succ U) hU hi a, b.mono⟩

/-- `Clo` closes the node of a token. -/
theorem Clo.cl {R : PhaseRun tkRule w k} {U : ℕ} {h : Fin k} (hc : Clo R (rest U) h)
    (hI : (rc R (rest U) h).pdone = true → (rc R (rest U) h).nxt = 0 →
      Cl R (gp R (rest U) h) U h) : Cl R (gp R (rest U) h) U h := by
  rcases hc with ⟨a, b⟩ | hc
  · exact hI a b
  · intro p hp hd
    obtain ⟨j, a, b⟩ := hc p hp hd
    exact ⟨j, a, U, le_rfl, a.2.1, b⟩

/-- A child port of the past, seen now. -/
theorem Hk.now {R : PhaseRun tkRule w k} (h0 : Start R) {G : ℕ ×ₗ ℕ} {U : ℕ} (hU : Pre R U)
    {i j : Fin k} (h : Hk R G U i j) (hi : At R G U i) :
    ∃ q, (rc R (rest U) i).kids.testBit q = true ∧ Nb R (rest U) i (q + 1) j := by
  obtain ⟨V, a, b, q, c, d⟩ := h
  exact ⟨q, (keep_le R h0 a hU b hi).2 q c, nb_le R h0 a hU b.1 d⟩

/-- **A way to the root** stays, or it is cut. -/
theorem Sp.way {R : PhaseRun tkRule w k} {T T' : ℕ} (H : Sp R T T') {x y : Fin k}
    (hx : Se R T x) (hg : gp R T' x = gp R T x) (h : Relation.ReflTransGen (Up R T) x y) :
    (Relation.ReflTransGen (Up R T') x y ∧ Se R T y ∧ gp R T' y = gp R T y) ∨ Cut R T' x := by
  have nb : ∀ {i j p}, Se R T i → Nb R T i p j → Nb R T' i p j := by
    intro i j p hi h
    refine lead_nb R (H.mo j h.2.1).1 ?_
    rw [(H.mo j h.2.1).2.1, (H.mo i hi).2.1]; exact nb_lead R h
  induction h with
  | refl => exact Or.inl ⟨.refl, hx, hg⟩
  | tail _ hu ih =>
    rename_i y z _
    rcases ih with ⟨h1, h2, h3⟩ | h
    · have hn := nb h2 hu.1
      rw [← (H.same y h2 h3).1] at hn
      by_cases hz : gp R T' z = gp R T z
      · exact Or.inl ⟨h1.tail ⟨hn, hz.trans (hu.2.trans h3.symm)⟩, hu.1.2.1, hz⟩
      · refine Or.inr ⟨y, h1, (nb_lead R hn).1, ?_⟩
        rintro ⟨y', hy'⟩
        obtain rfl := nb_unique H.iT' hy'.1 hn
        exact hz (hy'.2.trans (h3.trans hu.2.symm))
    · exact Or.inr h

/-- A cut stays. -/
theorem Sp.cut {R : PhaseRun tkRule w k} {T T' : ℕ} (H : Sp R T T') {x : Fin k}
    (hx : Se R T x) (hg : gp R T' x = gp R T x) (h : Cut R T x) : Cut R T' x := by
  obtain ⟨z, h, h1, h2⟩ := h
  rcases H.way hx hg h with ⟨h3, h4, h5⟩ | h
  · refine ⟨z, h3, ?_, ?_⟩
    · rw [(H.same z h4 h5).1]; exact h1
    · rintro ⟨y, hy⟩
      rcases (H.up z y (H.mo z h4).1 hy).2.2 with ⟨-, -, h6⟩ | h6
      · exact h2 ⟨y, h6⟩
      · exact h6 ⟨h4, h5⟩
  · exact h

/-! ## Pass 1: the tree covers the group, and the nodes behind the token are checked -/

/-- **Pass 1.**  Every settler that was in the group hangs on the way from the token to the root, and
is on this way or has only neighbours that were in the group; or the way is cut. -/
structure Q1 (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (h : Fin k) : Prop where
  root : ∃ r, ∀ V ≤ U, ∀ i, At R G V i → (rc R (rest V) i).par = 0 → i = r
  tr : Cut R (rest U) h ∨ ∀ i, Hw R G U i →
    (∃ x, Relation.ReflTransGen (Up R (rest U)) h x ∧ Relation.ReflTransGen (Hk R G U) x i) ∧
    (Relation.ReflTransGen (Up R (rest U)) h i ∨ Cl R G U i)
  clo : (rc R (rest U) h).pdone = true → (rc R (rest U) h).nxt = 0 → Cl R G U h

/-- The subtree of `j` was in the group `G` at the rest round of `T₀`. -/
def Dn (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (T₀ : ℕ) (j : Fin k) : Prop :=
  ∀ i, Relation.ReflTransGen (Hk R G T₀) j i → At R G T₀ i

/-- **Pass 2.**  `T₀` is the end of pass 1 and `r` the root; the subtrees that the token has passed
were in the group at `T₀`. -/
structure Q2 (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (h : Fin k) (T₀ : ℕ) (r : Fin k) :
    Prop where
  le : T₀ ≤ U
  cl : ∀ i, Hw R G T₀ i → Cl R G T₀ i
  rch : ∀ i, Hw R G T₀ i → Relation.ReflTransGen (Hk R G T₀) r i
  rt : ∀ i, At R G T₀ i → (rc R (rest T₀) i).par = 0 → i = r
  link : ∀ i, At R G U i → At R G T₀ i ∧ (rc R (rest U) i).kids = (rc R (rest T₀) i).kids
  kc : (rc R (rest U) h).cur ≠ 0 →
    (rc R (rest U) h).kids.testBit ((rc R (rest U) h).cur - 1) = true
  low : ∀ q, (rc R (rest U) h).kids.testBit q = true →
    ((rc R (rest U) h).cur = 0 ∨ q + 1 < (rc R (rest U) h).cur) →
    ∀ j, Nb R (rest U) h (q + 1) j → Dn R G T₀ j
  path : ∀ x y, Relation.ReflTransGen (Up R (rest U)) h x → Up R (rest U) x y → ∀ q,
    (rc R (rest U) y).kids.testBit q = true → q + 1 < bk R (rest U) x (rc R (rest U) x).par →
    ∀ j, Nb R (rest U) y (q + 1) j → Dn R G T₀ j

/-- **The start of pass 3**: at the end of pass 1 everybody was in the group of the token. -/
structure Q3 (R : PhaseRun tkRule w k) (G : ℕ ×ₗ ℕ) (U : ℕ) (h : Fin k) (T₀ : ℕ) : Prop where
  le : T₀ ≤ U
  all : ∀ i, At R G T₀ i
  rt : ∀ i, (rc R (rest T₀) i).par = 0 → i = h
  par : (rc R (rest U) h).par = 0
  cur : (rc R (rest U) h).cur =
    nextKid (w.G.degree (R.pos (rest U) h)) (rc R (rest U) h).kids 0

/-- **The history of the group of a token.** -/
structure Qh (R : PhaseRun tkRule w k) (U : ℕ) (h : Fin k) : Prop where
  dom : ∀ V ≤ U, ∀ i, Se R (rest V) i → (rc R (rest V) i).gb = (rc R (rest U) h).gb →
    (rc R (rest V) i).gl ≤ (rc R (rest U) h).gl
  q1 : (rc R (rest U) h).pass = 1 → Q1 R (gp R (rest U) h) U h
  q2 : (rc R (rest U) h).pass = 2 → ∃ T₀ r, Q2 R (gp R (rest U) h) U h T₀ r
  q3 : (rc R (rest U) h).pass = 3 → ∃ T₀, Q3 R (gp R (rest U) h) U h T₀

/-- The next child port is a child port, and no child port before it is left out. -/
theorem nextKid_spec {d K c : ℕ} : (nextKid d K c ≠ 0 → K.testBit (nextKid d K c - 1) = true) ∧
    ∀ q, q < d → c ≤ q → K.testBit q = true → nextKid d K c ≠ 0 ∧ nextKid d K c ≤ q + 1 := by
  unfold nextKid
  split
  · rename_i x hx
    refine ⟨fun _ => ?_, fun q h1 h2 h3 => ⟨by omega, ?_⟩⟩
    · have := List.find?_some hx
      simp only [Bool.and_eq_true] at this
      exact this.2
    · by_contra h4
      rw [List.find?_range_eq_some] at hx
      have := hx.2.2 q (by omega)
      simp [h2, h3] at this
  · rename_i hx
    refine ⟨fun h => absurd rfl h, fun q h1 h2 h3 => ?_⟩
    rw [List.find?_eq_none] at hx
    have := hx q (List.mem_range.mpr h1)
    simp [h2, h3] at this

/-- **The first rest round**: every settler is a token of pass 1 without parent and children. -/
theorem zero_all (R : PhaseRun tkRule w k) (h0 : Start R) {i : Fin k} (hi : Se R (rest 0) i) :
    (rc R (rest 0) i).head = true ∧ (rc R (rest 0) i).pass = 1 ∧
      (rc R (rest 0) i).pdone = false := by
  have hz : ∀ x, rc R 0 x = {} := fun x => by unfold rc; rw [h0 x]; exact dec_zero
  obtain ⟨m, N⟩ := nod_se (start_mid R h0) rfl hi
  have hm : m.head = true ∧ m.pdone = false ∧ m.pass = 1 := by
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
        subst hm
        unfold fresh0
        split <;> exact ⟨rfl, rfl, rfl⟩
  have h2 : ∀ z, (levelup z m).head = true ∧ (levelup z m).pdone = false ∧
      (levelup z m).pass = 1 := by
    intro z
    cases z with
    | none => exact hm
    | some z => exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a1, a3, a4⟩ := h2 (mate0 (al R 0 i) (R.lab i, m))
  have h3 : endpass (w.G.degree (R.pos 0 i)) (levelup (mate0 (al R 0 i) (R.lab i, m)) m) =
      levelup (mate0 (al R 0 i) (R.lab i, m)) m := by
    unfold endpass
    refine ite_eq_right fun h => ?_
    have := (tgt_zero h.2).1 a4
    rw [a3] at this; simp at this
  have hn := N.new
  rw [h3] at hn
  change (rc R (0 + 1) i).head = true ∧ (rc R (0 + 1) i).pass = 1 ∧ (rc R (0 + 1) i).pdone = false
  rw [hn]
  exact ⟨a1, a4, a3⟩

/-- The history at the first rest round. -/
theorem qh_zero (R : PhaseRun tkRule w k) (h0 : Start R) {h : Fin k} (hh : Hd R (rest 0) h) :
    Qh R 0 h := by
  have hI := inv_rest R h0 (U := 0) fun V hV => absurd hV (Nat.not_lt_zero V)
  obtain ⟨a, b, c⟩ := zero_all R h0 hh.1
  have only : ∀ V ≤ 0, ∀ i, At R (gp R (rest 0) h) V i → i = h := by
    intro V hV i hi
    obtain rfl := Nat.le_zero.mp hV
    exact hd_eq hI ⟨hi.1, (zero_all R h0 hi.1).1⟩ hh hi.2
  refine ⟨fun V hV i hi hb => ?_, fun _ => ⟨⟨h, fun V hV i hi _ => only V hV i hi⟩, Or.inr ?_, ?_⟩,
    fun h => by omega, fun h => by omega⟩
  · obtain rfl := Nat.le_zero.mp hV
    exact dom_gl hI hh hi hb
  · rintro i ⟨V, hV, hi⟩
    obtain rfl := only V hV i hi
    exact ⟨⟨i, .refl, .refl⟩, Or.inl .refl⟩
  · intro h1; rw [c] at h1; simp at h1

/-- **One unit of pass 1**, when the token waits, captures a node, or comes back from a child. -/
theorem q1_step (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} {h x : Fin k} (hQ : Q1 R G U h) (hd : At R G U h) (hx : At R G (U + 1) x)
    (hN : ∀ i, At R G (U + 1) i → i ≠ x → At R G U i)
    (hc : (x = h ∧ ((rc R (rest (U + 1)) h).pdone = true → (rc R (rest (U + 1)) h).nxt = 0 →
        Cl R G U h)) ∨
      ((rc R (rest (U + 1)) x).pdone = false ∧
        Nb R (rest (U + 1)) x (rc R (rest (U + 1)) x).par h) ∨
      ((rc R (rest (U + 1)) x).pdone = false ∧ At R G U x ∧ Up R (rest U) h x ∧ Cl R G U h ∧
        Hk R G (U + 1) x h)) : Q1 R G (U + 1) x := by
  have H := sp_unit R h0 hU
  have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
  have hkm : ∀ {a b}, Relation.ReflTransGen (Hk R G U) a b →
      Relation.ReflTransGen (Hk R G (U + 1)) a b := fun h =>
    Relation.ReflTransGen.mono (fun _ _ => Hk.mono) _ _ h
  have hw : ∀ i, Hw R G (U + 1) i → i = x ∨ Hw R G U i := by
    rintro i ⟨V, hV, hi⟩
    rcases Nat.lt_or_ge U V with h1 | h1
    · obtain rfl : V = U + 1 := by omega
      by_cases e : i = x
      · exact Or.inl e
      · exact Or.inr ⟨U, le_rfl, hN i hi e⟩
    · exact Or.inr ⟨V, h1, hi⟩
  have rootOld : At R G U x ∨ (rc R (rest (U + 1)) x).par ≠ 0 →
      ∃ r, ∀ V ≤ U + 1, ∀ i, At R G V i → (rc R (rest V) i).par = 0 → i = r := by
    intro hx'
    obtain ⟨r, hr⟩ := hQ.root
    refine ⟨r, fun V hV i hi hp => ?_⟩
    rcases Nat.lt_or_ge U V with h1 | h1
    · obtain rfl : V = U + 1 := by omega
      have hiU : At R G U i := by
        by_cases e : i = x
        · subst e
          exact hx'.resolve_right fun h => h hp
        · exact hN i hi e
      refine hr U le_rfl i hiU ?_
      rw [← (H.same i hiU.1 (hi.2.trans hiU.2.symm)).1]; exact hp
    · exact hr V h1 i hi hp
  rcases hc with ⟨rfl, hc⟩ | ⟨hpd, hn⟩ | ⟨hpd, hxU, hu, hcl, hk⟩
  · have hg := hx.2.trans hd.2.symm
    refine ⟨rootOld (Or.inl hd), ?_, fun a b => (hc a b).mono h0 hU hd.1⟩
    rcases hQ.tr with hq | hq
    · exact Or.inl (H.cut hd.1 hg hq)
    · by_cases hC : Cut R (rest (U + 1)) x
      · exact Or.inl hC
      · refine Or.inr fun i hi => ?_
        have hi' : Hw R G U i := by
          rcases hw i hi with rfl | h
          · exact ⟨U, le_rfl, hd⟩
          · exact h
        obtain ⟨⟨y, h1, h2⟩, h3⟩ := hq i hi'
        refine ⟨⟨y, ((H.way hd.1 hg h1).resolve_right hC).1, hkm h2⟩, ?_⟩
        rcases h3 with h3 | h3
        · exact Or.inl ((H.way hd.1 hg h3).resolve_right hC).1
        · exact Or.inr (h3.mono h0 hU (hi'.se h0 hU'))
  · refine ⟨rootOld (Or.inr (nb_lead R hn).1), ?_, fun a => by rw [hpd] at a; simp at a⟩
    by_cases hg : gp R (rest (U + 1)) h = gp R (rest U) h
    · have hup : Up R (rest (U + 1)) x h := ⟨hn, hg.trans (hd.2.trans hx.2.symm)⟩
      have hcx : Cut R (rest (U + 1)) h → Cut R (rest (U + 1)) x := by
        rintro ⟨z, a, b⟩; exact ⟨z, .head hup a, b⟩
      rcases hQ.tr with hq | hq
      · exact Or.inl (hcx (H.cut hd.1 hg hq))
      · by_cases hC : Cut R (rest (U + 1)) h
        · exact Or.inl (hcx hC)
        · refine Or.inr fun i hi => ?_
          rcases hw i hi with rfl | hi'
          · exact ⟨⟨i, .refl, .refl⟩, Or.inl .refl⟩
          · obtain ⟨⟨y, h1, h2⟩, h3⟩ := hq i hi'
            refine ⟨⟨y, .head hup ((H.way hd.1 hg h1).resolve_right hC).1, hkm h2⟩, ?_⟩
            rcases h3 with h3 | h3
            · exact Or.inl (.head hup ((H.way hd.1 hg h3).resolve_right hC).1)
            · exact Or.inr (h3.mono h0 hU (hi'.se h0 hU'))
    · refine Or.inl ⟨x, .refl, (nb_lead R hn).1, ?_⟩
      rintro ⟨y, hy⟩
      obtain rfl := nb_unique H.iT' hy.1 hn
      exact hg (hy.2.trans (hx.2.trans hd.2.symm))
  · refine ⟨rootOld (Or.inl hxU), ?_, fun a => by rw [hpd] at a; simp at a⟩
    have hg := hx.2.trans hxU.2.symm
    have hd1 : ∀ y, Up R (rest U) h y → y = x := fun y hy => nb_unique H.iT hy.1 hu.1
    rcases hQ.tr with ⟨z, h1, h2, h3⟩ | hq
    · rcases h1.cases_head with e | ⟨y, h4, h5⟩
      · subst e; exact absurd ⟨x, hu⟩ h3
      · rw [hd1 y h4] at h5
        exact Or.inl (H.cut hxU.1 hg ⟨z, h5, h2, h3⟩)
    · by_cases hC : Cut R (rest (U + 1)) x
      · exact Or.inl hC
      · refine Or.inr fun i hi => ?_
        have hi' : Hw R G U i := by
          rcases hw i hi with rfl | h
          · exact ⟨U, le_rfl, hxU⟩
          · exact h
        obtain ⟨⟨y, h1, h2⟩, h3⟩ := hq i hi'
        constructor
        · rcases h1.cases_head with e | ⟨y', h4, h5⟩
          · subst e
            exact ⟨x, .refl, .head hk (hkm h2)⟩
          · rw [hd1 y' h4] at h5
            exact ⟨y, ((H.way hxU.1 hg h5).resolve_right hC).1, hkm h2⟩
        · rcases h3 with h3 | h3
          · rcases h3.cases_head with e | ⟨y', h4, h5⟩
            · subst e
              exact Or.inr (hcl.mono h0 hU hd.1)
            · rw [hd1 y' h4] at h5
              exact Or.inl ((H.way hxU.1 hg h5).resolve_right hC).1
          · exact Or.inr (h3.mono h0 hU (hi'.se h0 hU'))

/-! ## Pass 2 -/

/-- One unit keeps the link to the end of pass 1. -/
theorem link_step (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} {x : Fin k} (hx : Hd R (rest (U + 1)) x) (hxU : At R G U x)
    (hg : gp R (rest (U + 1)) x = G) (hk : (rc R (rest (U + 1)) x).kids = (rc R (rest U) x).kids) :
    ∀ i, At R G (U + 1) i → At R G U i ∧ (rc R (rest (U + 1)) i).kids = (rc R (rest U) i).kids := by
  have H := sp_unit R h0 hU
  intro i hi
  by_cases e : i = x
  · subst e; exact ⟨hxU, hk⟩
  · obtain ⟨a, b, c⟩ := H.old i hi.1 fun h => e (hd_eq H.iT' h hx (hi.2.trans hg.symm))
    exact ⟨⟨a, b.symm.trans hi.2⟩, c⟩

/-- A parent edge after the unit was one before, inside the linked group. -/
theorem up_back (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} (hl : ∀ i, At R G (U + 1) i → At R G U i) {i j : Fin k} (hi : At R G (U + 1) i)
    (h : Up R (rest (U + 1)) i j) : Up R (rest U) i j ∧ At R G (U + 1) j := by
  have H := sp_unit R h0 hU
  have hiU := hl i hi
  rcases (H.up i j hi.1 h).2.2 with ⟨-, -, a⟩ | a
  · exact ⟨a, h.1.2.1, h.2.trans hi.2⟩
  · exact absurd ⟨hiU.1, hi.2.trans hiU.2.symm⟩ a

/-- The same for a way. -/
theorem way_back (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} (hl : ∀ i, At R G (U + 1) i → At R G U i) {i j : Fin k} (hi : At R G (U + 1) i)
    (h : Relation.ReflTransGen (Up R (rest (U + 1))) i j) :
    Relation.ReflTransGen (Up R (rest U)) i j ∧ At R G (U + 1) j := by
  induction h with
  | refl => exact ⟨.refl, hi⟩
  | tail _ hu ih =>
    obtain ⟨a, b⟩ := up_back R h0 hU hl ih.2 hu
    exact ⟨ih.1.tail a, b⟩

/-- **The end of pass 2**: the whole tree was in the group at the end of pass 1, and it covers the
graph. -/
theorem all_at (R : PhaseRun tkRule w k) (h0 : Start R) {G : ℕ ×ₗ ℕ} {T₀ : ℕ} (hU : Pre R T₀)
    {r : Fin k} (hcl : ∀ i, Hw R G T₀ i → Cl R G T₀ i)
    (hrch : ∀ i, Hw R G T₀ i → Relation.ReflTransGen (Hk R G T₀) r i) (hr : At R G T₀ r)
    (hD : ∀ q, (rc R (rest T₀) r).kids.testBit q = true → ∀ j, Nb R (rest T₀) r (q + 1) j →
      Dn R G T₀ j) : ∀ i, At R G T₀ i := by
  have hall : ∀ i, Hw R G T₀ i → At R G T₀ i := by
    intro i hi
    rcases (hrch i hi).cases_head with e | ⟨j, h1, h2⟩
    · exact e ▸ hr
    · obtain ⟨q, a, b⟩ := h1.now h0 hU hr
      exact hD q a j b i h2
  have hnode : ∀ v, ∃ j, At R G T₀ j ∧ R.pos (rest T₀) j = v := by
    intro v
    have hre := R.hconn.preconnected (R.pos (rest T₀) r) v
    rw [SimpleGraph.reachable_iff_reflTransGen] at hre
    induction hre with
    | refl => exact ⟨r, hr, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨i, hi, rfl⟩ := ih
      obtain ⟨p, hp, hpn⟩ := (w.compat _ _).mp hadj
      obtain ⟨j, a, b⟩ := hcl i ⟨T₀, le_rfl, hi⟩ (p.val + 1) (Nat.succ_ne_zero _) hp
      refine ⟨j, hall j b, ?_⟩
      exact (nb_lead R a).unique ⟨Nat.succ_ne_zero _, hp, p, rfl, hpn⟩
  have hsur : Function.Surjective (R.pos (rest T₀)) := fun v => by
    obtain ⟨j, -, h⟩ := hnode v; exact ⟨j, h⟩
  have hbij : Function.Bijective (R.pos (rest T₀)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsur, by simp [R.hkn]⟩
  intro i
  obtain ⟨j, a, b⟩ := hnode (R.pos (rest T₀) i)
  exact hbij.1 b ▸ a

/-- The start of pass 2. -/
theorem q2_start (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} {h : Fin k} (hh : Hd R (rest (U + 1)) h) (hd : At R G U h)
    (hx : At R G (U + 1) h) (hQ : Q1 R G U h) (hp : (rc R (rest U) h).par = 0)
    (hk : (rc R (rest (U + 1)) h).kids = (rc R (rest U) h).kids) (hcl : Cl R G U h)
    (hc : (rc R (rest (U + 1)) h).cur =
      nextKid (w.G.degree (R.pos (rest (U + 1)) h)) (rc R (rest (U + 1)) h).kids 0) :
    Q2 R G (U + 1) h U h := by
  have H := sp_unit R h0 hU
  have hl := link_step R h0 hU hh hd hx.2 hk
  have no : ∀ y, ¬ Up R (rest U) h y := fun y hy => (nb_lead R hy.1).1 hp
  have only : ∀ y, Relation.ReflTransGen (Up R (rest U)) h y → h = y := by
    intro y hy
    rcases hy.cases_head with e | ⟨c, h, -⟩
    · exact e
    · exact absurd h (no c)
  have hq := hQ.tr.resolve_left fun ⟨z, a, b, _⟩ => b (only z a ▸ hp)
  refine ⟨Nat.le_succ U, fun i hi => ?_, fun i hi => ?_, fun i hi hpi => ?_, hl, fun hc0 => ?_,
    fun q hq hqc j hj => ?_, fun x y hx' hy => ?_⟩
  · rcases (hq i hi).2 with h1 | h1
    · exact only i h1 ▸ hcl
    · exact h1
  · obtain ⟨⟨x, h1, h2⟩, -⟩ := hq i hi
    rw [← only x h1] at h2; exact h2
  · obtain ⟨r, hr⟩ := hQ.root
    rw [hr U le_rfl i hi hpi, hr U le_rfl h hd hp]
  · rw [hc] at hc0 ⊢
    exact nextKid_spec.1 hc0
  · have hqd : q < w.G.degree (R.pos (rest (U + 1)) h) := (nb_lead R hj).2.1
    have := (nextKid_spec (c := 0)).2 q hqd (Nat.zero_le q) hq
    rw [← hc] at this
    omega
  · obtain ⟨a, b⟩ := way_back R h0 hU (fun i hi => (hl i hi).1) hx hx'
    obtain ⟨c, -⟩ := up_back R h0 hU (fun i hi => (hl i hi).1) b hy
    rw [← only x a] at c
    exact absurd c (no y)

/-- The end of pass 2, at the root. -/
theorem q3_start (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U)
    {G : ℕ ×ₗ ℕ} {h x r : Fin k} {T₀ : ℕ} (hQ : Q2 R G U h T₀ r) (hx : At R G U x)
    (hp : (rc R (rest U) x).par = 0)
    (hD : ∀ q, (rc R (rest U) x).kids.testBit q = true → ∀ j, Nb R (rest U) x (q + 1) j →
      Dn R G T₀ j) :
    (∀ i, At R G T₀ i) ∧ ∀ i, (rc R (rest T₀) i).par = 0 → i = x := by
  have hU0 : Pre R T₀ := fun V hV => hU V (hV.trans_le hQ.le)
  obtain ⟨a, b⟩ := hQ.link x hx
  have e := (keep_le R h0 hQ.le hU a hx).1
  obtain rfl := hQ.rt x a (e.symm.trans hp)
  have hall := all_at R h0 hU0 hQ.cl hQ.rch a fun q hq j hj =>
    hD q (b ▸ hq) j (nb_le R h0 hQ.le hU a.1 hj)
  exact ⟨hall, fun i hi => hQ.rt i (hall i) hi⟩

/-- A token of pass 2 that waits. -/
theorem q2_stay (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} {h r : Fin k} {T₀ : ℕ} (hQ : Q2 R G U h T₀ r) (hh : Hd R (rest (U + 1)) h)
    (hd : At R G U h) (hx : At R G (U + 1) h)
    (hc : (rc R (rest (U + 1)) h).cur = (rc R (rest U) h).cur)
    (hk : (rc R (rest (U + 1)) h).kids = (rc R (rest U) h).kids) : Q2 R G (U + 1) h T₀ r := by
  have H := sp_unit R h0 hU
  have hl := link_step R h0 hU hh hd hx.2 hk
  have hl' := fun i hi => (hl i hi).1
  have kidU : ∀ i, At R G U i → ∀ q, (rc R (rest U) i).kids.testBit q = true → ∀ j,
      Nb R (rest (U + 1)) i (q + 1) j → Nb R (rest U) i (q + 1) j := by
    intro i hi q hq j hj
    obtain ⟨j', a, -⟩ := H.tr.kid i hi.1 q hq
    obtain rfl := nb_unique H.iT' hj (nb_le R h0 (Nat.le_succ U) hU hi.1 a)
    exact a
  refine ⟨Nat.le_succ_of_le hQ.le, hQ.cl, hQ.rch, hQ.rt, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hl i hi
    obtain ⟨c, d⟩ := hQ.link i a
    exact ⟨c, b.trans d⟩
  · rw [hc, hk]; exact hQ.kc
  · rw [hc, hk]
    exact fun q hq hqc j hj => hQ.low q hq hqc j (kidU h hd q hq j hj)
  · intro x y hx' hy q hq hqb j hj
    obtain ⟨a, b⟩ := way_back R h0 hU hl' hx hx'
    obtain ⟨c, d⟩ := up_back R h0 hU hl' b hy
    obtain ⟨e, f⟩ := hl y d
    rw [f] at hq
    have hxU := hl' x b
    refine hQ.path x y a c q hq ?_ j (kidU y e q hq j hj)
    rw [(H.same x hxU.1 (b.2.trans hxU.2.symm)).1] at hqb
    unfold bk at hqb ⊢
    rwa [(H.mo x hxU.1).2.1] at hqb

/-- **A token of pass 2 that walks** to a child or back to the parent. -/
theorem q2_walk (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} {h x r : Fin k} {T₀ : ℕ} (hQ : Q2 R G U h T₀ r) (hh : Hd R (rest (U + 1)) x)
    (hd : At R G U h) (hxU : At R G U x) (hx : At R G (U + 1) x)
    (hk : (rc R (rest (U + 1)) x).kids = (rc R (rest U) x).kids) {q₀ : ℕ}
    (hm : ((rc R (rest U) h).cur ≠ 0 ∧ Nb R (rest U) h (rc R (rest U) h).cur x ∧ q₀ = 0) ∨
      ((rc R (rest U) h).cur = 0 ∧ Up R (rest U) h x ∧
        q₀ = bk R (rest U) h (rc R (rest U) h).par)) :
    ((rc R (rest (U + 1)) x).cur =
        nextKid (w.G.degree (R.pos (rest (U + 1)) x)) (rc R (rest (U + 1)) x).kids q₀ →
      Q2 R G (U + 1) x T₀ r) ∧
    ((rc R (rest (U + 1)) x).par = 0 →
      nextKid (w.G.degree (R.pos (rest (U + 1)) x)) (rc R (rest (U + 1)) x).kids q₀ = 0 →
      (∀ i, At R G T₀ i) ∧ ∀ i, (rc R (rest T₀) i).par = 0 → i = x) := by
  have H := sp_unit R h0 hU
  have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
  have hl := link_step R h0 hU hh hxU hx.2 hk
  have hl' := fun i hi => (hl i hi).1
  have kidU : ∀ i, At R G U i → ∀ q, (rc R (rest U) i).kids.testBit q = true → ∀ j,
      Nb R (rest (U + 1)) i (q + 1) j → Nb R (rest U) i (q + 1) j := by
    intro i hi q hq j hj
    obtain ⟨j', a, -⟩ := H.tr.kid i hi.1 q hq
    obtain rfl := nb_unique H.iT' hj (nb_le R h0 (Nat.le_succ U) hU hi.1 a)
    exact a
  have hparx : (rc R (rest (U + 1)) x).par = (rc R (rest U) x).par :=
    (H.same x hxU.1 (hx.2.trans hxU.2.symm)).1
  have hposx := (H.mo x hxU.1).2.1
  -- the children of `x` before the port `q₀` or at it
  have low : ∀ q, (rc R (rest U) x).kids.testBit q = true → q < q₀ →
      ∀ j, Nb R (rest U) x (q + 1) j → Dn R G T₀ j := by
    intro q hq hlt j hj
    rcases hm with ⟨-, -, e⟩ | ⟨hc0, hu, e⟩
    · omega
    · rcases Nat.lt_or_ge (q + 1) q₀ with h1 | h1
      · exact hQ.path h x .refl hu q hq (e ▸ h1) j hj
      · have e' : q + 1 = bk R (rest U) h (rc R (rest U) h).par := by omega
        have hb := bk_lead R (nb_lead R hu.1)
        rw [← e'] at hb
        obtain rfl : j = h := H.iT.rest.inj j h hj.2.1 hd.1 ((nb_lead R hj).unique hb)
        intro i hi
        rcases hi.cases_head with e2 | ⟨y, h2, h3⟩
        · exact e2 ▸ (hQ.link _ hd).1
        · obtain ⟨a, b⟩ := hQ.link _ hd
          obtain ⟨q', c, d⟩ := h2.now h0 (fun V hV => hU' V (hV.trans_le hQ.le)) a
          exact hQ.low q' (b ▸ c) (Or.inl hc0) y (nb_le R h0 hQ.le hU' a.1 d) i h3
  -- no child between `q₀` and the next one
  have gap : ∀ q, (rc R (rest U) x).kids.testBit q = true →
      (nextKid (w.G.degree (R.pos (rest (U + 1)) x)) (rc R (rest (U + 1)) x).kids q₀ = 0 ∨
        q + 1 < nextKid (w.G.degree (R.pos (rest (U + 1)) x)) (rc R (rest (U + 1)) x).kids q₀) →
      ∀ j, Nb R (rest U) x (q + 1) j → Dn R G T₀ j := by
    intro q hq hn j hj
    refine low q hq ?_ j hj
    by_contra h1
    have hqd : q < w.G.degree (R.pos (rest (U + 1)) x) := by
      rw [hposx]; exact (nb_lead R hj).2.1
    have := (nextKid_spec (c := q₀)).2 q hqd (by omega) (hk ▸ hq)
    omega
  -- a child of the token has its parent port to it
  have child : (rc R (rest U) h).cur ≠ 0 → Nb R (rest U) h (rc R (rest U) h).cur x →
      (rc R (rest U) x).par = bk R (rest U) h (rc R (rest U) h).cur := by
    intro hc0 hn
    obtain ⟨j, a, -, b⟩ := H.tr.kid h hd.1 _ (hQ.kc hc0)
    have e : (rc R (rest U) h).cur - 1 + 1 = (rc R (rest U) h).cur := by omega
    rw [e] at a b
    obtain rfl := nb_unique H.iT hn a
    exact b (hxU.2.trans hd.2.symm)
  constructor
  · intro hc
    refine ⟨Nat.le_succ_of_le hQ.le, hQ.cl, hQ.rch, hQ.rt, fun i hi => ?_, fun hc0 => ?_, ?_, ?_⟩
    · obtain ⟨a, b⟩ := hl i hi
      obtain ⟨c, d⟩ := hQ.link i a
      exact ⟨c, b.trans d⟩
    · rw [hc] at hc0 ⊢
      exact nextKid_spec.1 hc0
    · intro q hq hqc j hj
      rw [hc] at hqc
      rw [hk] at hq
      exact gap q hq hqc j (kidU x hxU q hq j hj)
    · intro y z hy hz q hq hqb j hj
      obtain ⟨a, b⟩ := way_back R h0 hU hl' hx hy
      obtain ⟨c, d⟩ := up_back R h0 hU hl' b hz
      obtain ⟨e, f⟩ := hl z d
      rw [f] at hq
      have hyU := hl' y b
      have hqb' : q + 1 < bk R (rest U) y (rc R (rest U) y).par := by
        rw [(H.same y hyU.1 (b.2.trans hyU.2.symm)).1] at hqb
        unfold bk at hqb ⊢
        rwa [(H.mo y hyU.1).2.1] at hqb
      have hj' := kidU z e q hq j hj
      rcases hm with ⟨hc0, hn, -⟩ | ⟨-, hu, -⟩
      · have hp := child hc0 hn
        have hb := bk_lead R (nb_lead R hn)
        have hxh : ∀ z, Up R (rest U) x z → z = h := by
          intro z hz
          refine H.iT.rest.inj z h hz.1.2.1 hd.1 ?_
          have := nb_lead R hz.1
          rw [hp] at this
          exact this.unique hb
        rcases a.cases_head with e1 | ⟨y', h1, h2⟩
        · subst e1
          obtain rfl := hxh z c
          have hbb : bk R (rest U) x (rc R (rest U) x).par = (rc R (rest U) z).cur := by
            rw [hp]
            exact lead_inj (bk_lead R hb) (nb_lead R hn)
          exact hQ.low q hq (Or.inr (hbb ▸ hqb')) j hj'
        · rw [hxh y' h1] at h2
          exact hQ.path y z h2 c q hq hqb' j hj'
      · exact hQ.path y z (.head hu a) c q hq hqb' j hj'
  · intro hp hn
    exact q3_start R h0 hU' hQ hxU (hparx ▸ hp) fun q hq j hj => gap q hq (Or.inl hn) j hj

/-- A token of pass 2 or 3 does not capture a node: it walks inside the tree. -/
theorem no_cap (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {G : ℕ ×ₗ ℕ} {h x r : Fin k} {T₀ : ℕ} (hQ : Q2 R G U h T₀ r) (hd : At R G U h)
    (hx : At R G (U + 1) x) (ho : ¬ At R G U x)
    (h2 : ((rc R (rest U) h).cur ≠ 0 ∧
        Lead w (R.pos (rest U) h) (rc R (rest U) h).cur (R.pos (rest (U + 1)) x)) ∨
      ((rc R (rest U) h).cur = 0 ∧
        Lead w (R.pos (rest U) h) (rc R (rest U) h).par (R.pos (rest (U + 1)) x))) : False := by
  have H := sp_unit R h0 hU
  have key : ∀ j p, Nb R (rest U) h p j → gp R (rest U) h ≤ gp R (rest U) j →
      Lead w (R.pos (rest U) h) p (R.pos (rest (U + 1)) x) → False := by
    intro j p hn hg hl
    obtain ⟨a, b, c⟩ := H.mo j hn.2.1
    obtain rfl : j = x := H.iT'.rest.inj j x a hx.1 (b.trans ((nb_lead R hn).unique hl))
    exact ho ⟨hn.2.1, le_antisymm (c.trans hx.2.le) (hd.2.ge.trans hg)⟩
  rcases h2 with ⟨a, b⟩ | ⟨-, b⟩
  · obtain ⟨j, c, d, -⟩ := H.tr.kid h hd.1 _ (hQ.kc a)
    rw [show (rc R (rest U) h).cur - 1 + 1 = (rc R (rest U) h).cur by omega] at c
    exact key j _ c d b
  · obtain ⟨j, c, d⟩ := H.tr.par h hd.1 b.1
    exact key j _ c d b

/-- **One unit keeps the history.** -/
theorem qh_step (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    (hQ : ∀ h, Hd R (rest U) h → Qh R U h) {x : Fin k} (hx : Hd R (rest (U + 1)) x) :
    Qh R (U + 1) x := by
  have H := sp_unit R h0 hU
  have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
  have hps := (pi_rest R h0 hU').ps
  have hle2 : ∀ h, Hd R (rest U) h → (rc R (rest U) h).pass ≤ 2 := by
    intro h hh
    have h1 := H.iT.pass h hh
    have h2 : (rc R (rest U) h).pass ≠ 3 := fun h3 => hU U (Nat.lt_succ_self U) ⟨h, hh, h3⟩
    omega
  -- the largest level
  have dom : ∀ V ≤ U + 1, ∀ i, Se R (rest V) i → (rc R (rest V) i).gb = (rc R (rest (U + 1)) x).gb →
      (rc R (rest V) i).gl ≤ (rc R (rest (U + 1)) x).gl := by
    intro V hV i hi hb
    rcases Nat.lt_or_ge U V with h1 | h1
    · obtain rfl : V = U + 1 := by omega
      exact dom_gl H.iT' hx hi hb
    · obtain ⟨h, a, b, c, -⟩ := token_step R h0 hU hx
      exact ((hQ h a).dom V h1 i hi (hb.trans b.symm)).trans c
  have hxA : At R (gp R (rest (U + 1)) x) (U + 1) x := ⟨hx.1, rfl⟩
  -- settlers of the group other than the token were in the group
  have hN : ∀ i, At R (gp R (rest (U + 1)) x) (U + 1) i → i ≠ x →
      At R (gp R (rest (U + 1)) x) U i := by
    intro i hi hne
    obtain ⟨a, b, -⟩ := H.old i hi.1 fun h => hne (hd_eq H.iT' h hx hi.2)
    exact ⟨a, b.symm.trans hi.2⟩
  cases H.hd x hx with
  | stay hd hg hp hc hq =>
    have hxU : At R (gp R (rest (U + 1)) x) U x := ⟨hd.1, hg.symm⟩
    have h2 := hle2 x hd
    refine ⟨dom, fun h1 => ?_, fun h1 => ?_, fun h1 => by omega⟩
    · have q1 := (hQ x hd).q1 (hp.symm.trans h1)
      rw [← hg] at q1
      refine q1_step R h0 hU q1 hxU hxA hN (Or.inl ⟨rfl, fun a b => ?_⟩)
      have := (hq h1 a b).cl (hg ▸ q1.clo)
      rwa [← hg] at this
    · obtain ⟨T₀, r, q2⟩ := (hQ x hd).q2 (hp.symm.trans h1)
      rw [← hg] at q2
      obtain ⟨c1, c2⟩ := hc (by omega)
      exact ⟨T₀, r, q2_stay R h0 hU q2 hx hxU hxA c1 c2⟩
  | fin1 hd hg hp hp' hk hpar hq hc =>
    have hxU : At R (gp R (rest (U + 1)) x) U x := ⟨hd.1, hg.symm⟩
    refine ⟨dom, fun h1 => by omega, fun _ => ⟨U, x, ?_⟩, fun h1 => by omega⟩
    have q1 := (hQ x hd).q1 hp
    rw [← hg] at q1
    have := hq.cl (hg ▸ q1.clo)
    rw [← hg] at this
    exact q2_start R h0 hU hx hxU hxA q1 hpar hk this hc
  | fin2 hd hg hp hp' hk hpar hc0 hc =>
    have hxU : At R (gp R (rest (U + 1)) x) U x := ⟨hd.1, hg.symm⟩
    refine ⟨dom, fun h1 => by omega, fun h1 => by omega, fun h1 => ?_⟩
    obtain ⟨T₀, r, q2⟩ := (hQ x hd).q2 (by omega)
    rw [← hg] at q2
    obtain ⟨a, b⟩ := q3_start R h0 hU' q2 hxU hpar fun q hq j hj => q2.low q hq (Or.inl hc0) j hj
    exact ⟨T₀, Nat.le_succ_of_le q2.le, a, b,
      (H.same x hd.1 hg).1.trans hpar, hc⟩
  | birth hpar hp hpd hl =>
    refine ⟨dom, fun _ => ?_, fun h1 => by omega, fun h1 => by omega⟩
    have only : ∀ V ≤ U + 1, ∀ i, At R (gp R (rest (U + 1)) x) V i → i = x := by
      intro V hV i hi
      obtain ⟨g1, g2⟩ := gp_eq (B := rest V) (i := i) hi.2.symm
      rcases Nat.lt_or_ge U V with h1 | h1
      · obtain rfl : V = U + 1 := by omega
        by_contra hne
        obtain ⟨a, b⟩ := hN i hi hne
        obtain ⟨g3, g4⟩ := gp_eq (B := rest U) (i := i) b.symm
        have := hl i a g4.symm
        omega
      · obtain ⟨h, a, b, c, -⟩ := token_step R h0 hU hx
        have h2 := (hQ h a).dom V h1 i hi.1 (g2.symm.trans b.symm)
        have h3 := hl h a.1 b
        omega
    refine ⟨⟨x, fun V hV i hi _ => only V hV i hi⟩, Or.inr ?_,
      fun h1 => by rw [hpd] at h1; simp at h1⟩
    rintro i ⟨V, hV, hi⟩
    obtain rfl := only V hV i hi
    exact ⟨⟨i, .refl, .refl⟩, Or.inl .refl⟩
  | cap h hd hg hp hpd hn ho h2 =>
    refine ⟨dom, fun _ => ?_, fun h1 => by omega, fun h1 => by omega⟩
    have hhU : At R (gp R (rest (U + 1)) x) U h := ⟨hd.1, hg⟩
    by_cases h1 : (rc R (rest U) h).pass = 1
    · have q1 := (hQ h hd).q1 h1
      rw [hg] at q1
      exact q1_step R h0 hU q1 hhU hxA hN (Or.inr (Or.inl ⟨hpd, hn⟩))
    · have h3 := hps h hd
      have h4 := hle2 h hd
      obtain ⟨T₀, r, q2⟩ := (hQ h hd).q2 (by omega)
      rw [hg] at q2
      exact (no_cap R h0 hU q2 hhU hxA ho (h2 h1)).elim
  | back h hd hg hg' hph hp hpd hu hq hk =>
    refine ⟨dom, fun _ => ?_, fun h1 => by omega, fun h1 => by omega⟩
    have hgg : gp R (rest (U + 1)) x = gp R (rest U) h := hg'.trans hg.symm
    have hxU : At R (gp R (rest (U + 1)) x) U x := ⟨hu.1.2.1, hg'.symm⟩
    have q1 := (hQ h hd).q1 hph
    have hcl := hq.cl q1.clo
    rw [← hgg] at q1 hcl
    refine q1_step R h0 hU q1 ⟨hd.1, hgg.symm⟩ hxA hN (Or.inr (Or.inr ⟨hpd, hxU, hu, hcl,
      U + 1, le_rfl, hxA, _, hk, ?_⟩))
    have hb := bk_lead R (nb_lead R hu.1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb.1)]
    exact nb_le R h0 (Nat.le_succ U) hU hxU.1 (lead_nb R hd.1 hb)
  | walk h hd hg hs hg' hph hk q hm hc =>
    have hhU : At R (gp R (rest (U + 1)) x) U h := ⟨hd.1, hg.trans hg'.symm⟩
    have hxU : At R (gp R (rest (U + 1)) x) U x := ⟨hs, hg'.symm⟩
    have h3 := hps h hd
    have h4 := hle2 h hd
    have h5 : (rc R (rest U) h).pass = 2 := by omega
    obtain ⟨T₀, r, q2⟩ := (hQ h hd).q2 h5
    rw [hg.trans hg'.symm] at q2
    obtain ⟨w1, w2⟩ := q2_walk R h0 hU q2 hx hhU hxU hxA hk hm
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2, c3, c4⟩
    · exact ⟨dom, fun h1 => by omega, fun _ => ⟨T₀, r, w1 c2⟩, fun h1 => by omega⟩
    · refine ⟨dom, fun h1 => by omega, fun h1 => by omega, fun _ => ?_⟩
      obtain ⟨a, b⟩ := w2 c2 c3
      exact ⟨T₀, Nat.le_succ_of_le q2.le, a, b, c2, c4⟩

/-- The history at every rest round before pass 3. -/
theorem qh_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U →
    ∀ h, Hd R (rest U) h → Qh R U h
  | 0, _ => fun _ hh => qh_zero R h0 hh
  | _ + 1, hU => fun _ hh =>
    qh_step R h0 hU (qh_rest R h0 fun V hV => hU V (Nat.lt_succ_of_lt hV)) hh

/-- **One group stays one group**, when everybody is a settler. -/
theorem one_group (R : PhaseRun tkRule w k) (h0 : Start R) {G : ℕ ×ₗ ℕ} {T₀ U : ℕ} (hle : T₀ ≤ U)
    (hU : Pre R U) (h : ∀ i, At R G T₀ i) : ∀ i, At R G U i := by
  induction U, hle using Nat.le_induction with
  | base => exact h
  | succ U _ ih =>
    have ih := ih fun V hV => hU V (Nat.lt_succ_of_lt hV)
    have H := sp_unit R h0 hU
    intro i
    have hi := (H.mo i (ih i).1).1
    refine ⟨hi, ?_⟩
    by_cases hh : Hd R (rest (U + 1)) i
    · obtain ⟨x, a, b, c, d⟩ := token_step R h0 hU hh
      have e : (rc R (rest U) x).gl = (rc R (rest (U + 1)) i).gl := by
        rcases Nat.lt_or_ge (rc R (rest U) x).gl (rc R (rest (U + 1)) i).gl with h1 | h1
        · rcases d h1 with ⟨y, -, hy, -⟩ | ⟨-, -, j, -, -, -, -, hj⟩
          · have := (ih y).1
            unfold Se at this; unfold Zo at hy; omega
          · rw [(ih j).2, (ih x).2] at hj
            exact absurd hj (lt_irrefl _)
        · exact le_antisymm c h1
      rw [← (ih x).2]
      unfold gp
      rw [e, b]
    · exact (H.old i hi hh).2.1.trans (ih i).2

theorem ready_of_pass3 (R : PhaseRun tkRule w k) (h0 : Start R) (hn : 2 ≤ w.n) {U : ℕ}
    (hU : Pre R U) {i₀ : Fin k} (h : Hd R (rest U) i₀) (hp : (rc R (rest U) i₀).pass = 3) :
    Ready R U i₀ := by
  have _ := hn
  obtain ⟨T₀, q⟩ := (qh_rest R h0 hU i₀ h).q3 hp
  have hI := inv_rest R h0 hU
  have hT := tree_inv R h0 hU
  have hA := one_group R h0 q.le hU q.all
  have hse := fun i => (hA i).1
  have hone : ∀ i j, gp R (rest U) i = gp R (rest U) j := fun i j => (hA i).2.trans (hA j).2.symm
  have hroot : ∀ i, (rc R (rest U) i).par = 0 ↔ i = i₀ := by
    refine fun i => ⟨fun hi => q.rt i ?_, fun hi => hi ▸ q.par⟩
    rw [← (keep_le R h0 q.le hU (q.all i) (hA i)).1]; exact hi
  have hinj : Function.Injective (R.pos (rest U)) := fun i j hij =>
    hI.rest.inj i j (hse i) (hse j) hij
  have hbij : Function.Bijective (R.pos (rest U)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [R.hkn]⟩
  have hD : ∀ i, (rc R (rest U) i).par ≤ w.D := fun i =>
    (hI.bd i (hse i)).par.trans (w.G.degree_le _)
  have pnone : ∀ i, parOf w.D (R.lt (rest U) i) = none ↔ (rc R (rest U) i).par = 0 := by
    intro i
    have h1 := hD i
    unfold rc at h1 ⊢
    unfold parOf
    split
    · rename_i h2
      simp [h2.1]
    · rename_i h2
      simp only [true_iff]
      by_contra h3
      exact h2 ⟨h3, by omega⟩
  have psome : ∀ i (p : Fin w.D), parOf w.D (R.lt (rest U) i) = some p ↔
      (rc R (rest U) i).par = p.val + 1 := by
    intro i p
    have h1 := hD i
    unfold rc at h1 ⊢
    unfold parOf
    split
    · rename_i h2
      rw [Option.some.injEq, Fin.ext_iff]
      show _ - 1 = _ ↔ _
      omega
    · rename_i h2
      refine ⟨fun h => by simp at h, fun h3 => absurd ⟨by omega, ?_⟩ h2⟩
      have := p.isLt
      omega
  -- a parent port leads to the parent
  have hup : ∀ i, (rc R (rest U) i).par ≠ 0 → ∃ j, Up R (rest U) i j := fun i hi => by
    obtain ⟨j, a, -⟩ := hT.par i (hse i) hi
    exact ⟨j, a, hone j i⟩
  have hbk : ∀ i (p : Fin w.D), bk R (rest U) i (p.val + 1) =
      (w.G.rev (R.pos (rest U) i) p).val + 1 := by
    intro i p
    unfold bk
    rw [dite_eq_left (show p.val + 1 - 1 < w.D from p.isLt)]
    rfl
  refine ⟨hU, hse, fun i => ⟨fun hi => hd_eq hI hi h (hone i i₀), fun hi => hi ▸ h⟩,
    fun i => hone i i₀, hp, q.cur, hbij, ?_, fun i => (pnone i).trans (hroot i), fun i p => ?_⟩
  · obtain ⟨d, hd⟩ := hT.depth
    have hge : ∀ m i, d i = m → d i₀ ≤ d i := by
      intro m
      induction m with
      | zero =>
        intro i hi
        by_cases e : (rc R (rest U) i).par = 0
        · rw [(hroot i).mp e]
        · obtain ⟨j, hj⟩ := hup i e
          have := hd i j (hse i) hj
          omega
      | succ m ih =>
        intro i hi
        by_cases e : (rc R (rest U) i).par = 0
        · rw [(hroot i).mp e]
        · obtain ⟨j, hj⟩ := hup i e
          have := hd i j (hse i) hj
          have := ih j (by omega)
          omega
    refine ⟨fun i => d i - d i₀, fun i => ⟨?_, fun p hpi => ?_⟩⟩
    · rw [pnone]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [(hroot i).mp e]; exact Nat.sub_self _
      · by_contra e'
        obtain ⟨j, hj⟩ := hup i e'
        have h1 := hd i j (hse i) hj
        have h2 := hge _ j rfl
        dsimp only at e
        omega
    · rw [psome] at hpi
      obtain ⟨j, hj⟩ := hup i (by omega)
      have h1 := hd i j (hse i) hj
      have h2 := hge _ j rfl
      obtain ⟨-, l1, p', l2, l3⟩ := nb_lead R hj.1
      obtain rfl : p' = p := Fin.ext (by omega)
      refine ⟨by omega, j, l3.symm, ?_⟩
      show d i - d i₀ = d j - d i₀ + 1
      omega
  · have hmem : p ∈ kidsOf w.D (R.lt (rest U) i) ↔
        (rc R (rest U) i).kids.testBit p.val = true := by
      unfold kidsOf rc
      simp
    rw [hmem]
    constructor
    · intro hq
      obtain ⟨j, a, -, b⟩ := hT.kid i (hse i) p.val hq
      obtain ⟨-, l1, p', l2, l3⟩ := nb_lead R a
      obtain rfl : p' = p := Fin.ext (by omega)
      refine ⟨by omega, j, l3.symm, ?_⟩
      rw [psome, b (hone j i), hbk]
    · rintro ⟨h1, j, h2, h3⟩
      rw [psome] at h3
      have hl : Lead w (R.pos (rest U) i) (p.val + 1) (R.pos (rest U) j) :=
        ⟨Nat.succ_ne_zero _, h1, p, rfl, h2.symm⟩
      have hb := bk_lead R hl
      rw [hbk, ← h3] at hb
      have hu : Up R (rest U) j i := ⟨lead_nb R (hse i) hb, hone i j⟩
      have h4 := (hT.bit i₀ j i h (hse j) (hone j i₀) hu).resolve_right fun h5 => by
        have := h5.1
        omega
      rwa [lead_inj (bk_lead R hb) hl] at h4

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSReady
