module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

@[expose] public section

/-!
# Token-head rule, piece P3: pointers and zombie levels (I4)

Piece P3 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P3 | `pointers` | PROVED (own variant, not a statement of the papers) |
| own variant (rule of hub task #6919), piece P3 | `lvl_le` | PROVED (own variant, not a statement of the papers) |

Both come from one invariant `Chain`, carried slot by slot over a unit (`chain_probe`, `chain_slot56`,
`chain_slot78`, `chain_slot0`): a pointer leads to a settler or to a token under way, a grave is at
most the level of its node, and a zombie is at most as high as its node or a token at its node.
The rank of `pointers` is the last unit in which the token left the node.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## The invariant -/

/-- `z` is an agent without a home that carries a token. -/
def Cy (R : PhaseRun tkRule w k) (t : ℕ) (z : Fin k) : Prop :=
  (rc R t z).role ≤ 1 ∧ (rc R t z).tk = true

/-- **I4 inside a unit.**  Pointers lead to a settler or to a token under way; levels and graves are
at most the level of the node. -/
structure Chain (R : PhaseRun tkRule w k) (t : ℕ) (r : Fin k → ℕ) : Prop where
  zo : ∀ a, ¬ Se R t a → (rc R t a).role = 1 ∧
    ((∃ j, Se R t j ∧ R.pos t j = R.pos t a ∧ (rc R t a).lvl ≤ (rc R t j).gl) ∨
      ∃ z, Cy R t z ∧ R.pos t z = R.pos t a ∧ (rc R t a).lvl ≤ (rc R t z).tl)
  gr : ∀ j, Se R t j → (rc R t j).grave ≤ (rc R t j).gl
  nx : ∀ i, Se R t i → (rc R t i).head = false →
    (∃ j, Se R t j ∧ Lead w (R.pos t i) (rc R t i).nxt (R.pos t j) ∧ gp R t i ≤ gp R t j ∧
      (gp R t j = gp R t i → (rc R t j).head = false → r i < r j)) ∨
    ∃ z, Cy R t z ∧ Lead w (R.pos t i) (rc R t i).nxt (R.pos t z) ∧ gp R t i ≤ tg R t z

/-- The first component is monotone. -/
theorem lex_fst {a b c d : ℕ} (h : toLex (a, b) ≤ toLex (c, d)) : a ≤ c := by
  rcases Prod.Lex.le_iff.mp h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

/-- A larger group has at least the level. -/
theorem gl_mono {R : PhaseRun tkRule w k} {t t' : ℕ} {i j : Fin k} (h : gp R t i ≤ gp R t' j) :
    (rc R t i).gl ≤ (rc R t' j).gl := lex_fst h

/-- The arrival of a token keeps the grave below the level. -/
theorem receive_grave {deg : ℕ} {m : St} (l b : ℕ) (fw : Bool) (ps pin : ℕ)
    (h : m.grave ≤ m.gl) :
    (receive deg m l b fw ps pin).grave ≤ (receive deg m l b fw ps pin).gl := by
  unfold receive
  split
  · split <;> exact Nat.zero_le _
  · split
    · split <;> exact h
    · exact h

/-! ## The probe keeps the pointers -/

/-- The new pointer is the one that the rule computes. -/
theorem step_nxt (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hr : (rc R t i).role ≠ 3) :
    (rc R (t + 1) i).nxt = (co R t i).1.nxt := by
  rcases step_any R hr with ⟨e, -⟩ | ⟨e, h, -⟩
  · rw [e]
  · rw [h]

/-- Slot 1 keeps the pointers. -/
theorem slot1_nxt (me : Ag) : (slot1 me).1.nxt = me.2.nxt := by
  unfold slot1; split <;> rfl

/-- The start of slot 2 keeps the pointers. -/
theorem prep2_nxt (me : Ag) : (prep2 me).nxt = me.2.nxt := by
  unfold prep2; split <;> rfl

/-- A helper that goes home keeps its pointer. -/
theorem leave2_nxt (me : Ag) (m : St) : (leave2 me m).1.nxt = m.nxt := by
  unfold leave2; split <;> rfl

/-- Slot 2 keeps the pointer of an agent that is not a head at home. -/
theorem slot2_nxt (deg : ℕ) (me : Ag) (l : List Ag)
    (h : ∀ s, psi l = some s → home me = true → s.2.head = false) :
    (slot2 deg me l).1.nxt = me.2.nxt := by
  have h1 := leave2_nxt me (prep2 me)
  rw [prep2_nxt] at h1
  unfold slot2
  cases hp : psi l with
  | none => exact h1
  | some s =>
    dsimp only
    split
    · exact h1
    · rename_i hc
      split
      · split
        · rename_i hm
          have := h s hp hm
          exact absurd (by simp [probing, this]) hc
        · exact h1
      · split
        · exact prep2_nxt me
        · exact prep2_nxt me

/-- Slot 3 keeps the pointers. -/
theorem slot3_nxt (me : Ag) (l : List Ag) : (slot3 me l).1.nxt = me.2.nxt := by
  unfold slot3
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- Slot 4 keeps the pointer of an agent without a head. -/
theorem slot4_nxt (deg : ℕ) (me : Ag) (l : List Ag) (h : me.2.head = false) :
    (slot4 deg me l).1.nxt = me.2.nxt := by
  unfold slot4
  rw [ite_eq_right (by simp [probing, h])]
  split <;> rfl

/-- **The probe keeps the pointer of a settler without a token.** -/
theorem probe_nxt (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {i : Fin k}
    (hh : (rc R T i).head = false) : (rc R (T + 4) i).nxt = (rc R T i).nxt := by
  obtain ⟨p2, j2⟩ := run_slot1 R hI h9
  obtain ⟨p3, j3⟩ := run_slot2 R hI (by omega) p2 j2
  obtain ⟨p4, -⟩ := run_slot3 R hI (by omega) p3 j3
  have p1 := hI.pr
  have key : ∀ t, Pr R T t → (rc R t i).role ≠ 3 ∧ (ag R t i).2.clk = t := fun t p =>
    ⟨by rw [p.role]; exact hI.ne3 i, p.clk i⟩
  have e1 : (rc R (T + 1) i).nxt = (rc R T i).nxt := by
    obtain ⟨a, b⟩ := key T p1
    rw [step_nxt R a]
    have : co R T i = slot1 (ag R T i) := by simp [co, core, b, h9]
    rw [this]; exact slot1_nxt _
  have e2 : (rc R (T + 1 + 1) i).nxt = (rc R (T + 1) i).nxt := by
    obtain ⟨a, b⟩ := key _ p2
    rw [step_nxt R a]
    have h2 : (T + 1) % 9 = 2 := by omega
    have : co R (T + 1) i = slot2 (w.G.degree (R.pos (T + 1) i)) (ag R (T + 1) i)
        (al R (T + 1) i) := by simp [co, core, b, h2]
    rw [this]
    refine slot2_nxt _ _ _ fun s hs hm => ?_
    obtain ⟨j, hj, rfl, hjo⟩ := psi_some R hs
    have hio := (home_ag R).mp hm
    have back : ∀ x, Ho R (T + 1) x → Se R T x ∧ R.pos (T + 1) x = R.pos T x := by
      intro x hx
      refine ⟨by have := hx.1; unfold Se at this ⊢; rwa [p2.role] at this, ?_⟩
      have h1 : (rc R (T + 1) x).role = 2 := hx.1
      rcases j2 x with h | h | h
      · omega
      · exact h.2.2
      · rw [hx.2] at h; simp at h
    have hij : j = i := hI.rest.inj j i (back j hjo).1 (back i hio).1
      (by rw [← (back j hjo).2, ← (back i hio).2, hj])
    rw [hij]
    exact (p2.head i).trans hh
  have e3 : (rc R (T + 1 + 1 + 1) i).nxt = (rc R (T + 1 + 1) i).nxt := by
    obtain ⟨a, b⟩ := key _ p3
    rw [step_nxt R a]
    have h2 : (T + 1 + 1) % 9 = 3 := by omega
    have : co R (T + 1 + 1) i = slot3 (ag R (T + 1 + 1) i) (al R (T + 1 + 1) i) := by
      simp [co, core, b, h2]
    rw [this]; exact slot3_nxt _ _
  have e4 : (rc R (T + 1 + 1 + 1 + 1) i).nxt = (rc R (T + 1 + 1 + 1) i).nxt := by
    obtain ⟨a, b⟩ := key _ p4
    rw [step_nxt R a]
    have h2 : (T + 1 + 1 + 1) % 9 = 4 := by omega
    have : co R (T + 1 + 1 + 1) i = slot4 (w.G.degree (R.pos (T + 1 + 1 + 1) i))
        (ag R (T + 1 + 1 + 1) i) (al R (T + 1 + 1 + 1) i) := by simp [co, core, b, h2]
    rw [this]; exact slot4_nxt _ _ _ ((p4.head i).trans hh)
  exact e4.trans (e3.trans (e2.trans e1))

/-- **Slots 1 to 4** keep the invariant. -/
theorem chain_probe (R : PhaseRun tkRule w k) {T : ℕ} {r : Fin k → ℕ} (hI : Inv R T)
    (h9 : T % 9 = 1) (hQ : Chain R T r) : Chain R (T + 4) r := by
  obtain ⟨-, p⟩ := run_probe R hI h9
  have hrole : ∀ i, (rc R (T + 4) i).role = (rc R T i).role := fun i =>
    fr_get (p i).2 St.role fun _ => rfl
  have hgl : ∀ i, (rc R (T + 4) i).gl = (rc R T i).gl := fun i => fr_get (p i).2 St.gl fun _ => rfl
  have hgb : ∀ i, (rc R (T + 4) i).gb = (rc R T i).gb := fun i => fr_get (p i).2 St.gb fun _ => rfl
  have hhd : ∀ i, (rc R (T + 4) i).head = (rc R T i).head := fun i =>
    fr_get (p i).2 St.head fun _ => rfl
  have hlv : ∀ i, (rc R (T + 4) i).lvl = (rc R T i).lvl := fun i =>
    fr_get (p i).2 St.lvl fun _ => rfl
  have hgv : ∀ i, (rc R (T + 4) i).grave = (rc R T i).grave := fun i =>
    fr_get (p i).2 St.grave fun _ => rfl
  have hse : ∀ i, Se R (T + 4) i ↔ Se R T i := fun i => by unfold Se; rw [hrole]
  have hgp : ∀ i, gp R (T + 4) i = gp R T i := fun i => by unfold gp; rw [hgl, hgb]
  have hcy : ∀ z, ¬ Cy R T z := fun z hz => by
    have := hz.2; rw [(hI.rest.calm z).2.1] at this; simp at this
  refine ⟨fun a ha => ?_, fun j hj => ?_, fun i hi hh => ?_⟩
  · rw [hse] at ha
    obtain ⟨h1, ⟨j, hj, hp, hl⟩ | ⟨z, hz, -⟩⟩ := hQ.zo a ha
    · exact ⟨(hrole a).trans h1, Or.inl ⟨j, (hse j).mpr hj, by rw [(p j).1, (p a).1, hp],
        by rw [hlv, hgl]; exact hl⟩⟩
    · exact absurd hz (hcy z)
  · rw [hgv, hgl]; exact hQ.gr j ((hse j).mp hj)
  · rw [hhd] at hh
    rcases hQ.nx i ((hse i).mp hi) hh with ⟨j, hj, hl, h1, h2⟩ | ⟨z, hz, -⟩
    · refine Or.inl ⟨j, (hse j).mpr hj, ?_, ?_, ?_⟩
      · rw [probe_nxt R hI h9 hh, (p i).1, (p j).1]; exact hl
      · rw [hgp, hgp]; exact h1
      · rw [hgp, hgp, hhd]; exact h2
    · exact absurd hz (hcy z)

/-! ## Slots 5 and 6 -/

/-- A settler at home in slot 6 keeps its record, or it holds a token afterwards. -/
theorem slot6_home_rec (R : PhaseRun tkRule w k) {t : ℕ} (hc : ∀ i, (rc R t i).clk = t)
    (h9 : t % 9 = 6) {i : Fin k} (hi : Ho R t i) (hg : (rc R t i).grave ≤ (rc R t i).gl) :
    (rc R (t + 1) i).grave ≤ (rc R (t + 1) i).gl ∧
      (rc R (t + 1) i = tick (rc R t i) ∨ (rc R (t + 1) i).head = true) := by
  obtain ⟨-, ⟨-, e⟩ | ⟨b, -, -, -, -, -, e⟩⟩ := slot6_home R hc h9 hi
  · rw [e]; exact ⟨hg, Or.inl rfl⟩
  · rw [e]
    refine ⟨receive_grave _ _ _ _ _ hg, ?_⟩
    rcases receive_spec (w.G.degree (R.pos t i)) (tick (rc R t i)) (rc R t b).tl (rc R t b).tb
      (rc R t b).tf (rc R t b).tp (rc R t b).entry with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h

/-- **Slots 5 and 6** keep the invariant; the nodes that a token leaves get the rank `U + 1`. -/
theorem chain_slot56 (R : PhaseRun tkRule w k) {t U : ℕ} {r : Fin k → ℕ} (hI : Inv R t)
    (h9 : t % 9 = 5) (hp : ∀ i, Hd R t i → (rc R t i).pass ≤ 2) (hr : ∀ i, r i ≤ U)
    (hQ : Chain R t r) :
    Chain R (t + 1 + 1) fun i => if (rc R t i).head = true then U + 1 else r i := by
  have hG := run_slot5 R hI h9 hp
  have h6 : (t + 1) % 9 = 6 := by omega
  obtain ⟨-, mono⟩ := run_slot6 R hG h6 hI.rest.role
  have hcy : ∀ z, ¬ Cy R t z := fun z hz => by
    have := hz.2; rw [(hI.rest.calm z).2.1] at this; simp at this
  have hse1 : ∀ {i}, Se R t i → Se R (t + 1) i := fun {i} h => by
    unfold Se; rw [hG.role]; exact h
  have hzo1 : ∀ {i}, Zo R t i → (rc R (t + 1) i).role ≤ 1 := fun {i} h => by
    rw [hG.role]; exact le_of_eq h
  have hback : ∀ {i}, Se R (t + 1 + 1) i → Se R t i := fun {i} h => by
    rcases hI.rest.role i with h' | h'
    · exact h'
    · have e := (slot6_zo R hG.clk h6 (hzo1 h')).1
      have h1 := hzo1 h'
      unfold Se at h; rw [e] at h
      have h : (rc R (t + 1) i).role = 2 := h
      omega
  refine ⟨fun a ha => ?_, fun j hj => ?_, fun i hi hh => ?_⟩
  · have hz : Zo R t a := (hI.rest.role a).resolve_left fun h => ha (mono a h).1
    have hs : ¬ Se R t a := by unfold Zo at hz; unfold Se; omega
    obtain ⟨e1, e2⟩ := slot6_zo R hG.clk h6 (hzo1 hz)
    refine ⟨by rw [e1]; exact (hG.role a).trans hz, ?_⟩
    rcases (hQ.zo a hs).2 with ⟨j, hj, hpj, hl⟩ | ⟨z, hz, -⟩
    swap
    · exact absurd hz (hcy z)
    rcases slot5_node R hI h9 hj with ⟨h, -⟩ | ⟨p, fw, u, -, -, -, ⟨z, hz1, hz2, -, -, h⟩ | ⟨h, -⟩⟩
    · obtain ⟨f1, f2⟩ := h a hpj.symm
      refine Or.inl ⟨j, (mono j hj).1, by rw [(mono j hj).2.1, e2, f2, hpj], ?_⟩
      rw [e1, f1]
      exact hl.trans (gl_mono (mono j hj).2.2)
    · obtain ⟨e, f1, f2, -⟩ := h a hz hpj.symm
      obtain ⟨e', g1, g2, -⟩ := h z hz1 hz2
      obtain ⟨k1, k2⟩ := slot6_zo R hG.clk h6 (hzo1 hz1)
      rw [ite_eq_left rfl] at g1
      refine Or.inr ⟨z, ⟨?_, ?_⟩, by rw [k2, e2, f2, g2], ?_⟩
      · rw [k1]; exact hzo1 hz1
      · rw [k1, g1]; rfl
      · have l1 : (rc R (t + 1 + 1) a).lvl = (rc R t a).lvl := by
          rw [e1, f1]; split <;> rfl
        have l2 : (rc R (t + 1 + 1) z).tl = (rc R t j).gl := by rw [k1, g1]; rfl
        rw [l1, l2]; exact hl
    · exact absurd hpj.symm (h a hz)
  · have hj := hback hj
    have hg := hQ.gr j hj
    have haw := (hI.rest.calm j).2.2.1
    rcases slot5_node R hI h9 hj with ⟨h, -⟩ | ⟨p, fw, u, -, -, -, ⟨z, -, -, h, -⟩ | ⟨-, e, h, -⟩⟩
    · have e := (h j rfl).1
      exact (slot6_home_rec R hG.clk h6 ⟨hse1 hj, by rw [e]; exact haw⟩ (by rw [e]; exact hg)).1
    · exact (slot6_home_rec R hG.clk h6 ⟨hse1 hj, by rw [h]; exact haw⟩ (by rw [h]; exact hg)).1
    · have hg1 : (rc R (t + 1) j).grave ≤ (rc R (t + 1) j).gl := by rw [h]; exact hg
      obtain ⟨-, ⟨-, e, e1⟩ | ⟨x, -, -, e, e1⟩⟩ := slot6_visitor R hG h6 hj (by rw [h])
      · rw [e1]; exact hg1
      · rw [e1]
        show (if _ then _ else _) ≤ (rc R (t + 1) j).gl
        split
        · exact le_rfl
        · exact hg1
  · have hi := hback hi
    have hg := hQ.gr i hi
    have haw := (hI.rest.calm i).2.2.1
    have hpi := (mono i hi).2.1
    rcases slot5_node R hI h9 hi with ⟨h, -⟩ |
      ⟨p, fw, u, hd, -, hu, ⟨z, hz1, hz2, h, -, hz⟩ | ⟨-, e, h, hpu, -⟩⟩
    · -- the token does not move: the node had none
      have e := (h i rfl).1
      have e2 := ((slot6_home_rec R hG.clk h6 ⟨hse1 hi, by rw [e]; exact haw⟩
        (by rw [e]; exact hg)).2).resolve_right (by rw [hh]; simp)
      rw [e] at e2
      have hh0 : (rc R t i).head = false := by rw [e2] at hh; exact hh
      have hgi : gp R (t + 1 + 1) i = gp R t i := by unfold gp; rw [e2]; rfl
      have hni : (rc R (t + 1 + 1) i).nxt = (rc R t i).nxt := by rw [e2]; rfl
      rcases hQ.nx i hi hh0 with ⟨j, hj, hl, h1, h2⟩ | ⟨z, hz, -⟩
      · obtain ⟨m1, m2, m3⟩ := mono j hj
        refine Or.inl ⟨j, m1, by rw [hni, hpi, m2]; exact hl, by rw [hgi]; exact h1.trans m3,
          fun h3 _ => ?_⟩
        rw [hgi] at h3
        have h4 : gp R t j = gp R t i := le_antisymm (h3 ▸ m3) h1
        rw [ite_eq_right (by rw [hh0]; simp)]
        by_cases hjh : (rc R t j).head = true
        · rw [ite_eq_left hjh]; exact Nat.lt_succ_of_le (hr i)
        · rw [ite_eq_right hjh]
          exact h2 h4 (by simpa using hjh)
      · exact absurd hz (hcy z)
    · -- the zombies took the token
      have e2 := ((slot6_home_rec R hG.clk h6 ⟨hse1 hi, by rw [h]; exact haw⟩
        (by rw [h]; exact hg)).2).resolve_right (by rw [hh]; simp)
      rw [h] at e2
      obtain ⟨e', g1, g2, -⟩ := hz z hz1 hz2
      rw [ite_eq_left rfl] at g1
      obtain ⟨k1, k2⟩ := slot6_zo R hG.clk h6 (hzo1 hz1)
      have hrz : (rc R (t + 1 + 1) z).role ≤ 1 := by rw [k1]; exact hzo1 hz1
      refine Or.inr ⟨z, ⟨hrz, by rw [k1, g1]; rfl⟩, ?_, ?_⟩
      · rw [hpi, k2, g2, e2]; exact hu
      · rw [tg_zo R hrz]
        unfold gp
        rw [k1, g1, e2]
        exact le_rfl
    · -- the settler carried the token
      obtain ⟨-, ⟨-, e', e1⟩ | ⟨j, hj, hpj, e', e1⟩⟩ := slot6_visitor R hG h6 hi (by rw [h])
      · rw [e1, h] at hh
        have hh : (rc R t i).head = false := hh
        rw [hd] at hh; simp at hh
      · have hjT := hG.ho hj
        have hgi : gp R (t + 1 + 1) i = toLex ((rc R (t + 1) i).tl, (rc R (t + 1) i).tb) := by
          unfold gp; rw [e1, h]; rfl
        have hpj2 : R.pos (t + 1 + 1) j = u := by
          rw [(mono j hjT.1).2.1, ← hjT.2, hpj, hpu]
        have hni : (rc R (t + 1 + 1) i).nxt = p := by rw [e1, h]
        obtain ⟨-, ⟨hno, -⟩ | ⟨b, -, -, -, -, hmax, eb⟩⟩ := slot6_home R hG.clk h6 hj
        · exact absurd hpj.symm (hno i (hse1 hi) (by rw [h]) (by rw [h]; rfl))
        · have hib := hmax i (hse1 hi) (by rw [h]) (by rw [h]; rfl) hpj.symm
          rw [← hgi] at hib
          have hs := receive_spec (w.G.degree (R.pos (t + 1) j)) (tick (rc R (t + 1) j))
            (rc R (t + 1) b).tl (rc R (t + 1) b).tb (rc R (t + 1) b).tf (rc R (t + 1) b).tp
            (rc R (t + 1) b).entry
          rw [← eb] at hs
          refine Or.inl ⟨j, (mono j hjT.1).1, by rw [hni, hpi, hpj2]; exact hu, ?_⟩
          rcases hs with ⟨s1, s2⟩ | ⟨s1, -, s3, -⟩
          · have hlt : gp R (t + 1 + 1) i < gp R (t + 1 + 1) j := by
              refine lt_of_le_of_lt hib ?_
              unfold gp; rw [s1]; exact s2
            exact ⟨hlt.le, fun h3 => absurd h3 hlt.ne'⟩
          · exact ⟨hib.trans s3, fun _ h4 => by rw [s1] at h4; simp at h4⟩

/-! ## Slots 7 and 8 -/

/-- An agent without a home in slots 7 and 8: nothing happens, or it follows the pointer of a settler
without a token, at a node without a carried token. -/
theorem slot78_zombie (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a : Fin k} (ha : (rc R t a).role ≤ 1) :
    (rc R (t + 1) a = tick (rc R t a) ∧ R.pos (t + 1) a = R.pos t a) ∨
    ∃ j v p, Se R t j ∧ R.pos t j = R.pos t a ∧ (rc R t j).head = false ∧
      (∀ z, Cy R t z → R.pos t z ≠ R.pos t a) ∧ v ≤ max (rc R t a).lvl (rc R t j).grave ∧
      (p = 0 ∨ p = (rc R t j).nxt) ∧ co R t a = ({ tick (rc R t a) with lvl := v }, p) := by
  have h3 : (rc R t a).role ≠ 3 := by omega
  have hc : co R t a = slot78 (ag R t a) (al R t a) := by
    have : (ag R t a).2.clk % 9 = 7 ∨ (ag R t a).2.clk % 9 = 8 := by
      show (rc R t a).clk % 9 = 7 ∨ (rc R t a).clk % 9 = 8
      rw [hM.clk]; exact h9
    rcases this with this | this <;> simp [co, core, this]
  unfold slot78 at hc
  rw [ite_eq_right (by rw [isS_ag]; unfold Se; omega)] at hc
  cases hps : psi (al R t a) with
  | none => rw [hps] at hc; exact Or.inl (step_stay R h3 hc)
  | some s =>
    obtain ⟨j, hj, rfl, hh⟩ := psi_some R hps
    rw [hps] at hc
    dsimp only at hc
    by_cases hb : (ag R t j).2.head = true ∨
        ((al R t a).filter isZ).any (fun a => a.2.tk) = true
    · rw [ite_eq_left hb] at hc; exact Or.inl (step_stay R h3 hc)
    · rw [ite_eq_right hb] at hc
      rw [not_or] at hb
      refine Or.inr ⟨j, _, _, hh.1, hj, by simpa [ag] using hb.1, fun z hz hp => hb.2 ?_, ?_, ?_, hc⟩
      · exact List.any_eq_true.mpr ⟨ag R t z, List.mem_filter.mpr
          ⟨(mem_al R).mpr ⟨z, hp, rfl⟩, (isZ_ag R).mpr hz.1⟩, hz.2⟩
      · unfold lvl78
        split
        · exact le_rfl
        · exact le_max_left _ _
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl

/-- **Slots 7 and 8** keep the invariant. -/
theorem chain_slot78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} {r : Fin k → ℕ}
    (hM : Mid R t aw) (h9 : t % 9 = 7 ∨ t % 9 = 8) (hQ : Chain R t r) : Chain R (t + 1) r := by
  obtain ⟨-, mono⟩ := run_slot78 R hM h9
  have hrec : ∀ i, Se R t i → ∃ g, g ≤ (rc R t i).grave ∧ rc R (t + 1) i =
      { tick (rc R t i) with away := false, grave := g } := by
    intro i hi
    have hc : co R t i = slot78 (ag R t i) (al R t i) := by
      have : (ag R t i).2.clk % 9 = 7 ∨ (ag R t i).2.clk % 9 = 8 := by
        show (rc R t i).clk % 9 = 7 ∨ (rc R t i).clk % 9 = 8
        rw [hM.clk]; exact h9
      rcases this with this | this <;> simp [co, core, this]
    unfold slot78 at hc
    rw [ite_eq_left ((isS_ag R).mpr hi), settle78_eq (hM.se i hi).2.1] at hc
    refine ⟨_, ?_, (step_stay R (by unfold Se at hi; omega) hc).1⟩
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have hle : ∀ i, ¬ Se R t i → (rc R t i).role ≤ 1 := fun i h => by
    have := hM.role i; unfold Se at h; omega
  have hcy : ∀ z, Cy R t z → Cy R (t + 1) z ∧ R.pos (t + 1) z = R.pos t z ∧
      (rc R (t + 1) z).tl = (rc R t z).tl ∧ tg R (t + 1) z = tg R t z := by
    intro z hz
    rcases slot78_zombie R hM h9 hz.1 with ⟨e1, e2⟩ | ⟨j, v, p, -, -, -, h, -⟩
    · have h1 : (rc R (t + 1) z).role ≤ 1 := by rw [e1]; exact hz.1
      refine ⟨⟨h1, by rw [e1]; exact hz.2⟩, e2, by rw [e1]; rfl, ?_⟩
      rw [tg_zo R h1, tg_zo R hz.1, e1]; rfl
    · exact absurd rfl (h z hz)
  have hback : ∀ i, Se R (t + 1) i → Se R t i := by
    intro i hi
    by_contra hn
    have h1 := hle i hn
    have h2 : (rc R (t + 1) i).role = (rc R t i).role := by
      rcases slot78_zombie R hM h9 h1 with ⟨e1, -⟩ | ⟨j, v, p, -, -, -, -, -, -, hc⟩
      · rw [e1]; rfl
      · rcases step_any R (i := i) (t := t) (by omega) with ⟨e, -⟩ | ⟨e, h, -⟩
        · rw [e, hc]; rfl
        · rw [h, hc]; rfl
    unfold Se at hi; omega
  refine ⟨fun a ha => ?_, fun j hj => ?_, fun i hi hh => ?_⟩
  · have hs : ¬ Se R t a := fun h => ha (mono a h).1
    obtain ⟨h1, h2⟩ := hQ.zo a hs
    have h3 : (rc R t a).role ≠ 3 := by omega
    rcases slot78_zombie R hM h9 (hle a hs) with ⟨e1, e2⟩ | ⟨j, v, p, hj, hpj, hhj, hno, hv, hp, hc⟩
    · refine ⟨by rw [e1]; exact h1, ?_⟩
      have el : (rc R (t + 1) a).lvl = (rc R t a).lvl := by rw [e1]; rfl
      rw [el, e2]
      rcases h2 with ⟨j, hj, hpj, hl⟩ | ⟨z, hz, hpz, hl⟩
      · obtain ⟨m1, m2, m3⟩ := mono j hj
        exact Or.inl ⟨j, m1, m2.trans hpj, hl.trans (gl_mono m3.ge)⟩
      · obtain ⟨m1, m2, m3, -⟩ := hcy z hz
        exact Or.inr ⟨z, m1, m2.trans hpz, by rw [m3]; exact hl⟩
    · have hl : (rc R t a).lvl ≤ (rc R t j).gl := by
        rcases h2 with ⟨j', hj', hpj', hl⟩ | ⟨z, hz, hpz, -⟩
        · rw [hM.inj j j' hj hj' (hpj.trans hpj'.symm)]; exact hl
        · exact absurd hpz (hno z hz)
      have hv : v ≤ (rc R t j).gl := hv.trans (max_le hl (hQ.gr j hj))
      have stay : p = 0 → (rc R (t + 1) a).role = 1 ∧
          ((∃ j, Se R (t + 1) j ∧ R.pos (t + 1) j = R.pos (t + 1) a ∧
              (rc R (t + 1) a).lvl ≤ (rc R (t + 1) j).gl) ∨
            ∃ z, Cy R (t + 1) z ∧ R.pos (t + 1) z = R.pos (t + 1) a ∧
              (rc R (t + 1) a).lvl ≤ (rc R (t + 1) z).tl) := by
        rintro rfl
        obtain ⟨e1, e2⟩ := step_stay R h3 hc
        obtain ⟨m1, m2, m3⟩ := mono j hj
        rw [e1, e2]
        exact ⟨h1, Or.inl ⟨j, m1, m2.trans hpj, hv.trans (gl_mono m3.ge)⟩⟩
      rcases hp with hp | rfl
      · exact stay hp
      · rcases hQ.nx j hj hhj with ⟨x, hx, hle, hg, -⟩ | ⟨z, hz, hle, hg⟩
        · rw [hpj] at hle
          obtain ⟨e, e1, e2, -⟩ := step_go R h3 hc hle
          obtain ⟨m1, m2, m3⟩ := mono x hx
          rw [e1, e2]
          exact ⟨h1, Or.inl ⟨x, m1, m2, hv.trans ((gl_mono hg).trans (gl_mono m3.ge))⟩⟩
        · rw [hpj] at hle
          obtain ⟨e, e1, e2, -⟩ := step_go R h3 hc hle
          obtain ⟨m1, m2, m3, -⟩ := hcy z hz
          rw [tg_zo R hz.1] at hg
          rw [e1, e2]
          exact ⟨h1, Or.inr ⟨z, m1, m2, by rw [m3]; exact hv.trans (lex_fst hg)⟩⟩
  · have hj := hback j hj
    obtain ⟨g, hg, e⟩ := hrec j hj
    rw [e]; exact hg.trans (hQ.gr j hj)
  · have hi := hback i hi
    obtain ⟨g, -, e⟩ := hrec i hi
    obtain ⟨-, m2, m3⟩ := mono i hi
    have hn : (rc R (t + 1) i).nxt = (rc R t i).nxt := by rw [e]; rfl
    have hh : (rc R t i).head = false := by rw [e] at hh; exact hh
    rw [hn, m2, m3]
    rcases hQ.nx i hi hh with ⟨j, hj, hl, h1, h2⟩ | ⟨z, hz, hl, h1⟩
    · obtain ⟨n1, n2, n3⟩ := mono j hj
      refine Or.inl ⟨j, n1, by rw [n2]; exact hl, by rw [n3]; exact h1, fun h3 h4 => ?_⟩
      obtain ⟨g', -, e'⟩ := hrec j hj
      rw [n3] at h3
      exact h2 h3 (by rw [e'] at h4; exact h4)
    · obtain ⟨n1, n2, -, n3⟩ := hcy z hz
      exact Or.inr ⟨z, n1, by rw [n2]; exact hl, by rw [n3]; exact h1⟩

/-! ## Slot 0 -/

/-- The settler of a node in slot 0: without a token it keeps its record; every arriving token is at
most its group, and smaller when the node has no token afterwards. -/
theorem owner0_more (R : PhaseRun tkRule w k) {t : ℕ} (i : Fin k)
    (hg : ∀ j, Se R t j → (rc R t j).grave ≤ (rc R t j).gl) {o : Fin k} {m : St}
    (h : owner0 (w.G.degree (R.pos t i)) (al R t i) = some (R.lab o, m)) :
    (m.head = false → Se R t o ∧ m = rc R t o) ∧
    (∀ x, R.pos t x = R.pos t i → Cy R t x → tg R t x ≤ toLex (m.gl, m.gb) ∧
      (m.head = false → tg R t x < toLex (m.gl, m.gb))) ∧
    m.grave ≤ m.gl ∧ ((∀ x, (rc R t x).role = 0 ∧ (rc R t x).tk = false) → 1 ≤ m.gl) := by
  unfold owner0 at h
  cases hps : psi (al R t i) with
  | some s =>
    obtain ⟨j, hj, rfl, hh⟩ := psi_some R hps
    have hs0 : (∀ x, (rc R t x).role = 0 ∧ (rc R t x).tk = false) → 1 ≤ m.gl := fun h0 => by
      have h1 : (rc R t j).role = 2 := hh.1
      have := (h0 j).1
      omega
    rw [hps] at h
    rcases best0_spec R t i with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, hbm⟩
    · rw [hb0] at h
      have h := Option.some.inj h
      obtain rfl : j = o := R.hlab (congrArg Prod.fst h)
      obtain rfl : rc R t j = m := congrArg Prod.snd h
      refine ⟨fun _ => ⟨hh.1, rfl⟩, fun x hx hc => ?_, hg j hh.1, hs0⟩
      have := hc.2
      rw [hno x hx hc.1] at this; simp at this
    · rw [hb0] at h
      have h := Option.some.inj h
      obtain rfl : j = o := R.hlab (congrArg Prod.fst h)
      have hm : receive (w.G.degree (R.pos t i)) (rc R t j) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry = m := congrArg Prod.snd h
      have hsp := receive_spec (w.G.degree (R.pos t i)) (rc R t j) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry
      have hgv := receive_grave (deg := w.G.degree (R.pos t i)) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry (hg j hh.1)
      rw [hm] at hsp hgv
      rw [← tg_zo R hbr] at hsp
      refine ⟨fun h0 => ?_, fun x hx hc => ?_, hgv, hs0⟩
      · rcases hsp with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ⟨hh.1, h1⟩
        · rw [h0] at h1; simp at h1
      · have hxb := hbm x hx hc.1 hc.2
        rcases hsp with ⟨h1, h2⟩ | ⟨h1, -, h2, -⟩
        · rw [← h1] at h2
          exact ⟨(lt_of_le_of_lt hxb h2).le, fun _ => lt_of_le_of_lt hxb h2⟩
        · exact ⟨hxb.trans h2, fun h0 => by rw [h0] at h1; simp at h1⟩
  | none =>
    rw [hps] at h
    dsimp only at h
    split at h
    · simp at h
    · rename_i z _
      have h := Option.some.inj h
      have hm : fresh0 (best0 (al R t i)) z.1 = m := congrArg Prod.snd h
      rcases best0_spec R t i with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, hbm⟩
      · rw [hb0] at hm
        subst hm
        refine ⟨fun h0 => absurd h0 (by simp [fresh0, capture]), fun x hx hc => ?_,
          Nat.zero_le _, fun _ => le_rfl⟩
        have := hc.2
        rw [hno x hx hc.1] at this; simp at this
      · rw [hb0] at hm
        subst hm
        refine ⟨fun h0 => absurd h0 (by simp [fresh0, capture]), fun x hx hc => ⟨?_, fun h0 =>
          absurd h0 (by simp [fresh0, capture])⟩, Nat.zero_le _, fun h0 => ?_⟩
        · have := hbm x hx hc.1 hc.2
          rw [tg_zo R hbr] at this
          exact this
        · rw [(h0 b).2] at hbt; simp at hbt

/-- The level-up and the end of a pass keep the grave below the level. -/
theorem resolve_grave (deg : ℕ) (z : Option Ag) {m : St} (h : m.grave ≤ m.gl) :
    (endpass deg (levelup z m)).grave ≤ (endpass deg (levelup z m)).gl := by
  have h1 : (levelup z m).grave ≤ (levelup z m).gl := by
    cases z with
    | none => exact h
    | some a => exact Nat.zero_le _
  unfold endpass
  split
  · split <;> exact h1
  · exact h1

/-- **Slot 0** keeps the invariant. -/
theorem chain_slot0 (R : PhaseRun tkRule w k) {t : ℕ} {r : Fin k → ℕ} (hM : Mid R t True)
    (h9 : t % 9 = 0) (hQ : Chain R t r ∨ ∀ x, (rc R t x).role = 0 ∧ (rc R t x).tk = false) :
    Chain R (t + 1) r := by
  obtain ⟨-, mono⟩ := run_slot0 R hM h9
  have hpos : ∀ a, R.pos (t + 1) a = R.pos t a := by
    intro a
    refine (step_stay R (m := slot0 (w.G.degree (R.pos t a)) (ag R t a) (al R t a))
      (by have := hM.role a; omega) ?_).2
    have : (ag R t a).2.clk % 9 = 0 := by show (rc R t a).clk % 9 = 0; rw [hM.clk]; exact h9
    simp [co, core, this]
  have hgr : ∀ j, Se R t j → (rc R t j).grave ≤ (rc R t j).gl := fun j hj => by
    rcases hQ with hQ | h0
    · exact hQ.gr j hj
    · have := (h0 j).1; unfold Se at hj; omega
  -- the settler of the node of `i`
  have node : ∀ i, ∃ (o : Fin k) (m : St), R.pos t o = R.pos t i ∧ Se R (t + 1) o ∧
      (rc R (t + 1) o).head = m.head ∧ toLex (m.gl, m.gb) ≤ gp R (t + 1) o ∧
      (rc R (t + 1) o).grave ≤ (rc R (t + 1) o).gl ∧
      (m.head = false → Se R t o ∧ (rc R t o).head = false ∧
        gp R (t + 1) o = gp R t o ∧ (rc R (t + 1) o).nxt = (rc R t o).nxt) ∧
      (∀ x, R.pos t x = R.pos t i → Cy R t x → tg R t x ≤ toLex (m.gl, m.gb) ∧
        (m.head = false → tg R t x < toLex (m.gl, m.gb))) ∧
      ∀ a, R.pos t a = R.pos t i → a ≠ o → (rc R (t + 1) a).role = 1 ∧
        (rc R (t + 1) a).lvl ≤ m.gl := by
    intro i
    obtain ⟨o, m, h1, h2, h3, h4, e1, h5⟩ := slot0_node R hM h9 i
    obtain ⟨q1, q2, q3, q4⟩ := owner0_more R i hgr h1
    obtain ⟨-, -, -, r4, r5, r6, -⟩ :=
      resolve_spec (z := mate0 (al R t i) (R.lab o, m)) (fun h => mate0_head h)
        h4.dn h4.frz h4.xp h4.pass h4.bd
    have r7 := resolve_grave (w.G.degree (R.pos t i)) (mate0 (al R t i) (R.lab o, m)) q3
    refine ⟨o, m, h2, by unfold Se; rw [e1], by rw [e1]; exact r4, ?_, by rw [e1]; exact r7,
      fun hh => ?_, q2, fun a ha hne => ?_⟩
    · unfold gp; rw [e1]
      show toLex (m.gl, m.gb) ≤ toLex (_, _)
      rw [r5]
      rcases Nat.eq_or_lt_of_le r6 with h | h
      · rw [← h]
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
    · obtain ⟨s1, s2⟩ := q1 hh
      have hmate : mate0 (al R t i) (R.lab o, m) = none := by
        by_contra hne
        have : m.head = true := mate0_head hne
        rw [hh] at this; simp at this
      have hend : endpass (w.G.degree (R.pos t i)) (levelup none m) = m := by
        show endpass _ m = m
        unfold endpass
        rw [ite_eq_right (by rw [hh]; simp)]
      rw [hmate, hend] at e1
      refine ⟨s1, by rw [← s2]; exact hh, ?_, ?_⟩
      · unfold gp; rw [e1, ← s2]
      · rw [e1, ← s2]
    · obtain ⟨hra, e⟩ := h5 a ha hne
      rw [e]
      refine ⟨rfl, ?_⟩
      show (if _ then 0 else lev0 (al R t i) (ag R t a)) ≤ m.gl
      split
      · exact Nat.zero_le _
      have hel : el (ag R t a) ≤ m.gl := by
        unfold el
        rcases hQ with hQ | h0
        · have hns : ¬ Se R t a := by unfold Se; omega
          obtain ⟨z1, z2⟩ := hQ.zo a hns
          rw [ite_eq_right (show ¬ (ag R t a).2.role = 0 by
            show ¬ (rc R t a).role = 0; omega)]
          rcases z2 with ⟨j, hj, hpj, hl⟩ | ⟨z, hz, hpz, hl⟩
          · obtain rfl := h3 j (hpj.trans ha) hj
            rcases h4.old with ⟨-, hold⟩ | ⟨hold, -⟩
            · exact hl.trans (lex_fst hold)
            · unfold Se at hj; omega
          · have := (q2 z (hpz.trans ha) hz).1
            rw [tg_zo R hz.1] at this
            exact hl.trans (lex_fst this)
        · rw [ite_eq_left (show (ag R t a).2.role = 0 from (h0 a).1)]
          exact q4 h0
      unfold lev0
      split
      · rename_i hw
        have := (q2 a ha ⟨hra, hw.1⟩).1
        rw [tg_zo R hra] at this
        exact max_le hel (lex_fst this)
      · exact hel
  -- a settler without a token afterwards has kept its record
  have keep : ∀ i, Se R (t + 1) i → (rc R (t + 1) i).head = false → Se R t i ∧
      (rc R t i).head = false ∧ gp R (t + 1) i = gp R t i ∧
      (rc R (t + 1) i).nxt = (rc R t i).nxt := by
    intro i hi hh
    obtain ⟨o, m, -, -, n3, -, -, n6, -, n8⟩ := node i
    have hio : i = o := by
      by_contra hne
      have := (n8 i rfl hne).1
      unfold Se at hi; omega
    subst hio
    exact n6 (n3.symm.trans hh)
  refine ⟨fun a ha => ?_, fun j hj => ?_, fun i hi hh => ?_⟩
  · obtain ⟨o, m, n1, n2, -, n4, -, -, -, n8⟩ := node a
    have hne : a ≠ o := fun h => ha (h ▸ n2)
    obtain ⟨c1, c2⟩ := n8 a rfl hne
    exact ⟨c1, Or.inl ⟨o, n2, by rw [hpos, hpos, n1], c2.trans (lex_fst n4)⟩⟩
  · obtain ⟨o, m, -, -, -, -, n5, -, -, n8⟩ := node j
    have hio : j = o := by
      by_contra hne
      have := (n8 j rfl hne).1
      unfold Se at hj; omega
    subst hio
    exact n5
  · obtain ⟨k1, k2, k3, k4⟩ := keep i hi hh
    left
    rcases hQ with hQ | h0
    swap
    · have := (h0 i).1; unfold Se at k1; omega
    rw [k3, k4, hpos]
    rcases hQ.nx i k1 k2 with ⟨j, hj, hl, h1, h2⟩ | ⟨z, hz, hl, h1⟩
    · obtain ⟨m1, m2, m3⟩ := mono j hj
      refine ⟨j, m1, by rw [m2]; exact hl, h1.trans m3, fun h3 h4 => ?_⟩
      exact h2 (le_antisymm (h3 ▸ m3) h1) (keep j m1 h4).2.1
    · obtain ⟨o, m, n1, n2, n3, n4, -, -, n7, -⟩ := node z
      obtain ⟨c1, c2⟩ := n7 z rfl hz
      refine ⟨o, n2, by rw [hpos, n1]; exact hl, h1.trans (c1.trans n4), fun h3 h4 => ?_⟩
      have hlt := lt_of_le_of_lt h1 ((c2 (n3.symm.trans h4)).trans_le n4)
      exact absurd h3 hlt.ne'

/-! ## All units -/

/-- **The invariant at every rest round**, with ranks at most the number of the unit. -/
theorem chain_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U →
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ U) ∧ Chain R (rest U) r
  | 0, _ => ⟨fun _ => 0, fun _ => le_rfl, chain_slot0 R (start_mid R h0) rfl (Or.inr fun x => by
      have : rc R 0 x = {} := by unfold rc; rw [h0 x]; exact dec_zero
      rw [this]; exact ⟨rfl, rfl⟩)⟩
  | U + 1, hU => by
    have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
    obtain ⟨r, hr, hQ⟩ := chain_rest R h0 hU'
    have hI := inv_rest R h0 hU'
    have hm : rest U % 9 = 1 := by unfold rest; omega
    obtain ⟨i5, p5⟩ := run_probe R hI hm
    have q5 := chain_probe R hI hm hQ
    have hpass : ∀ i, Hd R (rest U + 4) i → (rc R (rest U + 4) i).pass ≤ 2 := by
      intro i hi
      have hd : Hd R (rest U) i :=
        ⟨(fr_get (p5 i).2 St.role fun _ => rfl).symm.trans hi.1,
          (fr_get (p5 i).2 St.head fun _ => rfl).symm.trans hi.2⟩
      have h1 := hI.pass i hd
      have h2 : (rc R (rest U) i).pass ≠ 3 := fun h => hU U (Nat.lt_succ_self U) ⟨i, hd, h⟩
      rw [fr_get (p5 i).2 St.pass fun _ => rfl]
      omega
    obtain ⟨m7, -⟩ := run_slot6 R (run_slot5 R i5 (by omega) hpass) (by omega) i5.rest.role
    have q7 := chain_slot56 R i5 (by omega) hpass hr q5
    obtain ⟨m8, -⟩ := run_slot78 R m7 (Or.inl (by omega))
    have q8 := chain_slot78 R m7 (Or.inl (by omega)) q7
    obtain ⟨m9, -⟩ := run_slot78 R m8 (Or.inr (by omega))
    have q9 := chain_slot78 R m8 (Or.inr (by omega)) q8
    have q10 := chain_slot0 R m9 (by omega) (Or.inl q9)
    have e : rest (U + 1) = rest U + 4 + 1 + 1 + 1 + 1 + 1 := by unfold rest; omega
    rw [e]
    refine ⟨_, fun i => ?_, q10⟩
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le (hr i)

/-! ## P3 -/


/-- Pointers lead to a group that is at least as large, and inside a group towards the token. -/
theorem pointers (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ U) ∧ ∀ i, Se R (rest U) i → (rc R (rest U) i).head = false →
      ∃ j, Nb R (rest U) i (rc R (rest U) i).nxt j ∧ gp R (rest U) i ≤ gp R (rest U) j ∧
        (gp R (rest U) j = gp R (rest U) i → (rc R (rest U) j).head = false → r i < r j) := by
  obtain ⟨r, hr, hQ⟩ := chain_rest R h0 hU
  refine ⟨r, hr, fun i hi hh => ?_⟩
  rcases hQ.nx i hi hh with ⟨j, hj, hl, h1, h2⟩ | ⟨z, hz, -⟩
  · exact ⟨j, ⟨hl.2.1, hj, hl.2.2.imp fun q h => ⟨h.1, h.2.symm⟩⟩, h1, h2⟩
  · exact absurd hz.2 (by rw [((inv_rest R h0 hU).rest.calm z).2.1]; simp)

/-- The level of a zombie is at most the level of its node. -/
theorem lvl_le (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) {a j : Fin k}
    (ha : Zo R (rest U) a) (hj : Se R (rest U) j) (hp : R.pos (rest U) j = R.pos (rest U) a) :
    (rc R (rest U) a).lvl ≤ (rc R (rest U) j).gl := by
  obtain ⟨r, -, hQ⟩ := chain_rest R h0 hU
  have hI := inv_rest R h0 hU
  have hs : ¬ Se R (rest U) a := by unfold Zo at ha; unfold Se; omega
  rcases (hQ.zo a hs).2 with ⟨j', hj', hp', h⟩ | ⟨z, hz, -⟩
  · rw [hI.rest.inj j j' hj hj' (hp.trans hp'.symm)]; exact h
  · exact absurd hz.2 (by rw [(hI.rest.calm z).2.1]; simp)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers
