module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

@[expose] public section

/-!
# Token-head rule, piece P2: the probe of a token (slots 1 to 4 over several units)

Piece P2 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P2 | `probe_closed` | PROVED |
| own variant (rule of hub task #6919), piece P2 | `probe_time` | PROVED |
| own variant (rule of hub task #6919), piece P2 | `probe_frame` | PROVED |

These are statements about the own variant, not theorems of the two papers.

**Proof.**  The invariant `PI` of the rest rounds says that the checked ports `1, …, chk` of a
probing head are exactly those whose settler of the same group has its helper port set to the head.
Slots 1 to 4 keep it (`p5_step`): the ranks of the team are the numbers below its size (`rk_image`),
so the next free ports are explored without a gap, and an explored settler of the group becomes a
helper.  Slots 5 to 0 keep it (`pi_step`): a token that comes to a node starts its probe with
`chk = 0`.  The team holds the head and one helper for each checked port (`tm_large`), so `chk + 1`
doubles in every unit after the first one, in which the head itself may still be a helper.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## Ports, groups and lists -/

/-- A port never leads back to its own node. -/
theorem lead_ne {v u : Fin w.n} {p : ℕ} (h : Lead w v p u) : v ≠ u := by
  rintro rfl
  obtain ⟨h0, h1, q, hq, hn⟩ := h
  exact ((w.compat v v).mpr ⟨q, by omega, hn⟩).ne rfl

/-- Two ports of a node lead to different nodes. -/
theorem lead_inj {v u : Fin w.n} {p p' : ℕ} (h : Lead w v p u) (h' : Lead w v p' u) : p = p' := by
  obtain ⟨-, h1, q, hq, hn⟩ := h
  obtain ⟨-, h1', q', hq', hn'⟩ := h'
  by_contra hne
  exact w.G.nbr_inj v q q' (by omega) (by omega) (fun e => hne (by rw [← hq, ← hq', e]))
    (hn.trans hn'.symm)

/-- A settler behind a port, read as a port that leads to its node. -/
theorem nb_lead (R : PhaseRun tkRule w k) {t : ℕ} {h j : Fin k} {p : ℕ} (hn : Nb R t h p j) :
    Lead w (R.pos t h) p (R.pos t j) := by
  obtain ⟨h1, -, q, hq, he⟩ := hn
  exact ⟨by omega, h1, q, hq, he.symm⟩

/-- A port that leads to the node of a settler. -/
theorem lead_nb (R : PhaseRun tkRule w k) {t : ℕ} {h j : Fin k} {p : ℕ} (hj : Se R t j)
    (hl : Lead w (R.pos t h) p (R.pos t j)) : Nb R t h p j := by
  obtain ⟨-, h1, q, hq, he⟩ := hl
  exact ⟨h1, hj, q, hq, he.symm⟩

/-- A group has one token. -/
theorem hd_eq {R : PhaseRun tkRule w k} {t : ℕ} (hI : Inv R t) {i j : Fin k} (hi : Hd R t i)
    (hj : Hd R t j) (h : gp R t i = gp R t j) : i = j :=
  hI.tok.uniq i j (Or.inl hi) (Or.inl hj) (by rw [tg_se R hi.1, tg_se R hj.1, h])

/-- `same` reads: one group. -/
theorem same_ag (R : PhaseRun tkRule w k) {t : ℕ} {i j : Fin k} :
    same (ag R t i) (ag R t j) = true ↔ gp R t i = gp R t j := by
  simp [same, ag, gp]

/-- The token that probes, in words. -/
theorem probing_iff {m : St} : probing m = true ↔ m.head = true ∧ m.pass = 1 ∧ m.pdone = false := by
  simp [probing, and_assoc]

/-- The list at a node, as a multiset. -/
theorem al_coe (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) : ((al R t i : List Ag) : Multiset Ag) =
    (Finset.univ.filter fun a => R.pos t a = R.pos t i).val.map (ag R t) := by
  unfold al ags
  rw [← Multiset.map_coe, Multiset.sort_eq, lights_eq, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [ag, rc, label_eq]

/-- Counting in the list at a node. -/
theorem al_card (R : PhaseRun tkRule w k) (t : ℕ) (i : Fin k) (f : Ag → Bool) :
    ((al R t i).filter f).length =
      (Finset.univ.filter fun a => R.pos t a = R.pos t i ∧ f (ag R t a) = true).card := by
  have h := congrArg (Multiset.countP fun a => f a = true) (al_coe R t i)
  rw [Multiset.coe_countP, Multiset.countP_map, List.countP_eq_length_filter] at h
  rw [← Finset.filter_filter]
  exact h

/-- The ranks in a set are the numbers below its size. -/
theorem rk_image (F : Finset (Fin k)) (g : Fin k → ℕ) (hg : Function.Injective g) :
    (F.image fun i => (F.filter fun a => g a < g i).card) = Finset.range F.card := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_range.mpr (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp (h hi)).2
  · have key : ∀ i ∈ F, ∀ j, g i < g j →
        (F.filter fun a => g a < g i).card < (F.filter fun a => g a < g j).card := by
      intro i hi j hij
      refine Finset.card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
      · rw [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.trans hij⟩
      · exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hi, hij⟩))).2
    rw [Finset.card_range, Finset.card_image_of_injOn]
    intro i hi j hj h
    have h : (F.filter fun a => g a < g i).card = (F.filter fun a => g a < g j).card := h
    rcases lt_trichotomy (g i) (g j) with hl | hl | hl
    · have := key i hi j hl; omega
    · exact hg hl
    · have := key j hj i hl; omega

/-- The number of members of small rank. -/
theorem rk_card (F : Finset (Fin k)) (g : Fin k → ℕ) (hg : Function.Injective g) (q : ℕ) :
    (F.filter fun i => (F.filter fun a => g a < g i).card < q).card = min F.card q := by
  have h1 : ((F.filter fun i => (F.filter fun a => g a < g i).card < q).image
      fun i => (F.filter fun a => g a < g i).card) = Finset.range (min F.card q) := by
    ext x
    have h := Finset.ext_iff.mp (rk_image F g hg) x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter] at h ⊢
    constructor
    · rintro ⟨i, ⟨hi, hq⟩, rfl⟩
      exact lt_min (h.mp ⟨i, hi, rfl⟩) hq
    · intro hx
      obtain ⟨i, hi, rfl⟩ := h.mpr (lt_of_lt_of_le hx (min_le_left _ _))
      exact ⟨i, ⟨hi, lt_of_lt_of_le hx (min_le_right _ _)⟩, rfl⟩
  rw [← Finset.card_range (min F.card q), ← h1, Finset.card_image_of_injOn]
  intro i hi j hj h
  have hi := (Finset.mem_filter.mp hi).1
  have hj := (Finset.mem_filter.mp hj).1
  have hinj := Finset.card_image_iff.mp
    (show (F.image fun i => (F.filter fun a => g a < g i).card).card = F.card by
      rw [rk_image F g hg, Finset.card_range])
  exact hinj hi hj h

/-- No checked port is missing. -/
theorem firstMiss_zero {c : ℕ} {e : List ℕ} (h : firstMiss c e = 0) {x : ℕ} (h0 : x ≠ 0)
    (hx : x ≤ c) : x ∈ e := by
  unfold firstMiss at h
  split at h
  · omega
  · rename_i hf
    have := List.find?_eq_none.mp hf (x - 1) (List.mem_range.mpr (by omega))
    rw [show x - 1 + 1 = x by omega] at this
    simpa using this

/-- The missing port has no helper. -/
theorem firstMiss_ne {c : ℕ} {e : List ℕ} (h : firstMiss c e ≠ 0) : firstMiss c e ∉ e := by
  unfold firstMiss at h ⊢
  split
  · rename_i x hf
    have := List.find?_some hf
    simpa using this
  · rename_i hf
    rw [hf] at h
    exact absurd rfl h

/-- A field other than the entry port after one round. -/
theorem fld (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hr : (rc R t i).role ≠ 3) {α : Type*}
    (f : St → α) (hf : ∀ s e, f { s with entry := e } = f s) :
    f (rc R (t + 1) i) = f (co R t i).1 := by
  rcases step_any R hr with ⟨e, -, -⟩ | ⟨p, e, -, -⟩
  · rw [e]
  · rw [e, hf]

/-! ## The invariant of the probe -/

/-- **The probe at a rest round**: a head has a pass; a probing head that is still a helper has
checked nothing; the checked ports are those whose settler of the group helps the head. -/
structure PI (R : PhaseRun tkRule w k) (t : ℕ) : Prop where
  ps : ∀ h, Hd R t h → 1 ≤ (rc R t h).pass
  hz : ∀ h, Hd R t h → probing (rc R t h) = true → (rc R t h).hlp ≠ 0 → (rc R t h).chk = 0
  kk : ∀ h j p, Hd R t h → probing (rc R t h) = true → Nb R t h p j → gp R t j = gp R t h →
    (p ≤ (rc R t h).chk ↔ Lead w (R.pos t j) (rc R t j).hlp (R.pos t h))

/-- **The probe before slot 5**: moreover every helper points at the head of its group. -/
structure P5 (R : PhaseRun tkRule w k) (t : ℕ) : Prop where
  ps : ∀ h, Hd R t h → 1 ≤ (rc R t h).pass
  kk : ∀ h j p, Hd R t h → probing (rc R t h) = true → Nb R t h p j → gp R t j = gp R t h →
    (p ≤ (rc R t h).chk ↔ Lead w (R.pos t j) (rc R t j).hlp (R.pos t h))
  pt : ∀ j, Se R t j → (rc R t j).hlp ≠ 0 → ∃ h, Hd R t h ∧ gp R t j = gp R t h ∧
    Lead w (R.pos t j) (rc R t j).hlp (R.pos t h)

/-! ## Slots 5 to 0: what the token moves do to the fields of the probe -/

/-- The record `m` of a settler against its record `r` before slot 5. -/
def Sx (r m : St) : Prop :=
  toLex (r.gl, r.gb) ≤ toLex (m.gl, m.gb) ∧
  ((m.hlp = r.hlp ∧ m.gl = r.gl ∧ m.gb = r.gb) ∨ (m.hlp = 0 ∧ m.head = true)) ∧
  (m.head = true → 1 ≤ m.pass) ∧
  (m.head = true → m.pass = 1 → m.pdone = false →
    (r.head = true ∧ r.pass = 1 ∧ r.pdone = false ∧ m.gl = r.gl ∧ m.gb = r.gb ∧ m.chk = r.chk) ∨
    (m.chk = 0 ∧ ¬ (r.head = true ∧ r.gl = m.gl ∧ r.gb = m.gb)))

/-- The record of a new settler. -/
def Nw (m : St) : Prop := m.hlp = 0 ∧ m.head = true ∧ 1 ≤ m.pass ∧ m.chk = 0

/-- A captured node of a larger group. -/
theorem Sx.capture {r m : St} {l b p : ℕ} (h : toLex (r.gl, r.gb) < toLex (l, b)) :
    Sx r (capture m l b p) := by
  refine ⟨h.le, Or.inr ⟨rfl, rfl⟩, fun _ => le_rfl, fun _ _ _ => Or.inr ⟨rfl, ?_⟩⟩
  rintro ⟨-, h1, h2⟩
  have h1 : r.gl = l := h1
  have h2 : r.gb = b := h2
  rw [h1, h2] at h
  exact lt_irrefl _ h

/-- A token arrives that did not start here. -/
theorem Sx.receive {r m : St} (h : Sx r m) {deg l b : ℕ} {fw : Bool} {ps pin : ℕ} (hp : 1 ≤ ps)
    (hn : ¬ (r.head = true ∧ r.gl = l ∧ r.gb = b)) : Sx r (receive deg m l b fw ps pin) := by
  unfold TriangleKKMSRule.receive
  split
  · rename_i hg
    have hg := glt_iff.mp hg
    split
    · rename_i hh
      refine Sx.capture (h.1.trans_lt ?_)
      rw [hh.2, Prod.Lex.lt_iff]
      exact Or.inl (Nat.lt_succ_self l)
    · exact Sx.capture (h.1.trans_lt hg)
  · split
    · rename_i hg
      have h2 : (m.hlp = r.hlp ∧ m.gl = r.gl ∧ m.gb = r.gb) ∨ (m.hlp = 0 ∧ true = true) :=
        h.2.1.imp id fun x => ⟨x.1, rfl⟩
      split
      · refine ⟨h.1, h2, fun _ => hp, fun _ _ _ => Or.inr ⟨rfl, ?_⟩⟩
        rintro ⟨a, b', c⟩
        exact hn ⟨a, b'.trans hg.1, c.trans hg.2⟩
      · rename_i h1
        exact ⟨h.1, h2, fun _ => hp, fun _ h' => absurd h' h1⟩
    · exact h

/-- The level-up. -/
theorem Sx.levelup {r m : St} (h : Sx r m) (z : Option Ag) : Sx r (levelup z m) := by
  unfold TriangleKKMSRule.levelup
  split
  · exact h
  · refine Sx.capture (h.1.trans_lt ?_)
    rw [Prod.Lex.lt_iff]
    exact Or.inl (Nat.lt_succ_self _)

/-- The end of a pass. -/
theorem Sx.endpass {r m : St} (h : Sx r m) (deg : ℕ) : Sx r (endpass deg m) := by
  unfold TriangleKKMSRule.endpass
  split
  · rename_i hh
    split
    · refine ⟨h.1, h.2.1, fun _ => Nat.succ_le_succ (Nat.zero_le _), fun _ h1 => ?_⟩
      have h1 : m.pass + 1 = 1 := h1
      have := h.2.2.1 hh.1
      omega
    · exact h
  · exact h

/-- A new settler after the level-up and the end of a pass. -/
theorem Nw.resolve {m : St} (h : Nw m) (z : Option Ag) (deg : ℕ) :
    Nw (endpass deg (levelup z m)) := by
  have h : Nw (levelup z m) := by
    unfold levelup
    split
    · exact h
    · exact ⟨rfl, rfl, le_rfl, rfl⟩
  unfold endpass
  split
  · split
    · exact ⟨h.1, h.2.1, Nat.succ_le_succ (Nat.zero_le _), h.2.2.2⟩
    · exact h
  · exact h

/-- **Between slot 5 and slot 0**: `B` is the round of slot 5.  Every settler has a record as in
`Sx`, and a carried token has left the node of its head. -/
structure Tc (R : PhaseRun tkRule w k) (B t : ℕ) : Prop where
  se : ∀ i, Se R t i ↔ Se R B i
  sx : ∀ i, Se R B i → Sx (rc R B i) (rc R t i)
  zo : ∀ a, (rc R t a).role ≤ 1 → (rc R t a).tk = true → ∃ x, Hd R B x ∧
    gp R B x = toLex ((rc R t a).tl, (rc R t a).tb) ∧ 1 ≤ (rc R t a).tp ∧ R.pos t a ≠ R.pos B x

/-- Slot 5 for the fields of the probe. -/
theorem tc5 (R : PhaseRun tkRule w k) {B : ℕ} (hI : Inv R B) (h9 : B % 9 = 5)
    (hps : ∀ h, Hd R B h → 1 ≤ (rc R B h).pass) :
    (∀ i, Se R B i → ((rc R (B + 1) i).hlp = (rc R B i).hlp ∧ (rc R (B + 1) i).gl = (rc R B i).gl ∧
      (rc R (B + 1) i).gb = (rc R B i).gb ∧ (rc R (B + 1) i).pass = (rc R B i).pass ∧
      (rc R (B + 1) i).pdone = (rc R B i).pdone ∧ (rc R (B + 1) i).chk = (rc R B i).chk ∧
      ((rc R (B + 1) i).head = true → (rc R B i).head = true)) ∧
      ((rc R (B + 1) i).away = true → (rc R (B + 1) i).tp = (rc R B i).pass)) ∧
    ∀ a, (rc R (B + 1) a).role ≤ 1 → (rc R (B + 1) a).tk = true → ∃ x, Hd R B x ∧
      gp R B x = toLex ((rc R (B + 1) a).tl, (rc R (B + 1) a).tb) ∧ 1 ≤ (rc R (B + 1) a).tp ∧
      R.pos (B + 1) a ≠ R.pos B x := by
  have hse : ∀ i, Se R B i → ((rc R (B + 1) i).hlp = (rc R B i).hlp ∧
      (rc R (B + 1) i).gl = (rc R B i).gl ∧
      (rc R (B + 1) i).gb = (rc R B i).gb ∧ (rc R (B + 1) i).pass = (rc R B i).pass ∧
      (rc R (B + 1) i).pdone = (rc R B i).pdone ∧ (rc R (B + 1) i).chk = (rc R B i).chk ∧
      ((rc R (B + 1) i).head = true → (rc R B i).head = true)) ∧
      ((rc R (B + 1) i).away = true → (rc R (B + 1) i).tp = (rc R B i).pass) ∧
      (rc R (B + 1) i).role = 2 := by
    intro i hi
    have haw := (hI.rest.calm i).2.2.1
    rcases slot5_node R hI h9 hi with ⟨h, -⟩ | ⟨p, fw, u, hh, -, -, ⟨z, -, -, e, -⟩ | ⟨-, e', e, -⟩⟩
    · rw [(h i rfl).1]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fun h => absurd (haw.symm.trans h) (by simp), hi⟩
    · rw [e]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => hh⟩,
          fun h => absurd (haw.symm.trans h) (by simp),
        hi⟩
    · rw [e]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ => rfl, hi⟩
  refine ⟨fun i hi => ⟨(hse i hi).1, (hse i hi).2.1⟩, fun a ha htk => ?_⟩
  have hz : Zo R B a := by
    rcases hI.rest.role a with h | h
    · have := (hse a h).2.2; omega
    · exact h
  have htk0 := (hI.rest.calm a).2.1
  obtain ⟨j, hj, hp⟩ := hI.rest.host a
  rcases slot5_node R hI h9 hj with ⟨h, -⟩ | ⟨p, fw, u, hh, -, hl, ⟨z, -, -, -, -, e⟩ | ⟨hno, -⟩⟩
  · rw [(h a hp.symm).1] at htk
    exact absurd (htk0.symm.trans htk) (by simp)
  · obtain ⟨e', e1, e2, -⟩ := e a hz hp.symm
    by_cases haz : a = z
    · rw [ite_eq_left haz] at e1
      refine ⟨j, ⟨hj, hh⟩, ?_, ?_, ?_⟩
      · rw [e1]; rfl
      · rw [e1]; exact hps j ⟨hj, hh⟩
      · rw [e2]; exact (lead_ne hl).symm
    · rw [ite_eq_right haz] at e1
      rw [e1] at htk
      exact absurd (htk0.symm.trans htk) (by simp)
  · exact absurd hp.symm (hno a hz)

/-- Slot 6 for the fields of the probe. -/
theorem tc6 (R : PhaseRun tkRule w k) {B : ℕ} (hI : Inv R B) (h9 : B % 9 = 5)
    (hps : ∀ h, Hd R B h → 1 ≤ (rc R B h).pass) (hG : Go R B (B + 1)) : Tc R B (B + 2) := by
  obtain ⟨hs, hz⟩ := tc5 R hI h9 hps
  have hse : ∀ i, Se R (B + 1) i ↔ Se R B i := fun i => by unfold Se; rw [hG.role]
  have hzo : ∀ i, (rc R (B + 1) i).role ≤ 1 → rc R (B + 2) i = tick (rc R (B + 1) i) ∧
      R.pos (B + 2) i = R.pos (B + 1) i := fun i hi => slot6_zo R hG.clk (by omega) hi
  have sx0 : ∀ i, Se R B i → Sx (rc R B i) (rc R (B + 1) i) := by
    intro i hi
    obtain ⟨⟨a, b, c, d, e, f, g⟩, -⟩ := hs i hi
    refine ⟨by rw [b, c], Or.inl ⟨a, b, c⟩, fun h => ?_, fun h h1 h2 => ?_⟩
    · rw [d]; exact hps i ⟨hi, g h⟩
    · exact Or.inl ⟨g h, d ▸ h1, e ▸ h2, b, c, f⟩
  have key : ∀ i, Se R B i → Sx (rc R B i) (rc R (B + 2) i) ∧ Se R (B + 2) i := by
    intro i hi
    have hi1 := (hse i).mpr hi
    cases ha : (rc R (B + 1) i).away with
    | true =>
      rcases (slot6_visitor R hG (by omega) hi ha).2 with ⟨-, e, he⟩ | ⟨j, -, -, e, he⟩
      · have he : rc R (B + 2) i = _ := he
        unfold Se
        rw [he]
        exact ⟨sx0 i hi, hi1⟩
      · have he : rc R (B + 2) i = _ := he
        obtain ⟨⟨a, b, c, -⟩, -⟩ := hs i hi
        unfold Se
        rw [he]
        refine ⟨⟨(sx0 i hi).1, Or.inl ⟨a, b, c⟩, fun h => ?_, fun h => ?_⟩, hi1⟩
        · exact absurd h (by simp)
        · exact absurd h (by simp)
    | false =>
      rcases (slot6_home R hG.clk (by omega) ⟨hi1, ha⟩).2 with ⟨-, he⟩ | ⟨b, hb, hba, hbt, -, -, he⟩
      · have he : rc R (B + 2) i = _ := he
        unfold Se
        rw [he]
        exact ⟨sx0 i hi, hi1⟩
      · have he : rc R (B + 2) i = _ := he
        have hbB := (hse b).mp hb
        obtain ⟨⟨-, b2, b3, -, -, -, b7⟩, b8⟩ := hs b hbB
        obtain ⟨-, -, -, -, -, hor⟩ := hG.se b hbB
        have hor := hor.resolve_left fun h => by rw [hba] at h; simp at h
        have hbH : Hd R B b := ⟨hbB, b7 hor.2.1⟩
        unfold Se
        rw [he]
        refine ⟨Sx.receive (m := tick (rc R (B + 1) i)) (sx0 i hi) ?_ ?_, ?_⟩
        · rw [b8 hba]; exact hps b hbH
        · rintro ⟨h1, h2, h3⟩
          have : i = b := hd_eq hI ⟨hi, h1⟩ hbH (by
            unfold gp
            rw [h2, h3, hor.2.2.2.1, hor.2.2.2.2.1, b2, b3])
          rw [this, hba] at ha
          simp at ha
        · exact (receive_keep _ _ _ _ _ _ _).1.trans hi1
  have hr : ∀ i, Se R (B + 2) i ↔ Se R B i := by
    intro i
    refine ⟨fun h => ?_, fun h => (key i h).2⟩
    by_contra hn
    rcases hI.rest.role i with h' | h'
    · exact hn h'
    · have h1 : (rc R (B + 1) i).role = 1 := (hG.role i).trans h'
      have h2 := (hzo i (by omega)).1
      unfold Se at h
      rw [h2] at h
      have h : (rc R (B + 1) i).role = 2 := h
      omega
  refine ⟨hr, fun i hi => (key i hi).1, fun a ha htk => ?_⟩
  have ha1 : (rc R (B + 1) a).role ≤ 1 := by
    have h : ¬ Se R B a := fun h => by have := (hr a).mpr h; unfold Se at this; omega
    rcases hI.rest.role a with h' | h'
    · exact absurd h' h
    · rw [hG.role]; exact h'.le
  obtain ⟨e1, e2⟩ := hzo a ha1
  rw [e1] at htk ⊢
  rw [e2]
  exact hz a ha1 htk

/-- Slots 7 and 8 for the fields of the probe. -/
theorem tc78 (R : PhaseRun tkRule w k) {B t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hT : Tc R B t) : Tc R B (t + 1) := by
  have hco : ∀ i, co R t i = slot78 (ag R t i) (al R t i) := by
    intro i
    have : (ag R t i).2.clk % 9 = 7 ∨ (ag R t i).2.clk % 9 = 8 := by
      show (rc R t i).clk % 9 = 7 ∨ (rc R t i).clk % 9 = 8
      rw [hM.clk]; exact h9
    rcases this with this | this <;> simp [co, core, this]
  have h3 : ∀ i, (rc R t i).role ≠ 3 := fun i => by have := hM.role i; omega
  have hse : ∀ i, Se R t i → ∃ g, rc R (t + 1) i = { tick (rc R t i) with away := false, grave :=
      g } := by
    intro i hi
    have hc := hco i
    unfold slot78 at hc
    rw [ite_eq_left ((isS_ag R).mpr hi), settle78_eq (hM.se i hi).2.1] at hc
    exact ⟨_, (step_stay R (h3 i) hc).1⟩
  have hzo : ∀ i, ¬ Se R t i → (rc R (t + 1) i).role = (rc R t i).role ∧
      ((rc R (t + 1) i).tk = true → rc R (t + 1) i = tick (rc R t i) ∧
        R.pos (t + 1) i = R.pos t i) := by
    intro i hi
    have hS : isS (ag R t i) = false := by rw [← Bool.not_eq_true, isS_ag]; exact hi
    have hr : (rc R t i).role ≤ 1 := by have := hM.role i; unfold Se at hi; omega
    obtain ⟨v, p, h⟩ := slot78_zo (l := al R t i) hS
    rw [← hco] at h
    refine ⟨?_, fun htk => ?_⟩
    · rw [fld R (h3 i) St.role fun _ _ => rfl, h]; rfl
    · have htk : (rc R t i).tk = true := by
        rw [fld R (h3 i) St.tk fun _ _ => rfl, h] at htk; exact htk
      refine step_stay R (h3 i) ?_
      rw [hco]
      unfold slot78
      rw [ite_eq_right (by rw [hS]; simp)]
      split
      · rfl
      · rw [ite_eq_left (Or.inr ?_)]
        · rfl
        · refine List.any_eq_true.mpr ⟨ag R t i, List.mem_filter.mpr
            ⟨(mem_al R).mpr ⟨i, rfl, rfl⟩, (isZ_ag R).mpr hr⟩, htk⟩
  have hr : ∀ i, Se R (t + 1) i ↔ Se R t i := by
    intro i
    by_cases h : Se R t i
    · obtain ⟨g, e⟩ := hse i h
      unfold Se
      rw [e]
      exact Iff.rfl
    · unfold Se; rw [(hzo i h).1]
  refine ⟨fun i => (hr i).trans (hT.se i), fun i hi => ?_, fun a ha htk => ?_⟩
  · obtain ⟨g, e⟩ := hse i ((hT.se i).mpr hi)
    rw [e]
    exact hT.sx i hi
  · have hn : ¬ Se R t a := fun h => by have := (hr a).mpr h; unfold Se at this; omega
    obtain ⟨h1, h2⟩ := hzo a hn
    obtain ⟨e1, e2⟩ := h2 htk
    rw [h1] at ha
    rw [e1] at htk ⊢
    rw [e2]
    exact hT.zo a ha htk

/-- Slot 0 for the fields of the probe. -/
theorem tc0 (R : PhaseRun tkRule w k) {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0) {o : Fin k}
    (ho : Se R (t + 1) o) :
    (¬ Se R t o ∧ Nw (rc R (t + 1) o)) ∨
    (Se R t o ∧ ∀ B, Tc R B t → Inv R B → R.pos t o = R.pos B o →
      Sx (rc R B o) (rc R (t + 1) o)) := by
  obtain ⟨o', m, h1, h2, h3, -, h5, h6⟩ := slot0_node R hM h9 o
  have hoo : o = o' := by
    by_contra hne
    have := (h6 o rfl hne).2
    unfold Se at ho
    rw [this] at ho
    exact absurd ho (by simp)
  subst hoo
  cases hp : psi (al R t o) with
  | none =>
    left
    have hn : ¬ Se R t o := fun h => psi_none R hp rfl ⟨h, hM.away trivial o h⟩
    refine ⟨hn, ?_⟩
    unfold owner0 at h1
    rw [hp] at h1
    have hm : Nw m := by
      revert h1
      cases pick (fun x y => glt (lev0 (al R t o) x) x.1 (lev0 (al R t o) y) y.1)
        ((al R t o).filter isZ) with
      | none => intro h; simp at h
      | some z =>
        intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        unfold fresh0
        split <;> exact ⟨rfl, rfl, le_rfl, rfl⟩
    rw [h5]
    exact hm.resolve _ _
  | some s =>
    right
    obtain ⟨j, hj, rfl, hho⟩ := psi_some R hp
    have : j = o := h3 j hj hho.1
    subst this
    refine ⟨hho.1, fun B hT hI hpos => ?_⟩
    have hoB := (hT.se j).mp hho.1
    have hm : Sx (rc R B j) m := by
      unfold owner0 at h1
      rw [hp] at h1
      cases hb : best0 (al R t j) with
      | none =>
        rw [hb] at h1
        simp only [Option.some.injEq] at h1
        have : m = rc R t j := (congrArg Prod.snd h1).symm
        rw [this]
        exact hT.sx j hoB
      | some b =>
        rw [hb] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        have h1 := h1.2
        have hbm := List.mem_filter.mp (pick_mem hb)
        obtain ⟨c, hc, rfl⟩ := (mem_al R).mp hbm.1
        have hb2 := hbm.2
        rw [Bool.and_eq_true, isZ_ag] at hb2
        obtain ⟨x, hx, hxg, hxp, hxn⟩ := hT.zo c hb2.1 hb2.2
        rw [← h1]
        refine Sx.receive (m := rc R t j) (hT.sx j hoB) hxp ?_
        rintro ⟨a1, a2, a3⟩
        have : j = x := hd_eq hI ⟨hoB, a1⟩ hx (by rw [hxg]; unfold gp; rw [a2, a3]; rfl)
        subst this
        exact hxn (hc.trans hpos)
    rw [h5]
    exact (hm.levelup _).endpass _

/-- **Slots 5 to 0** keep the invariant of the probe; and a token that stays in its group and
probes keeps its checked ports and is no helper. -/
theorem pi_step (R : PhaseRun tkRule w k) {B : ℕ} (hI : Inv R B) (h9 : B % 9 = 5)
    (hp2 : ∀ i, Hd R B i → (rc R B i).pass ≤ 2) (hP : P5 R B) :
    PI R (B + 5) ∧ ∀ h, Hd R B h → Hd R (B + 5) h → gp R (B + 5) h = gp R B h →
      probing (rc R (B + 5) h) = true →
        (rc R (B + 5) h).chk = (rc R B h).chk ∧ (rc R (B + 5) h).hlp = 0 := by
  have g6 := run_slot5 R hI h9 hp2
  obtain ⟨m7, p7⟩ := run_slot6 R g6 (by omega) hI.rest.role
  obtain ⟨m8, p8⟩ := run_slot78 R m7 (Or.inl (by omega))
  obtain ⟨m9, p9⟩ := run_slot78 R m8 (Or.inr (by omega))
  obtain ⟨i10, p10⟩ := run_slot0 R m9 (by omega)
  have t9 : Tc R B (B + 1 + 1 + 1 + 1) :=
    tc78 R m8 (Or.inr (by omega)) (tc78 R m7 (Or.inl (by omega)) (tc6 R hI h9 hP.ps g6))
  have i10 : Inv R (B + 5) := i10
  have hpos9 : ∀ i, Se R B i → R.pos (B + 1 + 1 + 1 + 1) i = R.pos B i := fun i hi => by
    obtain ⟨a7, b7, -⟩ := p7 i hi
    obtain ⟨a8, b8, -⟩ := p8 i a7
    obtain ⟨a9, b9, -⟩ := p9 i a8
    rw [b9, b8, b7]
  have hSe : ∀ i, Se R B i → Se R (B + 5) i ∧ R.pos (B + 5) i = R.pos B i := fun i hi => by
    obtain ⟨a10, b10, -⟩ := p10 i ((t9.se i).mpr hi)
    exact ⟨a10, b10.trans (hpos9 i hi)⟩
  have key : ∀ i, Se R (B + 5) i → (¬ Se R B i ∧ Nw (rc R (B + 5) i)) ∨
      (Se R B i ∧ Sx (rc R B i) (rc R (B + 5) i)) := by
    intro i hi
    rcases tc0 R m9 (by omega) hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨fun h => h1 ((t9.se i).mpr h), h2⟩
    · have hB := (t9.se i).mp h1
      exact Or.inr ⟨hB, h2 B t9 hI (hpos9 i hB)⟩
  have hchk : ∀ h, Hd R (B + 5) h → probing (rc R (B + 5) h) = true →
      (Hd R B h ∧ probing (rc R B h) = true ∧ gp R (B + 5) h = gp R B h ∧
        (rc R (B + 5) h).chk = (rc R B h).chk) ∨
      ((rc R (B + 5) h).chk = 0 ∧ ¬ (Hd R B h ∧ gp R B h = gp R (B + 5) h)) := by
    intro h hh hpr
    rcases key h hh.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2.2.2.2, fun h => h1 h.1.1⟩
    · obtain ⟨a1, a2, a3⟩ := probing_iff.mp hpr
      rcases h2.2.2.2 a1 a2 a3 with ⟨b1, b2, b3, b4, b5, b6⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨⟨h1, b1⟩, probing_iff.mpr ⟨b1, b2, b3⟩, by unfold gp; rw [b4, b5], b6⟩
      · refine Or.inr ⟨b1, fun hx => b2 ⟨hx.1.2, ?_⟩⟩
        have := hx.2
        unfold gp at this
        simpa using this
  have hhlp : ∀ j, Se R (B + 5) j → (rc R (B + 5) j).hlp ≠ 0 → Se R B j ∧
      (rc R (B + 5) j).hlp = (rc R B j).hlp ∧ gp R (B + 5) j = gp R B j := by
    intro j hj h0
    rcases key j hj with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact absurd h2.1 h0
    · rcases h2.2.1 with ⟨a, b, c⟩ | ⟨a, -⟩
      · exact ⟨h1, a, by unfold gp; rw [b, c]⟩
      · exact absurd a h0
  refine ⟨⟨fun h hh => ?_, fun h hh hpr h0 => ?_, fun h j p hh hpr hn hg => ?_⟩,
    fun h h1 h2 h3 h4 => ?_⟩
  · rcases key h hh.1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2.2.2.1
    · exact h2.2.2.1 hh.2
  · rcases hchk h hh hpr with ⟨a, -, -, -⟩ | ⟨a, -⟩
    · obtain ⟨b1, b2, -⟩ := hhlp h hh.1 h0
      obtain ⟨x, hx, hxg, hl⟩ := hP.pt h b1 (b2 ▸ h0)
      rw [hd_eq hI a hx hxg] at hl
      exact absurd rfl (lead_ne hl)
    · exact a
  · have hl := nb_lead R hn
    have hjS : Se R (B + 5) j := hn.2.1
    rcases hchk h hh hpr with ⟨a, b, c, d⟩ | ⟨a, b⟩
    · rcases key j hjS with ⟨-, h2⟩ | ⟨h1, h2⟩
      · rw [hd_eq i10 ⟨hjS, h2.2.1⟩ hh hg] at hl
        exact absurd rfl (lead_ne hl)
      · rcases h2.2.1 with ⟨x, y, z⟩ | ⟨-, y⟩
        · have hgj : gp R (B + 5) j = gp R B j := by unfold gp; rw [y, z]
          have hl' := hl
          rw [(hSe h a.1).2, (hSe j h1).2] at hl'
          rw [d, x, (hSe h a.1).2, (hSe j h1).2]
          exact hP.kk h j p a b (lead_nb R h1 hl') (by rw [← hgj, hg, c])
        · rw [hd_eq i10 ⟨hjS, y⟩ hh hg] at hl
          exact absurd rfl (lead_ne hl)
    · rw [a]
      refine ⟨fun h => absurd (Nat.le_zero.mp h) hl.1, fun hL => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hhlp j hjS hL.1
      obtain ⟨x, hx, hxg, hlx⟩ := hP.pt j h1 (h2 ▸ hL.1)
      rw [h2, (hSe j h1).2] at hL
      have hpp := hL.unique hlx
      have : h = x := i10.rest.inj h x hh.1 (hSe x hx.1).1 (by rw [hpp, (hSe x hx.1).2])
      subst this
      exact absurd ⟨hx, by rw [← hxg, ← h3, hg]⟩ b
  · refine ⟨?_, by
      by_contra h0
      obtain ⟨b1, b2, -⟩ := hhlp h h2.1 h0
      obtain ⟨x, hx, hxg, hl⟩ := hP.pt h b1 (b2 ▸ h0)
      rw [hd_eq hI h1 hx hxg] at hl
      exact lead_ne hl rfl⟩
    rcases hchk h h2 h4 with ⟨-, -, -, a⟩ | ⟨-, a⟩
    · exact a
    · exact absurd ⟨h1, h3.symm⟩ a

/-- The invariant of the probe at the first rest round. -/
theorem pi_zero (R : PhaseRun tkRule w k) (h0 : Start R) : PI R (rest 0) := by
  have hnew : ∀ i, Se R (0 + 1) i → Nw (rc R (0 + 1) i) := by
    intro i hi
    rcases tc0 R (start_mid R h0) rfl hi with h | h
    · exact h.2
    · have h1 := h.1
      unfold Se rc at h1
      rw [h0 i] at h1
      have : (dec (phaseLight w.D 0 (some (R.lab i))).reg).role = 0 := by
        show (dec 0).role = 0
        rw [dec_zero]
      omega
  refine ⟨fun h hh => (hnew h hh.1).2.2.1, fun h hh _ _ => (hnew h hh.1).2.2.2,
    fun h j p hh _ hn _ => ?_⟩
  have hl := nb_lead R hn
  have e1 : (rc R (rest 0) h).chk = 0 := (hnew h hh.1).2.2.2
  have e2 : (rc R (rest 0) j).hlp = 0 := (hnew j hn.2.1).1
  rw [e1, e2]
  exact ⟨fun h => absurd (Nat.le_zero.mp h) hl.1, fun h => absurd rfl h.1⟩

/-! ## Slots 1 to 4: the team of a head -/

/-- A probing head that is at home in slot 2. -/
def Act (R : PhaseRun tkRule w k) (T : ℕ) (h : Fin k) : Prop :=
  Hd R T h ∧ probing (rc R T h) = true ∧ (rc R T h).hlp = 0

/-- `i` is in the team of the head `h` in slot 2. -/
def Tm (R : PhaseRun tkRule w k) (T : ℕ) (h i : Fin k) : Prop :=
  R.pos (T + 1) i = R.pos T h ∧
    (Zo R T i ∨ i = h ∨ (Se R T i ∧ (rc R T i).hlp ≠ 0 ∧ gp R T i = gp R T h))

open Classical in
/-- The team of the head `h`. -/
noncomputable def tm (R : PhaseRun tkRule w k) (T : ℕ) (h : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (Tm R T h)

/-- Membership in the team. -/
theorem mem_tm {R : PhaseRun tkRule w k} {T : ℕ} {h i : Fin k} : i ∈ tm R T h ↔ Tm R T h i := by
  simp [tm]

/-- The rank of `i` in the team of `h`. -/
noncomputable def rk (R : PhaseRun tkRule w k) (T : ℕ) (h i : Fin k) : ℕ :=
  ((tm R T h).filter fun a => R.lab a < R.lab i).card

/-- The missing port of the head `h` in slot 2. -/
def ms (R : PhaseRun tkRule w k) (T : ℕ) (h : Fin k) : ℕ :=
  miss (al R (T + 1) h) (ag R (T + 1) h)

/-- The head `h` sends its team out in slot 2. -/
def Run (R : PhaseRun tkRule w k) (T : ℕ) (h : Fin k) : Prop :=
  Act R T h ∧ ¬ (ms R T h ≠ 0 ∨ (rc R T h).chk = w.G.degree (R.pos T h))

/-- `i` explores the port `chk + 1 + rk` for the head `h`. -/
def Ex (R : PhaseRun tkRule w k) (T : ℕ) (h i : Fin k) : Prop :=
  Run R T h ∧ Tm R T h i ∧ (rc R T h).chk + 1 + rk R T h i ≤ w.G.degree (R.pos T h)

/-- Slot 1 for one agent. -/
theorem sl1 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (i : Fin k) :
    ((rc R (T + 1) i).hlp = (rc R T i).hlp ∧ (rc R (T + 1) i).nxt = (rc R T i).nxt ∧
      (rc R (T + 1) i).chk = (rc R T i).chk ∧ (rc R (T + 1) i).pdone = (rc R T i).pdone) ∧
    ((Se R T i ∧ (rc R T i).hlp ≠ 0 ∧ (rc R (T + 1) i).away = true ∧
        Lead w (R.pos T i) (rc R T i).hlp (R.pos (T + 1) i) ∧
        Lead w (R.pos (T + 1) i) (rc R (T + 1) i).entry (R.pos T i)) ∨
      (¬ (Se R T i ∧ (rc R T i).hlp ≠ 0) ∧ (rc R (T + 1) i).away = false ∧
        R.pos (T + 1) i = R.pos T i)) := by
  obtain ⟨hc, -, ha, -⟩ := hI.rest.calm i
  have hco : co R T i = slot1 (ag R T i) := by
    have : (ag R T i).2.clk % 9 = 1 := by show (rc R T i).clk % 9 = 1; rw [hc]; exact h9
    simp [co, core, this]
  by_cases h : Se R T i ∧ (rc R T i).hlp ≠ 0
  · have : co R T i = ({ tick (rc R T i) with away := true }, (rc R T i).hlp) := by
      rw [hco]; unfold slot1; rw [ite_eq_left ⟨(isS_ag R).mpr h.1, h.2⟩]; rfl
    obtain ⟨u, hu⟩ := exists_lead h.2 (hI.bd i h.1).hlp
    obtain ⟨e, e1, e2, e3⟩ := step_go R (hI.ne3 i) this hu
    rw [e1, e2]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨h.1, h.2, rfl, hu, e3⟩⟩
  · have : co R T i = (tick (rc R T i), 0) := by
      rw [hco]; unfold slot1
      rw [ite_eq_right (fun h' => h ⟨(isS_ag R).mp h'.1, h'.2⟩)]; rfl
    obtain ⟨e1, e2⟩ := step_stay R (hI.ne3 i) this
    rw [e1, e2]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨h, ha, rfl⟩⟩

/-- A settler at home in slot 2 is no helper. -/
theorem ho1 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {i : Fin k}
    (h : Ho R (T + 1) i) : Se R T i ∧ (rc R T i).hlp = 0 ∧ R.pos (T + 1) i = R.pos T i := by
  have hs : Se R T i := by
    have := h.1; unfold Se at this ⊢; rw [← (run_slot1 R hI h9).1.role]; exact this
  rcases (sl1 R hI h9 i).2 with ⟨-, -, h1, -⟩ | ⟨h1, -, h2⟩
  · rw [h.2] at h1; simp at h1
  · exact ⟨hs, by by_contra h3; exact h1 ⟨hs, h3⟩, h2⟩

/-- An active head stays at home in slot 1. -/
theorem act1 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hA : Act R T h) : Ho R (T + 1) h ∧ R.pos (T + 1) h = R.pos T h := by
  rcases (sl1 R hI h9 h).2 with ⟨-, h1, -⟩ | ⟨-, h1, h2⟩
  · exact absurd hA.2.2 h1
  · exact ⟨⟨by unfold Se; rw [(run_slot1 R hI h9).1.role]; exact hA.1.1, h1⟩, h2⟩

/-- An active head is in its team. -/
theorem act_tm (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hA : Act R T h) : Tm R T h h := ⟨(act1 R hI h9 hA).2, Or.inr (Or.inl rfl)⟩

/-- The settler that the team of an active head reads. -/
theorem act_psi (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h i : Fin k}
    (hA : Act R T h) (hi : R.pos (T + 1) i = R.pos T h) :
    psi (al R (T + 1) i) = some (ag R (T + 1) h) := by
  obtain ⟨h1, h2⟩ := act1 R hI h9 hA
  refine psi_eq R (h2.trans hi.symm) h1 fun a ha hoa => ?_
  obtain ⟨a1, -, a3⟩ := ho1 R hI h9 hoa
  exact hI.rest.inj a h a1 hA.1.1 (by rw [← a3, ha, h2])

/-- A read settler that probes is an active head. -/
theorem psi_act (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {i : Fin k}
    {s : Ag} (hs : psi (al R (T + 1) i) = some s) (hp : probing s.2 = true) :
    ∃ h, Act R T h ∧ s = ag R (T + 1) h ∧ R.pos (T + 1) i = R.pos T h := by
  obtain ⟨h, h1, rfl, h2⟩ := psi_some R hs
  obtain ⟨a1, a2, a3⟩ := ho1 R hI h9 h2
  have hP := (run_slot1 R hI h9).1
  obtain ⟨b1, b2, b3⟩ := probing_iff.mp hp
  have b1 : (rc R T h).head = true := (hP.head h).symm.trans b1
  have b2 : (rc R T h).pass = 1 := (fr_get (hP.fr h) St.pass fun _ => rfl).symm.trans b2
  have b3 : (rc R T h).pdone = false := (sl1 R hI h9 h).1.2.2.2.symm.trans b3
  exact ⟨h, ⟨⟨a1, b1⟩, probing_iff.mpr ⟨b1, b2, b3⟩, a2⟩, rfl, by rw [← h1, a3]⟩

/-- The filter of the team, read from the list. -/
theorem tm_iff (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h i : Fin k}
    (hi : R.pos (T + 1) i = R.pos T h) :
    (isZ (ag R (T + 1) i) || (ag R (T + 1) i).1 == (ag R (T + 1) h).1 ||
      (awayS (ag R (T + 1) i) && same (ag R (T + 1) i) (ag R (T + 1) h))) = true ↔ Tm R T h i := by
  have hP := (run_slot1 R hI h9).1
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, isZ_ag, awayS_ag, same_ag, hP.gp, hP.gp,
    hP.role, beq_iff_eq]
  have e1 : (rc R T i).role ≤ 1 ↔ Zo R T i := by
    rcases hI.rest.role i with h | h
    · unfold Se at h; unfold Zo; omega
    · exact ⟨fun _ => h, fun h => h.le⟩
  have e2 : (ag R (T + 1) i).1 = (ag R (T + 1) h).1 ↔ i = h :=
    ⟨fun h => ag_inj R h, fun h => by rw [h]⟩
  have e3 : (Se R (T + 1) i ∧ (rc R (T + 1) i).away = true) ↔ (Se R T i ∧ (rc R T i).hlp ≠ 0) := by
    have hs : Se R (T + 1) i ↔ Se R T i := by unfold Se; rw [hP.role]
    rw [hs]
    rcases (sl1 R hI h9 i).2 with ⟨a, b, c, -⟩ | ⟨a, b, -⟩
    · simp [a, b, c]
    · simp only [b]
      exact ⟨fun h => absurd h.2 (by simp), fun h => absurd h a⟩
  rw [e1, e2, e3]
  unfold Tm
  constructor
  · rintro ((h | h) | h)
    · exact ⟨hi, Or.inl h⟩
    · exact ⟨hi, Or.inr (Or.inl h)⟩
    · exact ⟨hi, Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)⟩
  · rintro ⟨-, h | h | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- The rank, read from the list. -/
theorem rank_eq (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h i : Fin k}
    (hi : R.pos (T + 1) i = R.pos T h) :
    rank (al R (T + 1) i) (ag R (T + 1) h) (ag R (T + 1) i) = rk R T h i := by
  unfold rank rk
  rw [al_card]
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter, mem_tm]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Bool.and_eq_true] at h2
    exact ⟨(tm_iff R hI h9 (h1.trans hi)).mp h2.1, of_decide_eq_true h2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1.trans hi.symm, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(tm_iff R hI h9 h1.1).mpr h1, decide_eq_true h2⟩

/-- The entry ports of the helpers at an active head. -/
theorem mem_helpers (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hA : Act R T h) {p : ℕ} :
    p ∈ (((al R (T + 1) h).filter fun a => awayS a && same a (ag R (T + 1) h)).map
      fun a => a.2.entry) ↔
    ∃ a, Se R T a ∧ (rc R T a).hlp ≠ 0 ∧ gp R T a = gp R T h ∧ R.pos (T + 1) a = R.pos T h ∧
      (rc R (T + 1) a).entry = p := by
  have hP := (run_slot1 R hI h9).1
  have hh := (act1 R hI h9 hA).2
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_al R).mp hx
    have h1 := (awayS_ag R).mp h1
    have h2 := (same_ag R).mp h2
    rw [hP.gp, hP.gp] at h2
    rcases (sl1 R hI h9 a).2 with ⟨b1, b2, -⟩ | ⟨-, b1, -⟩
    · exact ⟨a, b1, b2, h2, ha.trans hh, rfl⟩
    · rw [b1] at h1; simp at h1
  · rintro ⟨a, h1, h2, h3, h4, rfl⟩
    refine ⟨ag R (T + 1) a, ⟨(mem_al R).mpr ⟨a, h4.trans hh.symm, rfl⟩, (awayS_ag R).mpr ⟨?_, ?_⟩,
      (same_ag R).mpr (by rw [hP.gp, hP.gp, h3])⟩, rfl⟩
    · unfold Se; rw [hP.role]; exact h1
    · rcases (sl1 R hI h9 a).2 with ⟨-, -, b, -⟩ | ⟨b, -⟩
      · exact b
      · exact absurd ⟨h1, h2⟩ b

/-- If no port is missing, every checked port has a helper. -/
theorem ms_zero (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hA : Act R T h) (h0 : ms R T h = 0) {p : ℕ} (hp0 : p ≠ 0) (hp : p ≤ (rc R T h).chk) :
    ∃ a, Se R T a ∧ (rc R T a).hlp ≠ 0 ∧ gp R T a = gp R T h ∧ R.pos (T + 1) a = R.pos T h ∧
      (rc R (T + 1) a).entry = p := by
  refine (mem_helpers R hI h9 hA).mp (firstMiss_zero h0 hp0 ?_)
  show p ≤ (rc R (T + 1) h).chk
  rw [(sl1 R hI h9 h).1.2.2.1]
  exact hp

/-- The settler behind the missing port is in another group. -/
theorem ms_ne (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (hQ : PI R T)
    {h j : Fin k} (hA : Act R T h) (hn : Nb R T h (ms R T h) j) : gp R T j ≠ gp R T h := by
  intro hg
  have hl := nb_lead R hn
  have hle : ms R T h ≤ (rc R T h).chk := by
    have := miss_le (al R (T + 1) h) (ag R (T + 1) h)
    exact this.trans (sl1 R hI h9 h).1.2.2.1.le
  have hL := (hQ.kk h j _ hA.1 hA.2.1 hn hg).mp hle
  rcases (sl1 R hI h9 j).2 with ⟨a, b, c, d, e⟩ | ⟨a, -⟩
  · have hp := d.unique hL
    rw [hp] at e
    have he := lead_inj e hl
    exact firstMiss_ne (c := (ag R (T + 1) h).2.chk) hl.1
      ((mem_helpers R hI h9 hA).mpr ⟨j, a, b, hg, hp, he⟩)
  · exact a ⟨hn.2.1, hL.1⟩

/-- The team has more members than there are checked ports. -/
theorem tm_large (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hR : Run R T h) : (rc R T h).chk + 1 ≤ (tm R T h).card := by
  classical
  have h0 : ms R T h = 0 := by by_contra h; exact hR.2 (Or.inl h)
  have hmem : h ∈ tm R T h := mem_tm.mpr (act_tm R hI h9 hR.1)
  have hsub : Finset.Icc 1 (rc R T h).chk ⊆
      ((tm R T h).erase h).image fun a => (rc R (T + 1) a).entry := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := ms_zero R hI h9 hR.1 h0 (p := p) (by omega) hp.2
    refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨?_, mem_tm.mpr
      ⟨a4, Or.inr (Or.inr ⟨a1, a2, a3⟩)⟩⟩, a5⟩
    rintro rfl
    exact a2 hR.1.2.2
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_erase_of_mem hmem] at h1
  have := Finset.card_pos.mpr ⟨h, hmem⟩
  omega

/-- Slot 2 for one agent: nobody's team or a head that stops; an explorer; an idle member. -/
theorem sl2 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (i : Fin k) :
    (rc R (T + 2) i).chk = (rc R T i).chk ∧
    (((rc R (T + 2) i).xp = 0 ∧ (Se R T i → (rc R (T + 2) i).hlp = 0 ∧ (rc R (T + 2) i).away =
        false) ∧
        (∀ h, Run R T h → ¬ Tm R T h i) ∧
        ((Act R T i ∧ ¬ Run R T i ∧ (rc R (T + 2) i).pdone = true ∧ (rc R (T + 2) i).nxt =
            ms R T i) ∨
          (¬ Act R T i ∧ (rc R (T + 2) i).pdone = (rc R T i).pdone ∧
            (rc R (T + 2) i).nxt = (rc R T i).nxt))) ∨
      ((rc R (T + 2) i).hlp = (rc R T i).hlp ∧ (rc R (T + 2) i).pdone = (rc R T i).pdone ∧
        (rc R (T + 2) i).nxt = (rc R T i).nxt ∧ ∃ h, Run R T h ∧ Tm R T h i ∧
        (i ≠ h → Se R T i → (rc R (T + 2) i).away = true) ∧
        ((Ex R T h i ∧ (Se R T i → (rc R (T + 2) i).away = true) ∧
            (rc R (T + 2) i).xp = (rc R T h).chk + 1 + rk R T h i ∧
            gp R T h = toLex ((rc R (T + 2) i).xl, (rc R (T + 2) i).xb) ∧
            Lead w (R.pos T h) ((rc R T h).chk + 1 + rk R T h i) (R.pos (T + 2) i) ∧
            Lead w (R.pos (T + 2) i) (rc R (T + 2) i).entry (R.pos T h)) ∨
          (¬ Ex R T h i ∧ (rc R (T + 2) i).xp = 0)))) := by
  have hP := (run_slot1 R hI h9).1
  have hr3 : (rc R (T + 1) i).role ≠ 3 := by rw [hP.role]; exact hI.ne3 i
  obtain ⟨⟨f1, f2, f3, f4⟩, hpos⟩ := sl1 R hI h9 i
  have hco : co R (T + 1) i =
      slot2 (w.G.degree (R.pos (T + 1) i)) (ag R (T + 1) i) (al R (T + 1) i) := by
    have : (ag R (T + 1) i).2.clk % 9 = 2 := by
      show (rc R (T + 1) i).clk % 9 = 2; rw [hP.clk]; omega
    simp [co, core, this]
  have hSe : Se R (T + 1) i ↔ Se R T i := by unfold Se; rw [hP.role]
  have hpre : (prep2 (ag R (T + 1) i)).chk = (rc R T i).chk ∧ (prep2 (ag R (T + 1) i)).xp = 0 ∧
      (prep2 (ag R (T + 1) i)).hlp = (rc R T i).hlp ∧ (prep2 (ag R (T + 1) i)).nxt =
          (rc R T i).nxt ∧
      (prep2 (ag R (T + 1) i)).pdone = (rc R T i).pdone ∧
      (prep2 (ag R (T + 1) i)).away = (rc R (T + 1) i).away := by
    unfold prep2
    split <;> exact ⟨f3, rfl, f1, f2, f4, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hpre
  -- an agent that leaves
  have out : co R (T + 1) i = leave2 (ag R (T + 1) i) (prep2 (ag R (T + 1) i)) →
      (rc R (T + 2) i).chk = (rc R T i).chk ∧ (rc R (T + 2) i).xp = 0 ∧
      (Se R T i → (rc R (T + 2) i).hlp = 0 ∧ (rc R (T + 2) i).away = false) ∧
      (rc R (T + 2) i).pdone = (rc R T i).pdone ∧ (rc R (T + 2) i).nxt = (rc R T i).nxt := by
    intro hc
    have F : ∀ {α : Type} (f : St → α), (∀ s e, f { s with entry := e } = f s) →
        f (rc R (T + 2) i) = f (leave2 (ag R (T + 1) i) (prep2 (ag R (T + 1) i))).1 := by
      intro α f hf
      rw [← hc]; exact fld R hr3 f hf
    rw [F St.chk fun _ _ => rfl, F St.xp fun _ _ => rfl, F St.hlp fun _ _ => rfl,
      F St.away fun _ _ => rfl, F St.pdone fun _ _ => rfl, F St.nxt fun _ _ => rfl]
    unfold leave2
    split
    · exact ⟨g1, g2, fun _ => ⟨rfl, rfl⟩, g5, g4⟩
    · rename_i ha
      refine ⟨g1, g2, fun hs => ?_, g5, g4⟩
      have ha : (rc R (T + 1) i).away = false := by
        by_contra h
        exact ha ((awayS_ag R).mpr ⟨hSe.mpr hs, by simpa using h⟩)
      have hh := (ho1 R hI h9 ⟨hSe.mpr hs, ha⟩).2.1
      exact ⟨g3.trans hh, g6.trans ha⟩
  by_cases hT : ∃ h, Act R T h ∧ Tm R T h i
  · obtain ⟨h, hA, hm⟩ := hT
    have hps := act_psi R hI h9 hA hm.1
    have hAu : ∀ h', Act R T h' → Tm R T h' i → h' = h := fun h' a b =>
      hI.rest.inj h' h a.1.1 hA.1.1 (b.1.symm.trans hm.1)
    have hprh : probing (ag R (T + 1) h).2 = true := by
      obtain ⟨b1, b2, b3⟩ := probing_iff.mp hA.2.1
      refine probing_iff.mpr ⟨(hP.head h).trans b1, ?_, (sl1 R hI h9 h).1.2.2.2.trans b3⟩
      exact (fr_get (hP.fr h) St.pass fun _ => rfl).trans b2
    have hsm : (isZ (ag R (T + 1) i) || same (ag R (T + 1) i) (ag R (T + 1) h)) = true := by
      rw [Bool.or_eq_true, isZ_ag, same_ag, hP.gp, hP.gp, hP.role]
      rcases hm.2 with h1 | h1 | h1
      · exact Or.inl h1.le
      · exact Or.inr (by rw [h1])
      · exact Or.inr h1.2.2
    have hms : miss (al R (T + 1) i) (ag R (T + 1) h) = ms R T h := by
      unfold ms
      rw [al_congr R (hm.1.trans (act1 R hI h9 hA).2.symm)]
    have hck : (ag R (T + 1) h).2.chk = (rc R T h).chk := (sl1 R hI h9 h).1.2.2.1
    unfold slot2 at hco
    rw [hps] at hco
    simp only [hprh, hsm, Bool.and_self, Bool.true_eq_false, ↓reduceIte, hms, hck, hm.1,
      rank_eq R hI h9 hm.1] at hco
    by_cases hst : ms R T h ≠ 0 ∨ (rc R T h).chk = w.G.degree (R.pos T h)
    · have hnR : ∀ h', Run R T h' → ¬ Tm R T h' i := fun h' a b => by
        rw [hAu h' a.1 b] at a; exact a.2 hst
      rw [ite_eq_left hst] at hco
      by_cases hih : i = h
      · subst hih
        rw [ite_eq_left ((home_ag R).mpr (act1 R hI h9 hA).1)] at hco
        have e := (step_stay R hr3 hco).1
        have e : rc R (T + 2) i = _ := e
        rw [e]
        exact ⟨g1, Or.inl ⟨g2, fun _ => ⟨g3.trans hA.2.2, g6.trans (act1 R hI h9 hA).1.2⟩, hnR,
          Or.inl ⟨hA, fun h => h.2 hst, rfl, rfl⟩⟩⟩
      · have hnh : ¬ home (ag R (T + 1) i) = true := by
          intro hx
          obtain ⟨a1, -, a3⟩ := ho1 R hI h9 ((home_ag R).mp hx)
          exact hih (hI.rest.inj i h a1 hA.1.1 (a3.symm.trans hm.1))
        rw [ite_eq_right hnh] at hco
        obtain ⟨o1, o2, o3, o4, o5⟩ := out hco
        refine ⟨o1, Or.inl ⟨o2, o3, hnR, Or.inr ⟨fun hAi => hih ?_, o4, o5⟩⟩⟩
        exact hAu i hAi (act_tm R hI h9 hAi)
    · have hR : Run R T h := ⟨hA, hst⟩
      rw [ite_eq_right hst] at hco
      have haw : i ≠ h → Se R T i → (rc R (T + 1) i).away = true := by
        intro hne hs
        rcases hpos with ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩
        · exact h1
        · obtain ⟨a1, -, a3⟩ := ho1 R hI h9 ⟨hSe.mpr hs, h1⟩
          exact absurd (hI.rest.inj i h a1 hA.1.1 (a3.symm.trans hm.1)) hne
      by_cases hle : (rc R T h).chk + 1 + rk R T h i ≤ w.G.degree (R.pos T h)
      · rw [ite_eq_left hle] at hco
        obtain ⟨u, hu⟩ := exists_lead (v := R.pos T h) (p := (rc R T h).chk + 1 + rk R T h i)
          (by omega) hle
        obtain ⟨e, e1, e2, e3⟩ := step_go R hr3 hco (hm.1.symm ▸ hu)
        have e1 : rc R (T + 2) i = _ := e1
        have e2 : R.pos (T + 2) i = u := e2
        rw [e1, e2]
        rw [hm.1] at e3
        have hS : Se R T i → ((prep2 (ag R (T + 1) i)).away || isS (ag R (T + 1) i)) = true :=
          fun hs => by rw [(isS_ag R).mpr (hSe.mpr hs), Bool.or_true]
        exact ⟨g1, Or.inr ⟨g3, g5, g4, h, hR, hm, fun _ => hS,
          Or.inl ⟨⟨hR, hm, hle⟩, hS, rfl, (hP.gp h).symm, hu, e3⟩⟩⟩
      · rw [ite_eq_right hle] at hco
        have e : rc R (T + 2) i = _ := (step_stay R hr3 hco).1
        rw [e]
        exact ⟨g1, Or.inr ⟨g3, g5, g4, h, hR, hm, fun hne hs => g6.trans (haw hne hs),
          Or.inr ⟨fun h => hle h.2.2, g2⟩⟩⟩
  · have hT : ∀ h, Act R T h → ¬ Tm R T h i := fun h a b => hT ⟨h, a, b⟩
    have hc : co R (T + 1) i = leave2 (ag R (T + 1) i) (prep2 (ag R (T + 1) i)) := by
      rw [hco]
      unfold slot2
      split
      · rfl
      · rename_i s hs
        split
        · rfl
        · rename_i hb
          exfalso
          rw [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true] at hb
          obtain ⟨h, hA, rfl, hp⟩ := psi_act R hI h9 hs hb.1
          refine hT h hA ⟨hp, ?_⟩
          rcases hI.rest.role i with hS | hZ
          · rcases hpos with ⟨-, h1, -⟩ | ⟨-, h1, h2⟩
            · rcases hb.2 with h3 | h3
              · have h3 := (isZ_ag R).mp h3
                rw [hP.role] at h3; unfold Se at hS; omega
              · rw [same_ag, hP.gp, hP.gp] at h3
                exact Or.inr (Or.inr ⟨hS, h1, h3⟩)
            · exact Or.inr (Or.inl (hI.rest.inj i h hS hA.1.1 (h2.symm.trans hp)))
          · exact Or.inl hZ
    obtain ⟨o1, o2, o3, o4, o5⟩ := out hc
    exact ⟨o1, Or.inl ⟨o2, o3, fun h a => hT h a.1,
      Or.inr ⟨fun hAi => hT i hAi (act_tm R hI h9 hAi), o4, o5⟩⟩⟩

/-- The positions before slot 3. -/
theorem pr3 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) :
    Pr R T (T + 2) ∧ ∀ i, J3 w (R.pos T i) (R.pos (T + 2) i) (rc R (T + 2) i) := by
  obtain ⟨p2, j2⟩ := run_slot1 R hI h9
  exact run_slot2 R hI (by omega) p2 j2

/-- The positions before slot 4. -/
theorem pr4 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) :
    Pr R T (T + 3) ∧ ∀ i, J4 w (R.pos T i) (R.pos (T + 3) i) (rc R (T + 3) i) := by
  obtain ⟨p3, j3⟩ := pr3 R hI h9
  exact run_slot3 R hI (by omega) p3 j3

/-- A settler at home before slot 3 is at its home. -/
theorem ho2 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {i : Fin k}
    (h : Ho R (T + 2) i) : Se R T i ∧ R.pos (T + 2) i = R.pos T i := by
  obtain ⟨p3, j3⟩ := pr3 R hI h9
  have h1 := h.1
  have h2 := h.2
  unfold Se at h1
  refine ⟨by unfold Se; rw [← p3.role]; exact h1, ?_⟩
  rcases j3 i with h | h | h | h | h | h
  · omega
  · omega
  · exact h.2.2.2
  all_goals rw [h2] at h; simp at h

/-- Slot 3 for one agent. -/
theorem sl3 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (i : Fin k) :
    ((rc R (T + 3) i).chk = (rc R (T + 2) i).chk ∧ (rc R (T + 3) i).pdone = (rc R (T + 2) i).pdone ∧
      (rc R (T + 3) i).nxt = (rc R (T + 2) i).nxt ∧ (rc R (T + 3) i).xp = (rc R (T + 2) i).xp) ∧
    ((rc R (T + 2) i).xp ≠ 0 → (rc R (T + 3) i).hlp = (rc R (T + 2) i).hlp ∧
      (∀ x, Lead w (R.pos (T + 2) i) (rc R (T + 2) i).entry x → R.pos (T + 3) i = x) ∧
      ((rc R (T + 3) i).found = true ↔ ∃ j, Ho R (T + 2) j ∧ R.pos (T + 2) j = R.pos (T + 2) i ∧
        gp R T j = toLex ((rc R (T + 2) i).xl, (rc R (T + 2) i).xb))) ∧
    ((rc R (T + 2) i).xp = 0 → (∃ a, R.pos (T + 2) a = R.pos (T + 2) i ∧ (rc R (T + 2) a).xp ≠ 0 ∧
        gp R T i = toLex ((rc R (T + 2) a).xl, (rc R (T + 2) a).xb) ∧ Ho R (T + 2) i ∧
        (rc R (T + 3) i).hlp = (rc R (T + 2) a).entry) ∨
      ((rc R (T + 3) i).hlp = (rc R (T + 2) i).hlp ∧ ¬ (Ho R (T + 2) i ∧
        ∃ a, R.pos (T + 2) a = R.pos (T + 2) i ∧ (rc R (T + 2) a).xp ≠ 0 ∧
        gp R T i = toLex ((rc R (T + 2) a).xl, (rc R (T + 2) a).xb)))) := by
  obtain ⟨hP, -⟩ := pr3 R hI h9
  have hr3 : (rc R (T + 2) i).role ≠ 3 := by rw [hP.role]; exact hI.ne3 i
  have hco : co R (T + 2) i = slot3 (ag R (T + 2) i) (al R (T + 2) i) := by
    have : (ag R (T + 2) i).2.clk % 9 = 3 := by
      show (rc R (T + 2) i).clk % 9 = 3; rw [hP.clk]; omega
    simp [co, core, this]
  have F : ∀ {α : Type} (f : St → α), (∀ s e, f { s with entry := e } = f s) →
      f (rc R (T + 3) i) = f (co R (T + 2) i).1 := fun f hf => fld R hr3 f hf
  have eqg : ∀ (j : Fin k) (x y : ℕ), ((ag R (T + 2) j).2.gl == x && (ag R (T + 2) j).2.gb == y) =
      true ↔ gp R T j = toLex (x, y) := by
    intro j x y
    rw [← hP.gp j]
    simp [ag, gp]
  refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
  · rw [F St.chk fun _ _ => rfl, F St.pdone fun _ _ => rfl, F St.nxt fun _ _ => rfl,
      F St.xp fun _ _ => rfl, hco]
    rcases slot3_cases (ag R (T + 2) i) (al R (T + 2) i) with ⟨-, f, h⟩ | ⟨-, -, a, -, -, h⟩ | ⟨-,
        h⟩
    all_goals rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold slot3 at hco
    rw [ite_eq_left (show (ag R (T + 2) i).2.xp ≠ 0 from hx)] at hco
    refine ⟨by rw [F St.hlp fun _ _ => rfl, hco]; rfl, fun x hl => ?_, ?_⟩
    · obtain ⟨-, -, e, -⟩ := step_go R hr3 hco hl
      exact e
    · rw [F St.found fun _ _ => rfl, hco]
      show Option.any _ _ = true ↔ _
      constructor
      · intro h
        cases hs : psi (al R (T + 2) i) with
        | none => rw [hs] at h; simp at h
        | some s =>
          rw [hs] at h
          obtain ⟨j, hj, rfl, hh⟩ := psi_some R hs
          exact ⟨j, hh, hj, (eqg j _ _).mp h⟩
      · rintro ⟨j, hh, hj, hg⟩
        rw [psi_eq R hj hh fun a ha hoa => ?_]
        · exact (eqg j _ _).mpr hg
        · obtain ⟨a1, a2⟩ := ho2 R hI h9 hoa
          obtain ⟨b1, b2⟩ := ho2 R hI h9 hh
          exact hI.rest.inj a j a1 b1 (by rw [← a2, ha, b2])
  · unfold slot3 at hco
    rw [ite_eq_right (show ¬ (ag R (T + 2) i).2.xp ≠ 0 from fun h => h hx)] at hco
    have eqg' : ∀ (a : Fin k), ((ag R (T + 2) a).2.xp != 0 &&
        ((ag R (T + 2) a).2.xl == (ag R (T + 2) i).2.gl &&
          (ag R (T + 2) a).2.xb == (ag R (T + 2) i).2.gb)) = true ↔ (rc R (T + 2) a).xp ≠ 0 ∧
        gp R T i = toLex ((rc R (T + 2) a).xl, (rc R (T + 2) a).xb) := by
      intro a
      rw [← hP.gp i]
      rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, beq_iff_eq]
      unfold gp
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by rw [show (rc R (T + 2) a).xl = _ from h2, show (rc R (T + 2) a).xb =
            _ from h3]; rfl⟩
      · rintro ⟨h1, h2⟩
        have h2 := congrArg ofLex h2
        exact ⟨h1, (congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
    by_cases hh : home (ag R (T + 2) i) = true
    · rw [ite_eq_left hh] at hco
      have hh := (home_ag R).mp hh
      cases hf : (al R (T + 2) i).find? fun a => a.2.xp != 0 &&
          (a.2.xl == (ag R (T + 2) i).2.gl && a.2.xb == (ag R (T + 2) i).2.gb) with
      | none =>
        rw [hf] at hco
        right
        refine ⟨by rw [F St.hlp fun _ _ => rfl, hco]; rfl, ?_⟩
        rintro ⟨-, a, ha, h1⟩
        exact List.find?_eq_none.mp hf _ ((mem_al R).mpr ⟨a, ha, rfl⟩) ((eqg' a).mpr h1)
      | some b =>
        rw [hf] at hco
        obtain ⟨a, ha, rfl⟩ := (mem_al R).mp (List.mem_of_find?_eq_some hf)
        have hf' := List.find?_some hf
        obtain ⟨h1, h2⟩ := (eqg' a).mp hf'
        exact Or.inl ⟨a, ha, h1, h2, hh, by rw [F St.hlp fun _ _ => rfl, hco]; rfl⟩
    · rw [ite_eq_right hh] at hco
      exact Or.inr ⟨by rw [F St.hlp fun _ _ => rfl, hco]; rfl, fun h => hh ((home_ag R).mpr h.1)⟩

/-- Slot 4 for one agent. -/
theorem sl4 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (i : Fin k) :
    (rc R (T + 4) i).hlp = (rc R (T + 3) i).hlp ∧
    (probing (rc R (T + 3) i) = false → (rc R (T + 4) i).pdone = (rc R (T + 3) i).pdone ∧
      (rc R (T + 4) i).nxt = (rc R (T + 3) i).nxt) ∧
    (Se R T i → probing (rc R (T + 3) i) = true → R.pos (T + 3) i = R.pos T i ∧
      (rc R (T + 4) i).chk = min (w.G.degree (R.pos T i)) ((rc R (T + 3) i).chk +
        (Finset.univ.filter fun a => R.pos (T + 3) a = R.pos T i ∧ (rc R (T + 3) a).xp ≠ 0).card) ∧
      (((rc R (T + 4) i).pdone = true ∧ ∃ b, R.pos (T + 3) b = R.pos T i ∧ (rc R (T + 3) b).xp ≠ 0 ∧
          (rc R (T + 3) b).found = false ∧ (rc R (T + 4) i).nxt = (rc R (T + 3) b).xp) ∨
        ((rc R (T + 4) i).pdone = false ∧ ∀ b, R.pos (T + 3) b = R.pos T i →
          (rc R (T + 3) b).xp ≠ 0 → (rc R (T + 3) b).found = true))) := by
  obtain ⟨hP, hJ⟩ := pr4 R hI h9
  have hr3 : (rc R (T + 3) i).role ≠ 3 := by rw [hP.role]; exact hI.ne3 i
  have hco : co R (T + 3) i =
      slot4 (w.G.degree (R.pos (T + 3) i)) (ag R (T + 3) i) (al R (T + 3) i) := by
    have : (ag R (T + 3) i).2.clk % 9 = 4 := by
      show (rc R (T + 3) i).clk % 9 = 4; rw [hP.clk]; omega
    simp [co, core, this]
  have F : ∀ {α : Type} (f : St → α), (∀ s e, f { s with entry := e } = f s) →
      f (rc R (T + 4) i) = f (co R (T + 3) i).1 := fun f hf => fld R hr3 f hf
  refine ⟨?_, fun hp => ?_, fun hs hp => ?_⟩
  · rw [F St.hlp fun _ _ => rfl, hco]
    unfold slot4
    split
    · split <;> rfl
    · split <;> rfl
  · rw [F St.pdone fun _ _ => rfl, F St.nxt fun _ _ => rfl, hco]
    unfold slot4
    have hnp : ¬ (isS (ag R (T + 3) i) = true ∧ probing (ag R (T + 3) i).2 = true) := fun h => by
      have h2 : probing (rc R (T + 3) i) = true := h.2
      rw [hp] at h2
      simp at h2
    rw [ite_eq_right hnp]
    split <;> exact ⟨rfl, rfl⟩
  · have hs3 : Se R (T + 3) i := by unfold Se; rw [hP.role]; exact hs
    have hpos : R.pos (T + 3) i = R.pos T i := by
      have hs3 : (rc R (T + 3) i).role = 2 := hs3
      rcases (hJ i).2 with h | h | h | h
      · omega
      · exact h.2.2
      · exact h.2.2.2
      · rw [hp] at h; simp at h
    refine ⟨hpos, ?_⟩
    unfold slot4 at hco
    rw [ite_eq_left (show isS (ag R (T + 3) i) = true ∧ probing (ag R (T + 3) i).2 = true from
      ⟨(isS_ag R).mpr hs3, hp⟩), al_card, hpos] at hco
    have hcard : (Finset.univ.filter fun a => R.pos (T + 3) a = R.pos T i ∧
        ((ag R (T + 3) a).2.xp != 0) = true) =
        Finset.univ.filter fun a => R.pos (T + 3) a = R.pos T i ∧ (rc R (T + 3) a).xp ≠ 0 := by
      ext a; simp [ag]
    rw [hcard] at hco
    have hpd : (rc R (T + 3) i).pdone = false := (probing_iff.mp hp).2.2
    cases hk : pick (fun x y => decide (x.2.xp < y.2.xp))
        ((al R (T + 3) i).filter fun a => a.2.xp != 0 && !a.2.found) with
    | none =>
      rw [hk] at hco
      rw [F St.chk fun _ _ => rfl, F St.pdone fun _ _ => rfl, hco]
      refine ⟨rfl, Or.inr ⟨hpd, fun b hb hx => ?_⟩⟩
      by_contra hf
      have hm : ag R (T + 3) b ∈ (al R (T + 3) i).filter fun a => a.2.xp != 0 && !a.2.found :=
        List.mem_filter.mpr ⟨(mem_al R).mpr ⟨b, hb.trans hpos.symm, rfl⟩, by
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
          exact ⟨hx, Bool.eq_false_iff.mpr hf⟩⟩
      rw [pick_none hk] at hm
      simp at hm
    | some b =>
      rw [hk] at hco
      rw [F St.chk fun _ _ => rfl, F St.pdone fun _ _ => rfl, F St.nxt fun _ _ => rfl, hco]
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (pick_mem hk)
      obtain ⟨a, ha, rfl⟩ := (mem_al R).mp h1
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h2
      exact ⟨rfl, Or.inl ⟨rfl, a, ha.trans hpos, h2.1, h2.2, rfl⟩⟩

/-! ## The probe of one unit -/

/-- An explorer: where it goes and what it reads. -/
theorem ex2 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h i : Fin k}
    (hE : Ex R T h i) : (rc R (T + 2) i).xp = (rc R T h).chk + 1 + rk R T h i ∧
      gp R T h = toLex ((rc R (T + 2) i).xl, (rc R (T + 2) i).xb) ∧
      Lead w (R.pos T h) ((rc R T h).chk + 1 + rk R T h i) (R.pos (T + 2) i) ∧
      Lead w (R.pos (T + 2) i) (rc R (T + 2) i).entry (R.pos T h) := by
  rcases (sl2 R hI h9 i).2 with ⟨-, -, h1, -⟩ | ⟨-, -, -, h', h1, h2, -, h3⟩
  · exact absurd hE.2.1 (h1 h hE.1)
  · have : h' = h := hI.rest.inj h' h h1.1.1.1 hE.1.1.1.1 (h2.1.symm.trans hE.2.1.1)
    subst this
    rcases h3 with ⟨-, -, h3⟩ | ⟨h3, -⟩
    · exact h3
    · exact absurd hE h3

/-- An agent with an explored port is an explorer. -/
theorem ex_of (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {i : Fin k}
    (hx : (rc R (T + 2) i).xp ≠ 0) : ∃ h, Ex R T h i := by
  rcases (sl2 R hI h9 i).2 with ⟨h1, -⟩ | ⟨-, -, -, h', -, -, -, ⟨h1, -⟩ | ⟨-, h1⟩⟩
  · exact absurd h1 hx
  · exact ⟨h', h1⟩
  · exact absurd h1 hx

/-- The explorers back at the node of a settler before slot 4 are those of this settler. -/
theorem ex3 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h i : Fin k}
    (hh : Se R T h) : (R.pos (T + 3) i = R.pos T h ∧ (rc R (T + 3) i).xp ≠ 0) ↔ Ex R T h i := by
  rw [(sl3 R hI h9 i).1.2.2.2]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h', hE⟩ := ex_of R hI h9 h2
    have := ((sl3 R hI h9 i).2.1 h2).2.1 _ (ex2 R hI h9 hE).2.2.2
    rwa [hI.rest.inj h h' hh hE.1.1.1.1 (h1.symm.trans this)]
  · intro hE
    obtain ⟨a, -, -, b⟩ := ex2 R hI h9 hE
    have h2 : (rc R (T + 2) i).xp ≠ 0 := by omega
    exact ⟨((sl3 R hI h9 i).2.1 h2).2.1 _ b, h2⟩

/-- The number of explorers. -/
theorem ex_card (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hR : Run R T h) :
    (Finset.univ.filter fun a => R.pos (T + 3) a = R.pos T h ∧ (rc R (T + 3) a).xp ≠ 0).card =
      min (tm R T h).card (w.G.degree (R.pos T h) - (rc R T h).chk) := by
  rw [← rk_card (tm R T h) R.lab R.hlab]
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter, ex3 R hI h9 hR.1.1.1]
  unfold Ex
  rw [mem_tm]
  constructor
  · rintro ⟨-, -, h2, h3⟩
    refine ⟨h2, ?_⟩
    have h3 : (rc R T h).chk + 1 + rk R T h a ≤ w.G.degree (R.pos T h) := h3
    show rk R T h a < _
    omega
  · rintro ⟨h2, h3⟩
    have h3 : rk R T h a < _ := h3
    exact ⟨Finset.mem_univ _, hR, h2, by omega⟩

/-- **The outcome of one unit of the probe**: the head stops with a missing port or with all ports
checked, or its team explores, or it was away as a helper. -/
theorem probe_res (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (hQ : PI R T)
    {h : Fin k} (hh : Hd R T h) (hp : probing (rc R T h) = true) :
    (Act R T h ∧ ¬ Run R T h ∧ (rc R (T + 4) h).pdone = true ∧ (rc R (T + 4) h).nxt = ms R T h) ∨
    (Run R T h ∧ (rc R (T + 4) h).chk =
        min (w.G.degree (R.pos T h)) ((rc R T h).chk + (tm R T h).card) ∧
      (((rc R (T + 4) h).pdone = true ∧ ∃ b, Ex R T h b ∧ (rc R (T + 3) b).found = false ∧
          (rc R (T + 4) h).nxt = (rc R T h).chk + 1 + rk R T h b) ∨
        ((rc R (T + 4) h).pdone = false ∧ ∀ b, Ex R T h b → (rc R (T + 3) b).found = true))) ∨
    (¬ Act R T h ∧ (rc R (T + 4) h).pdone = false ∧ (rc R (T + 4) h).chk = 0) := by
  obtain ⟨hP, -⟩ := pr4 R hI h9
  obtain ⟨b1, b2, b3⟩ := probing_iff.mp hp
  have hpr : (rc R (T + 3) h).pdone = false → probing (rc R (T + 3) h) = true := fun h1 =>
    probing_iff.mpr ⟨(hP.head h).trans b1, (fr_get (hP.fr h) St.pass fun _ => rfl).trans b2, h1⟩
  obtain ⟨c1, c2⟩ := sl2 R hI h9 h
  obtain ⟨⟨d1, d2, d3, d4⟩, -⟩ := sl3 R hI h9 h
  obtain ⟨-, e2, e3⟩ := sl4 R hI h9 h
  by_cases hA : Act R T h
  · by_cases hR : Run R T h
    · right; left
      have hpd : (rc R (T + 3) h).pdone = false := by
        rw [d2]
        rcases c2 with ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd (act_tm R hI h9 hA) (h1 h hR)
        · rw [h1]; exact b3
      obtain ⟨-, f1, f2⟩ := e3 hh.1 (hpr hpd)
      refine ⟨hR, ?_, ?_⟩
      · rw [f1, ex_card R hI h9 hR, d1, c1]
        omega
      · rcases f2 with ⟨g1, b, g2, g3, g4, g5⟩ | ⟨g1, g2⟩
        · have hE := (ex3 R hI h9 hh.1).mp ⟨g2, g3⟩
          refine Or.inl ⟨g1, b, hE, g4, ?_⟩
          rw [g5, (sl3 R hI h9 b).1.2.2.2, (ex2 R hI h9 hE).1]
        · refine Or.inr ⟨g1, fun b hE => ?_⟩
          have := (ex3 R hI h9 hh.1).mpr hE
          exact g2 b this.1 this.2
    · left
      rcases c2 with ⟨-, -, -, ⟨-, -, h1, h2⟩ | ⟨h1, -⟩⟩ | ⟨-, -, -, h', h1, h2, -⟩
      · have hf : probing (rc R (T + 3) h) = false := by
          by_contra hx
          have := (probing_iff.mp (by simpa using hx)).2.2
          rw [d2, h1] at this; simp at this
        obtain ⟨f1, f2⟩ := e2 hf
        exact ⟨hA, hR, by rw [f1, d2, h1], by rw [f2, d3, h2]⟩
      · exact absurd hA h1
      · have : h' = h := hI.rest.inj h' h h1.1.1.1 hh.1 (h2.1.symm.trans (act1 R hI h9 hA).2)
        exact absurd (this ▸ h1) hR
  · right; right
    have h0 : (rc R T h).hlp ≠ 0 := fun h0 => hA ⟨hh, hp, h0⟩
    have hc0 := hQ.hz h hh hp h0
    have hnR : ¬ Run R T h := fun h => hA h.1
    have hpd : (rc R (T + 3) h).pdone = false := by
      rw [d2]
      rcases c2 with ⟨-, -, -, ⟨h1, -⟩ | ⟨-, h1, -⟩⟩ | ⟨-, h1, -⟩
      · exact absurd h1 hA
      · rw [h1]; exact b3
      · rw [h1]; exact b3
    obtain ⟨-, f1, f2⟩ := e3 hh.1 (hpr hpd)
    have hno : ∀ a, ¬ (R.pos (T + 3) a = R.pos T h ∧ (rc R (T + 3) a).xp ≠ 0) := fun a ha =>
      hnR ((ex3 R hI h9 hh.1).mp ha).1
    refine ⟨hA, ?_, ?_⟩
    · rcases f2 with ⟨-, b, g2, g3, -⟩ | ⟨g1, -⟩
      · exact absurd ⟨g2, g3⟩ (hno b)
      · exact g1
    · rw [f1, Finset.filter_eq_empty_iff.mpr fun a _ => hno a, d1, c1, hc0]
      simp

/-- A settler in the team of a head, seen from a head of its group. -/
theorem tm_se (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (hQ : PI R T)
    {h h' j : Fin k} {p : ℕ} (hh : Hd R T h) (hR : Run R T h') (hm : Tm R T h' j)
    (hn : Nb R T h p j) (hg : gp R T j = gp R T h) : p ≤ (rc R T h).chk := by
  have hl := nb_lead R hn
  rcases hm.2 with h1 | h1 | ⟨h1, h2, h3⟩
  · have := hn.2.1; unfold Se at this; unfold Zo at h1; omega
  · subst h1
    rw [hd_eq hI hR.1.1 hh hg] at hl
    exact absurd rfl (lead_ne hl)
  · have : h' = h := hd_eq hI hR.1.1 hh (h3.symm.trans hg)
    subst this
    refine (hQ.kk h' j p hh hR.1.2.1 hn hg).mpr ?_
    rcases (sl1 R hI h9 j).2 with ⟨-, -, -, h4, -⟩ | ⟨h4, -⟩
    · rw [hm.1] at h4; exact h4
    · exact absurd ⟨h1, h2⟩ h4

/-- An explorer that did not find the group was at a node of another group. -/
theorem not_found (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (hQ : PI R T)
    {h b j : Fin k} (hE : Ex R T h b) (hf : (rc R (T + 3) b).found = false)
    (hn : Nb R T h ((rc R T h).chk + 1 + rk R T h b) j) : gp R T j ≠ gp R T h := by
  intro hg
  have hh := hE.1.1.1
  have hl := nb_lead R hn
  obtain ⟨a1, a2, a3, -⟩ := ex2 R hI h9 hE
  have hj : Ho R (T + 2) j := by
    refine ⟨by unfold Se; rw [(pr3 R hI h9).1.role]; exact hn.2.1, ?_⟩
    rcases (sl2 R hI h9 j).2 with ⟨-, h1, -⟩ | ⟨-, -, -, h', h1, h2, -⟩
    · exact (h1 hn.2.1).2
    · have := tm_se R hI h9 hQ hh h1 h2 hn hg
      omega
  have := (((sl3 R hI h9 b).2.1 (by omega)).2.2).mpr
    ⟨j, hj, by rw [(ho2 R hI h9 hj).2]; exact hl.unique a3, hg.trans a2⟩
  rw [hf] at this
  simp at this

/-- **A helper after the probe** points at a head of its group that explored, and its port is
checked. -/
theorem hlp4 (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (hQ : PI R T)
    {j : Fin k} (hj : Se R T j) (h0 : (rc R (T + 4) j).hlp ≠ 0) :
    ∃ h, Run R T h ∧ gp R T j = gp R T h ∧ Lead w (R.pos T j) (rc R (T + 4) j).hlp (R.pos T h) ∧
      ∃ p, Lead w (R.pos T h) p (R.pos T j) ∧
        (p ≤ (rc R T h).chk ∨ ∃ a, Ex R T h a ∧ p = (rc R T h).chk + 1 + rk R T h a) := by
  rw [(sl4 R hI h9 j).1] at h0 ⊢
  obtain ⟨-, d1, d2⟩ := sl3 R hI h9 j
  have old : (rc R (T + 3) j).hlp = (rc R (T + 2) j).hlp → ∃ h, Run R T h ∧ gp R T j = gp R T h ∧
      Lead w (R.pos T j) (rc R (T + 3) j).hlp (R.pos T h) ∧ ∃ p, Lead w (R.pos T h) p (R.pos T j) ∧
        (p ≤ (rc R T h).chk ∨ ∃ a, Ex R T h a ∧ p = (rc R T h).chk + 1 + rk R T h a) := by
    intro he
    rw [he] at h0 ⊢
    rcases (sl2 R hI h9 j).2 with ⟨-, h1, -⟩ | ⟨h1, -, -, h, h2, h3, -⟩
    · exact absurd (h1 hj).1 h0
    · rw [h1] at h0 ⊢
      rcases (sl1 R hI h9 j).2 with ⟨-, -, -, h4, h5⟩ | ⟨h4, -⟩
      · rw [h3.1] at h4 h5
        have hg : gp R T j = gp R T h := by
          rcases h3.2 with h6 | h6 | h6
          · unfold Se at hj; unfold Zo at h6; omega
          · rw [h6]
          · exact h6.2.2
        exact ⟨h, h2, hg, h4, _, h5, Or.inl (tm_se R hI h9 hQ h2.1.1 h2 h3 (lead_nb R hj h5) hg)⟩
      · exact absurd ⟨hj, h0⟩ h4
  by_cases hx : (rc R (T + 2) j).xp = 0
  · rcases d2 hx with ⟨a, a1, a2, a3, a4, a5⟩ | ⟨a1, -⟩
    · obtain ⟨h, hE⟩ := ex_of R hI h9 a2
      obtain ⟨-, b2, b3, b4⟩ := ex2 R hI h9 hE
      rw [a1, (ho2 R hI h9 a4).2] at b3 b4
      exact ⟨h, hE.1, a3.trans b2.symm, a5 ▸ b4, _, b3, Or.inr ⟨a, hE, rfl⟩⟩
    · exact old a1
  · exact old (d1 hx).1

/-- **Slots 1 to 4** keep the invariant of the probe. -/
theorem p5_step (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) (hQ : PI R T) :
    P5 R (T + 4) := by
  obtain ⟨i5, p5⟩ := run_probe R hI h9
  have hSe : ∀ i, Se R (T + 4) i ↔ Se R T i := fun i => by
    unfold Se; rw [fr_get (p5 i).2 St.role fun _ => rfl]
  have hhd : ∀ i, (rc R (T + 4) i).head = (rc R T i).head := fun i =>
    fr_get (p5 i).2 St.head fun _ => rfl
  have hpa : ∀ i, (rc R (T + 4) i).pass = (rc R T i).pass := fun i =>
    fr_get (p5 i).2 St.pass fun _ => rfl
  have hHd : ∀ i, Hd R (T + 4) i ↔ Hd R T i := fun i => by unfold Hd; rw [hSe, hhd]
  have hgp : ∀ i, gp R (T + 4) i = gp R T i := fun i => by
    unfold gp
    rw [fr_get (p5 i).2 St.gl fun _ => rfl, fr_get (p5 i).2 St.gb fun _ => rfl]
  refine ⟨fun h hh => ?_, fun h j p hh hp hn hg => ?_, fun j hj h0 => ?_⟩
  · rw [hpa]; exact hQ.ps h ((hHd h).mp hh)
  · have hh := (hHd h).mp hh
    rw [hgp, hgp] at hg
    have hjS := (hSe j).mp hn.2.1
    have hl := nb_lead R hn
    rw [(p5 h).1, (p5 j).1] at hl
    have hn0 := lead_nb R hjS hl
    rw [(p5 h).1, (p5 j).1]
    obtain ⟨b1, b2, b3⟩ := probing_iff.mp hp
    have key : (rc R T h).pdone = false := by
      by_contra hd
      have hd : (rc R T h).pdone = true := by simpa using hd
      have hnp : probing (rc R (T + 3) h) = false ∧ (rc R (T + 3) h).pdone = true := by
        have e : (rc R (T + 3) h).pdone = true := by
          rw [(sl3 R hI h9 h).1.2.1]
          rcases (sl2 R hI h9 h).2 with ⟨-, -, -, ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩⟩ | ⟨-, h1, -⟩
          · exact h1
          · rw [h1]; exact hd
          · rw [h1]; exact hd
        refine ⟨?_, e⟩
        by_contra hx
        have := (probing_iff.mp (by simpa using hx)).2.2
        rw [e] at this; simp at this
      rw [((sl4 R hI h9 h).2.1 hnp.1).1, hnp.2] at b3
      simp at b3
    have hpT : probing (rc R T h) = true :=
      probing_iff.mpr ⟨hh.2, (hpa h).symm.trans b2, key⟩
    have hchkd := (hI.bd h hh.1).chk
    rcases probe_res R hI h9 hQ hh hpT with ⟨-, -, h1, -⟩ | ⟨hR, h1, ⟨h2, -⟩ | ⟨-, h2⟩⟩ | ⟨h1, -,
        h2⟩
    · rw [h1] at b3; simp at b3
    · rw [h2] at b3; simp at b3
    · rw [h1]
      constructor
      · intro hple
        by_cases hpc : p ≤ (rc R T h).chk
        · have hL := (hQ.kk h j p hh hpT hn0 hg).mp hpc
          have hne : j ≠ h := fun e => by rw [e] at hl; exact lead_ne hl rfl
          have hm : Tm R T h j := by
            rcases (sl1 R hI h9 j).2 with ⟨-, a, -, c, -⟩ | ⟨a, -⟩
            · exact ⟨c.unique hL, Or.inr (Or.inr ⟨hjS, a, hg⟩)⟩
            · exact absurd ⟨hjS, hL.1⟩ a
          have h23 : (rc R (T + 2) j).hlp = (rc R T j).hlp ∧ (rc R (T + 2) j).away = true := by
            rcases (sl2 R hI h9 j).2 with ⟨-, -, a, -⟩ | ⟨a, -, -, h', b, c, d, -⟩
            · exact absurd hm (a h hR)
            · have : h' = h := hI.rest.inj h' h b.1.1.1 hh.1 (c.1.symm.trans hm.1)
              subst this
              exact ⟨a, d hne hjS⟩
          have h34 : (rc R (T + 3) j).hlp = (rc R (T + 2) j).hlp := by
            obtain ⟨-, d1, d2⟩ := sl3 R hI h9 j
            by_cases hx : (rc R (T + 2) j).xp = 0
            · rcases d2 hx with ⟨a, -, -, -, a4, -⟩ | ⟨a, -⟩
              · have := a4.2; rw [h23.2] at this; simp at this
              · exact a
            · exact (d1 hx).1
          rw [(sl4 R hI h9 j).1, h34, h23.1]
          exact hL
        · have hx := Finset.ext_iff.mp (rk_image (tm R T h) R.lab R.hlab) (p - (rc R T h).chk - 1)
          obtain ⟨b, hb, hbr⟩ := Finset.mem_image.mp (hx.mpr (Finset.mem_range.mpr (by omega)))
          have hbr : rk R T h b = p - (rc R T h).chk - 1 := hbr
          have hpe : (rc R T h).chk + 1 + rk R T h b = p := by omega
          have hE : Ex R T h b := ⟨hR, mem_tm.mp hb, by omega⟩
          obtain ⟨a1, a2, a3, a4⟩ := ex2 R hI h9 hE
          obtain ⟨j', c1, c2, c3⟩ := (((sl3 R hI h9 b).2.1 (by omega)).2.2).mp (h2 b hE)
          obtain ⟨c4, c5⟩ := ho2 R hI h9 c1
          rw [hpe] at a3
          have hbj : R.pos (T + 2) b = R.pos T j := a3.unique hl
          have : j' = j := hI.rest.inj j' j c4 hjS (by rw [← c5, c2, hbj])
          subst this
          have hxj : (rc R (T + 2) j').xp = 0 := by
            by_contra hx
            rcases (sl2 R hI h9 j').2 with ⟨a, -⟩ | ⟨-, -, -, h', -, -, -, ⟨-, a, -⟩ | ⟨-, a⟩⟩
            · exact hx a
            · have := a hjS; rw [c1.2] at this; simp at this
            · exact hx a
          rw [(sl4 R hI h9 j').1]
          rcases (sl3 R hI h9 j').2.2 hxj with ⟨a, e1, e2, e3, -, e5⟩ | ⟨-, e⟩
          · obtain ⟨h', hE'⟩ := ex_of R hI h9 e2
            obtain ⟨-, f2, -, f4⟩ := ex2 R hI h9 hE'
            have : h' = h := hd_eq hI hE'.1.1.1 hh (by rw [f2, ← e3, hg])
            subst this
            rw [e1, c5] at f4
            rw [e5]
            exact f4
          · exact absurd ⟨c1, b, c2.symm, by omega, hg.trans a2⟩ e
      · intro hL
        obtain ⟨h', e1, e2, -, p', e4, e5⟩ := hlp4 R hI h9 hQ hjS hL.1
        have : h' = h := hd_eq hI e1.1.1 hh (e2.symm.trans hg)
        subst this
        have hpp := lead_inj hl e4
        subst hpp
        rcases e5 with e5 | ⟨a, hE, e5⟩
        · omega
        · have h3 := hE.2.2
          have h4 := Finset.mem_range.mp ((Finset.ext_iff.mp (rk_image (tm R T h') R.lab R.hlab)
            (rk R T h' a)).mp (Finset.mem_image.mpr
              ⟨a, mem_tm.mpr hE.2.1, rfl⟩))
          omega
    · rw [h2]
      refine ⟨fun h => absurd (Nat.le_zero.mp h) hl.1, fun hL => ?_⟩
      obtain ⟨h', e1, e2, -⟩ := hlp4 R hI h9 hQ hjS hL.1
      have : h' = h := hd_eq hI e1.1.1 hh (e2.symm.trans hg)
      subst this
      exact absurd e1.1 h1
  · have hjS := (hSe j).mp hj
    obtain ⟨h, e1, e2, e3, -⟩ := hlp4 R hI h9 hQ hjS h0
    exact ⟨h, (hHd h).mpr e1.1.1, by rw [hgp, hgp, e2], by rw [(p5 j).1, (p5 h).1]; exact e3⟩

/-- A token that does not probe keeps the fields of the probe. -/
theorem np_keep (R : PhaseRun tkRule w k) {T : ℕ} (hI : Inv R T) (h9 : T % 9 = 1) {h : Fin k}
    (hp : probing (rc R T h) = false) : (rc R (T + 4) h).pdone = (rc R T h).pdone ∧
      (rc R (T + 4) h).nxt = (rc R T h).nxt := by
  obtain ⟨hP, -⟩ := pr4 R hI h9
  have h2 : (rc R (T + 2) h).pdone = (rc R T h).pdone ∧ (rc R (T + 2) h).nxt = (rc R T h).nxt := by
    rcases (sl2 R hI h9 h).2 with ⟨-, -, -, ⟨h1, -⟩ | ⟨-, h1⟩⟩ | ⟨-, h1, h2, -⟩
    · have := h1.2.1; rw [hp] at this; simp at this
    · exact h1
    · exact ⟨h1, h2⟩
  obtain ⟨⟨-, d2, d3, -⟩, -⟩ := sl3 R hI h9 h
  have hp3 : probing (rc R (T + 3) h) = false := by
    rw [← hp]
    have e1 : (rc R (T + 3) h).head = (rc R T h).head := hP.head h
    have e2 : (rc R (T + 3) h).pass = (rc R T h).pass := fr_get (hP.fr h) St.pass fun _ => rfl
    unfold probing
    rw [e1, e2, d2, h2.1]
  obtain ⟨e1, e2⟩ := (sl4 R hI h9 h).2.1 hp3
  exact ⟨by rw [e1, d2, h2.1], by rw [e2, d3, h2.2]⟩

/-- One unit for the invariant of the probe. -/
theorem pi_unit (R : PhaseRun tkRule w k) {U : ℕ} (hI : Inv R (rest U)) (hQ : PI R (rest U))
    (hp : ¬ Pass3 R U) : PI R (rest (U + 1)) ∧ ∀ h, Hd R (rest U) h → Hd R (rest (U + 1)) h →
    gp R (rest (U + 1)) h = gp R (rest U) h → probing (rc R (rest (U + 1)) h) = true →
    (rc R (rest (U + 1)) h).chk = (rc R (rest U + 4) h).chk ∧
        (rc R (rest (U + 1)) h).hlp = 0 := by
  have hm : rest U % 9 = 1 := by unfold rest; omega
  obtain ⟨i5, p5⟩ := run_probe R hI hm
  have hHd : ∀ i, Hd R (rest U + 4) i ↔ Hd R (rest U) i := fun i => by
    unfold Hd Se
    rw [fr_get (p5 i).2 St.role fun _ => rfl, fr_get (p5 i).2 St.head fun _ => rfl]
  have hgp : ∀ i, gp R (rest U + 4) i = gp R (rest U) i := fun i => by
    unfold gp
    rw [fr_get (p5 i).2 St.gl fun _ => rfl, fr_get (p5 i).2 St.gb fun _ => rfl]
  have hpass : ∀ i, Hd R (rest U + 4) i → (rc R (rest U + 4) i).pass ≤ 2 := by
    intro i hi
    have hd := (hHd i).mp hi
    have h1 := hI.pass i hd
    have h2 : (rc R (rest U) i).pass ≠ 3 := fun h => hp ⟨i, hd, h⟩
    rw [fr_get (p5 i).2 St.pass fun _ => rfl]
    omega
  have e : rest (U + 1) = rest U + 4 + 5 := by unfold rest; omega
  obtain ⟨a, b⟩ := pi_step R i5 (by omega) hpass (p5_step R hI hm hQ)
  rw [e]
  exact ⟨a, fun h h1 h2 h3 h4 => b h ((hHd h).mpr h1) h2 (h3.trans (hgp h).symm) h4⟩

/-- The invariant of the probe at every rest round before pass 3. -/
theorem pi_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U → PI R (rest U)
  | 0, _ => pi_zero R h0
  | U + 1, hU => by
    have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
    exact (pi_unit R (inv_rest R h0 hU') (pi_rest R h0 hU') (hU U (Nat.lt_succ_self U))).1
/-- The degree of a node is at most the number of nodes. -/
theorem deg_le (v : Fin w.n) : w.G.degree v ≤ w.n := by
  have hD := w.G.degree_le v
  have hinj : Function.Injective fun x : Fin (w.G.degree v) =>
      w.G.nbr v ⟨x.val, lt_of_lt_of_le x.isLt hD⟩ := by
    intro a b hab
    by_contra hne
    exact w.G.nbr_inj v _ _ a.isLt b.isLt
      (fun e => hne (Fin.ext (by simpa using congrArg Fin.val e))) hab
  simpa using Fintype.card_le_of_injective _ hinj

theorem probe_closed (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) {h : Fin k}
    (hh : Hd R (rest U) h) (hp : (rc R (rest U) h).pass = 1) (hd : (rc R (rest U) h).pdone = false)
    (hd' : (rc R (9 * U + 5) h).pdone = true) :
    ((rc R (9 * U + 5) h).nxt = 0 → ∀ p, p ≠ 0 → p ≤ w.G.degree (R.pos (rest U) h) →
      ∃ j, Nb R (rest U) h p j ∧ gp R (rest U) j = gp R (rest U) h) ∧
    ((rc R (9 * U + 5) h).nxt ≤ w.G.degree (R.pos (rest U) h) ∧
      ∀ j, Nb R (rest U) h (rc R (9 * U + 5) h).nxt j → gp R (rest U) j ≠ gp R (rest U) h) := by
  have hI := inv_rest R h0 hU
  have hQ := pi_rest R h0 hU
  have hm : rest U % 9 = 1 := by unfold rest; omega
  have e5 : 9 * U + 5 = rest U + 4 := rfl
  rw [e5] at hd' ⊢
  obtain ⟨i5, p5⟩ := run_probe R hI hm
  have hb := (i5.bd h (by unfold Se; rw [fr_get (p5 h).2 St.role fun _ => rfl]; exact hh.1)).nxt
  rw [(p5 h).1] at hb
  rcases probe_res R hI hm hQ hh (probing_iff.mpr ⟨hh.2, hp, hd⟩) with
    ⟨hA, hR, -, h1⟩ | ⟨hR, -, ⟨-, b, hE, hf, h1⟩ | ⟨h1, -⟩⟩ | ⟨-, h1, -⟩
  · refine ⟨fun hz p hp0 hpd => ?_, hb, fun j hn => ?_⟩
    · rw [h1] at hz
      have hc : (rc R (rest U) h).chk = w.G.degree (R.pos (rest U) h) := by
        by_contra hc
        exact hR ⟨hA, fun h => h.elim (fun h => h hz) hc⟩
      obtain ⟨a, a1, a2, a3, a4, a5⟩ := ms_zero R hI hm hA hz hp0 (hpd.trans hc.ge)
      refine ⟨a, lead_nb R a1 ?_, a3⟩
      rcases (sl1 R hI hm a).2 with ⟨-, -, -, -, b⟩ | ⟨b, -⟩
      · rw [a4, a5] at b; exact b
      · exact absurd ⟨a1, a2⟩ b
    · rw [h1] at hn
      exact ms_ne R hI hm hQ hA hn
  · refine ⟨fun hz => by omega, hb, fun j hn => ?_⟩
    rw [h1] at hn
    exact not_found R hI hm hQ hE hf hn
  · rw [h1] at hd'; simp at hd'
  · rw [h1] at hd'; simp at hd'

theorem probe_time (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hn : 2 ≤ w.n)
    (hU : Pre R (U + Nat.log2 w.n + 3)) {h : Fin k} (hh : Hd R (rest U) h) :
    ∃ V, U ≤ V ∧ V ≤ U + Nat.log2 w.n + 3 ∧
      (¬ (Hd R (rest V) h ∧ gp R (rest V) h = gp R (rest U) h) ∨
        probing (rc R (9 * V + 5) h) = false) := by
  have _ := hn
  have _ := hh
  by_contra hcon
  have H : ∀ V, U ≤ V → V ≤ U + Nat.log2 w.n + 3 → Hd R (rest V) h ∧
      gp R (rest V) h = gp R (rest U) h ∧ probing (rc R (rest V + 4) h) = true := by
    intro V h1 h2
    by_contra hx
    refine hcon ⟨V, h1, h2, ?_⟩
    by_cases h3 : Hd R (rest V) h ∧ gp R (rest V) h = gp R (rest U) h
    · right
      by_contra h4
      exact hx ⟨h3.1, h3.2, (Bool.not_eq_false _).mp h4⟩
    · exact Or.inl h3
  have hPre : ∀ V, V ≤ U + Nat.log2 w.n + 3 → Pre R V := fun V hV W hW => hU W (by omega)
  have hm : ∀ V, rest V % 9 = 1 := fun V => by unfold rest; omega
  have hprob : ∀ V, U ≤ V → V ≤ U + Nat.log2 w.n + 3 → probing (rc R (rest V) h) = true := by
    intro V h1 h2
    obtain ⟨-, -, a⟩ := H V h1 h2
    have hI := inv_rest R h0 (hPre V h2)
    by_contra hx
    have hx : probing (rc R (rest V) h) = false := by simpa using hx
    obtain ⟨-, p5⟩ := run_probe R hI (hm V)
    have e1 : (rc R (rest V + 4) h).head = (rc R (rest V) h).head :=
      fr_get (p5 h).2 St.head fun _ => rfl
    have e2 : (rc R (rest V + 4) h).pass = (rc R (rest V) h).pass :=
      fr_get (p5 h).2 St.pass fun _ => rfl
    have : probing (rc R (rest V + 4) h) = probing (rc R (rest V) h) := by
      unfold probing; rw [e1, e2, (np_keep R hI (hm V) hx).1]
    rw [this, hx] at a
    simp at a
  have hstep : ∀ V, U ≤ V → V + 1 ≤ U + Nat.log2 w.n + 3 →
      (rc R (rest (V + 1)) h).chk = (rc R (rest V + 4) h).chk ∧ (rc R (rest (V + 1)) h).hlp = 0 :=
          by
    intro V h1 h2
    have h3 := hPre V (by omega)
    obtain ⟨a1, a2, -⟩ := H V h1 (by omega)
    obtain ⟨b1, b2, -⟩ := H (V + 1) (by omega) h2
    exact (pi_unit R (inv_rest R h0 h3) (pi_rest R h0 h3) (hU V (by omega))).2 h a1 b1
      (b2.trans a2.symm) (hprob (V + 1) (by omega) h2)
  have hpos : ∀ d, d ≤ Nat.log2 w.n + 3 → R.pos (rest (U + d)) h = R.pos (rest U) h := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← ih (by omega)]
      exact (home_mono R h0 (hPre (U + d + 1) (by omega)) (H (U + d) (by omega) (by omega)).1.1).2.1
  -- after the first unit the head is no helper
  have hrun : ∀ d, 1 ≤ d → d ≤ Nat.log2 w.n + 3 → Run R (rest (U + d)) h := by
    intro d h1 h2
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hV := hPre (U + (d + 1)) (by omega)
    have hI := inv_rest R h0 hV
    have hQ := pi_rest R h0 hV
    obtain ⟨a1, a2, a3⟩ := H (U + (d + 1)) (by omega) (by omega)
    have hpd := (probing_iff.mp a3).2.2
    have hp := hprob (U + (d + 1)) (by omega) (by omega)
    rcases probe_res R hI (hm _) hQ a1 hp with ⟨-, -, b, -⟩ | ⟨b, -⟩ | ⟨b, -, -⟩
    · rw [hpd] at b; simp at b
    · exact b
    · exact absurd ⟨a1, hp, (hstep (U + d) (by omega) (by omega)).2⟩ b
  have hgrow : ∀ d, d ≤ Nat.log2 w.n + 1 →
      min (w.G.degree (R.pos (rest U) h) + 1) (2 ^ d) ≤ (rc R (rest (U + (d + 1))) h).chk + 1 := by
    intro d
    induction d with
    | zero => intro _; have := Nat.min_le_right (w.G.degree (R.pos (rest U) h) + 1) (2 ^ 0); omega
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      have hR := hrun (d + 1) (by omega) (by omega)
      have hV := hPre (U + (d + 1)) (by omega)
      have hI := inv_rest R h0 hV
      have hQ := pi_rest R h0 hV
      have hl := tm_large R hI (hm _) hR
      have e := (hstep (U + (d + 1)) (by omega) (by omega)).1
      have e' : rest (U + (d + 1 + 1)) = rest (U + (d + 1) + 1) := rfl
      rw [e', e]
      rcases probe_res R hI (hm _) hQ hR.1.1 hR.1.2.1 with ⟨-, b, -⟩ | ⟨-, b, -⟩ | ⟨b, -⟩
      · exact absurd hR b
      · rw [b, hpos (d + 1) (by omega), pow_succ]
        omega
      · exact absurd hR.1 b
  have h1 := hgrow (Nat.log2 w.n + 1) le_rfl
  have h2 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have h3 := deg_le (R.pos (rest U) h)
  have hR := hrun (Nat.log2 w.n + 1 + 1) (by omega) (by omega)
  have h4 := ((inv_rest R h0 (hPre (U + (Nat.log2 w.n + 1 + 1)) (by omega))).bd h hR.1.1.1).chk
  refine hR.2 (Or.inr ?_)
  rw [hpos _ (by omega)] at h4 ⊢
  omega

theorem probe_frame (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) {h : Fin k}
    (hh : Hd R (rest U) h) {x : ℕ × Bool} (hx : tgt (rc R (rest U) h) = some x) :
    tgt (rc R (9 * U + 5) h) = some x := by
  have _ := hh
  have hI := inv_rest R h0 hU
  have hm : rest U % 9 = 1 := by unfold rest; omega
  have hp : probing (rc R (rest U) h) = false := by
    by_contra hp
    obtain ⟨-, h1, h2⟩ := probing_iff.mp (by simpa using hp)
    unfold tgt at hx
    rw [ite_eq_left ⟨h1, h2⟩] at hx
    simp at hx
  obtain ⟨e1, e2⟩ := np_keep R hI hm hp
  obtain ⟨-, p5⟩ := run_probe R hI hm
  have e3 : (rc R (rest U + 4) h).pass = (rc R (rest U) h).pass :=
    fr_get (p5 h).2 St.pass fun _ => rfl
  have e4 : (rc R (rest U + 4) h).cur = (rc R (rest U) h).cur :=
    fr_get (p5 h).2 St.cur fun _ => rfl
  have e5 : (rc R (rest U + 4) h).par = (rc R (rest U) h).par :=
    fr_get (p5 h).2 St.par fun _ => rfl
  show tgt (rc R (rest U + 4) h) = some x
  rw [← hx]
  unfold tgt tport
  rw [e1, e2, e3, e4, e5]

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
