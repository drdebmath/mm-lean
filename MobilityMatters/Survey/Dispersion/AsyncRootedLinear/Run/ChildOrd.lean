module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.FirstRetEntry

@[expose] public section

/-!
# Runs of `rootedRule`: the child order of the DFS records (hub task 3703 split, ruling 16 Dec)

A separate invariant next to the 32-clause traversal certificate `TC.Cert` (#3722), as ruled on
16 Dec for #3703: discovery stamps `disc` are injective on the tree agents; an owner with
`last = 0` has no settled/helper child; the child at port `last - 1` has the largest stamp among the
owner's children; `sib` names the stamp-predecessor among the siblings (`sib = 0`: the first child);
a designated forward child has the largest stamp (transient before the owner's acknowledgement).
`TC.first_ret`: at the first Retrace entry `u0` after the start phase the certificate and the child
order hold at `u0 + 1`, every member is in mode `1`, and a settled agent at the group's node has the
largest stamp (it is the designee of the forward decision with `mode' = 1`).

| source | Lean name | status |
|---|---|---|
| (definition) owners; child order of the DFS records | `TC.Own`, `TC.ChildOrd` | DEFINED |
| (helper) child order on every round after the start phase | `TC.co_run` (`TC.co_init`, `TC.co_succ`) | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19: the first Retrace entry | `TC.first_ret` (with `TC.first_ret_J`, #4038) | PROVED (fair SSYNC model, finding A1) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- An owner: a settled agent (role `1`) or a helper (role `3`). -/
def TC.Own {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c : Fin k) : Prop :=
  (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3

/-- **The child order** of the DFS records at round `t` with discovery stamps `disc`
(ruling of 16 Dec on #3703). -/
def TC.ChildOrd {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) : Prop :=
  (∀ a b, TC.TreeAg R t a → TC.TreeAg R t b → disc a = disc b → a = b) ∧
  (∀ p c, TC.Own R t p → (decode (R.lt t p).reg).last = 0 → TC.Own R t c →
    (decode (R.lt t c).reg).par ≠ R.lab p + 1) ∧
  (∀ p, TC.Own R t p → 0 < (decode (R.lt t p).reg).last → ∃ c, TC.TreeAg R t c ∧
    (decode (R.lt t c).reg).par = R.lab p + 1 ∧
    (decode (R.lt t c).reg).pAt + 1 = (decode (R.lt t p).reg).last ∧
    ∀ c', TC.Own R t c' → (decode (R.lt t c').reg).par = R.lab p + 1 → disc c' ≤ disc c) ∧
  (∀ c, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par → (decode (R.lt t c).reg).sib = 0 →
    ∀ c', TC.Own R t c' → (decode (R.lt t c').reg).par = (decode (R.lt t c).reg).par →
      disc c ≤ disc c') ∧
  (∀ c, TC.TreeAg R t c → 0 < (decode (R.lt t c).reg).par → 0 < (decode (R.lt t c).reg).sib →
    ∃ d, TC.Own R t d ∧ (decode (R.lt t d).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt t d).reg).pAt + 1 = (decode (R.lt t c).reg).sib ∧ disc d < disc c ∧
      ∀ c', TC.Own R t c' → (decode (R.lt t c').reg).par = (decode (R.lt t c).reg).par →
        disc c' < disc c → disc c' ≤ disc d) ∧
  (∀ c p, TC.DesigF R t c → TC.Own R t p → (decode (R.lt t c).reg).par = R.lab p + 1 →
    ((decode (R.lt t c).reg).sib = (decode (R.lt t p).reg).last ∨
      (decode (R.lt t p).reg).last = (decode (R.lt t c).reg).pAt + 1) ∧
    ∀ c', TC.TreeAg R t c' → disc c' ≤ disc c)

/-! ## Small facts -/

theorem TC.co_ownTree {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {c : Fin k} (h : TC.Own R t c) : TC.TreeAg R t c :=
  h.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem TC.co_desTree {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {c : Fin k} (h : TC.DesigF R t c) : TC.TreeAg R t c :=
  Or.inr (Or.inr h)

theorem TC.co_treeCases {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {c : Fin k} (h : TC.TreeAg R t c) : TC.Own R t c ∨ TC.DesigF R t c := by
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem TC.co_min2 {x B : ℕ} (hB : 8 ≤ B) (h : 2 = min x B) : x = 2 := by omega

/-- At most one designated forward member (agreement of the stage-`DEC` records). -/
theorem TC.co_uniq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (a b : Fin k)
    (ha : TC.DesigF R t a) (hb : TC.DesigF R t b) : a = b := by
  have he := congrArg (fun l => l.getD 2 0) (h.sync.1 a b ha.1 ha.2.1 hb.1 hb.2.1)
  simp only [decRec] at he
  have h1 := ha.2.2.2
  have h2 := hb.2.2.2
  apply R.hlab
  simp at he
  omega

/-- The parent of a tree agent is an owner. -/
theorem TC.co_parOwn {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c p : Fin k)
    (hc : TC.TreeAg R t c) (hp : (decode (R.lt t c).reg).par = R.lab p + 1) : TC.Own R t p := by
  obtain ⟨a, ha, hown, -⟩ := h.tree.2.2.1 c hc (by omega)
  have : a = p := R.hlab (by omega)
  subst this
  exact hown

/-- Two tree agents with the same parent and the same parent port are equal (same home). -/
theorem TC.co_homeEq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c c' : Fin k)
    (hc : TC.TreeAg R t c) (hc' : TC.TreeAg R t c') (hpos : 0 < (decode (R.lt t c).reg).par)
    (hpar : (decode (R.lt t c').reg).par = (decode (R.lt t c).reg).par)
    (hpat : (decode (R.lt t c').reg).pAt = (decode (R.lt t c).reg).pAt) : c' = c := by
  obtain ⟨a, ha, -, hh, -⟩ := h.tree.2.2.1 c hc hpos
  obtain ⟨a', ha', -, hh', -⟩ := h.tree.2.2.1 c' hc' (by omega)
  have : a' = a := R.hlab (by omega)
  subst this
  exact h.homes.1 c' c hc' hc (by rw [hh, hh', hpat])

/-- **The transient clause** of the child order (private helper of the induction): for a
designated forward member `c` with owner `p`, either `p` has acknowledged (`last p = pAt c + 1`) or
`p` stands at `c`'s node, has not acknowledged, and `c`'s sibling record is `p`'s `last`. -/
def TC.CoTr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c p, TC.DesigF R t c → TC.Own R t p → (decode (R.lt t c).reg).par = R.lab p + 1 →
    (decode (R.lt t p).reg).last = (decode (R.lt t c).reg).pAt + 1 ∨
    (R.pos t p = R.pos t c ∧ (decode (R.lt t p).reg).tick ≠ (decode (R.lt t c).reg).dtgt ∧
      (decode (R.lt t c).reg).sib = (decode (R.lt t p).reg).last)

/-- A designated forward member is unsettled (role `2`). -/
def TC.DesR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ c, TC.DesigF R t c → (R.lt t c).mem.data.val = 2

theorem TC.co_execLast {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (htr : TC.CoTr R t)
    (c p : Fin k) (hc : TC.DesigF R t c) (hp : TC.Own R t p)
    (hpar : (decode (R.lt t c).reg).par = R.lab p + 1) (hA : TC.Acked R t c) :
    (decode (R.lt t p).reg).last = (decode (R.lt t c).reg).pAt + 1 := by
  rcases htr c p hc hp hpar with e | ⟨hpos, htk, -⟩
  · exact e
  · exfalso
    apply htk
    have hm1 := (h.recd.1 c hc).1
    refine hA p hpos (by omega) ?_
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inr hp)

/-! ## The logical core of one round -/

set_option maxHeartbeats 1000000 in
open Classical in
/-- **One round of the child order**, from the facts of one round (`TC.co_succ` supplies them). -/
theorem TC.co_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) (htr : TC.CoTr R t)
    (huniq1 : ∀ a b, TC.DesigF R (t + 1) a → TC.DesigF R (t + 1) b → a = b)
    (hkeep : ∀ c, TC.TreeAg R t c → TC.TreeAg R (t + 1) c ∧ (TC.Own R t c → TC.Own R (t + 1) c) ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt ∧
      (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t c).reg).sib ∧
      (TC.DesigF R (t + 1) c → TC.DesigF R t c ∧ R.pos (t + 1) c = R.pos t c ∧
        decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg))
    (hfresh : ∀ c, TC.TreeAg R (t + 1) c → ¬ TC.TreeAg R t c → TC.DesigF R (t + 1) c ∧
      ¬ TC.Own R (t + 1) c ∧ ∃ o, TC.Own R t o ∧ (decode (R.lt (t + 1) c).reg).par = R.lab o + 1 ∧
        (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t o).reg).last ∧
        (decode (R.lt (t + 1) o).reg).last = (decode (R.lt t o).reg).last ∧
        R.pos (t + 1) o = R.pos (t + 1) c ∧
        (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) c).reg).dtgt)
    (hexec : ∀ c, TC.DesigF R t c → TC.Own R (t + 1) c →
      TC.Acked R t c ∧ (decode (R.lt (t + 1) c).reg).last = 0)
    (hown1 : ∀ p, TC.Own R t p →
      (decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last ∨
      ∃ j, TC.DesigF R t j ∧ (decode (R.lt t j).reg).par = R.lab p + 1 ∧
        (decode (R.lt t j).reg).pAt + 1 = (decode (R.lt (t + 1) p).reg).last)
    (hown2 : ∀ p c, TC.Own R t p → TC.DesigF R t c → (decode (R.lt t c).reg).par = R.lab p + 1 →
      (decode (R.lt t p).reg).tick ≠ (decode (R.lt t c).reg).dtgt →
      ((decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last ∧
        (decode (R.lt (t + 1) p).reg).tick = (decode (R.lt t p).reg).tick ∧
        R.pos (t + 1) p = R.pos t p) ∨
      (decode (R.lt (t + 1) p).reg).last = (decode (R.lt t c).reg).pAt + 1) :
    TC.ChildOrd R (t + 1) (TC.nextDisc R t disc) ∧ TC.CoTr R (t + 1) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hco
  have hdle := h.disc.1
  have nd_old : ∀ c, TC.TreeAg R t c → TC.nextDisc R t disc c = disc c := fun c hc => ite_eq_left hc
  have nd_new : ∀ c, ¬ TC.TreeAg R t c → TC.nextDisc R t disc c = t + 1 := fun c hc => ite_eq_right hc
  have uniq0 := TC.co_uniq R h
  have ownOld : ∀ c, TC.Own R (t + 1) c → TC.TreeAg R t c := fun c hc => by
    by_contra hn
    exact (hfresh c (TC.co_ownTree hc) hn).2.1 hc
  have hlastExec : ∀ c p, TC.DesigF R t c → TC.Own R (t + 1) c → TC.Own R t p →
      (decode (R.lt t c).reg).par = R.lab p + 1 →
      (decode (R.lt t p).reg).last = (decode (R.lt t c).reg).pAt + 1 :=
    fun c p hc hc' hp hpar => TC.co_execLast R h htr c p hc hp hpar (hexec c hc hc').1
  have lastPos : ∀ p, TC.Own R t p → 0 < (decode (R.lt t p).reg).last →
      0 < (decode (R.lt (t + 1) p).reg).last := by
    intro p hp hl
    rcases hown1 p hp with e | ⟨j, -, -, e⟩ <;> omega
  have desMax : ∀ c, TC.DesigF R t c → ∀ x, TC.TreeAg R t x → disc x ≤ disc c := by
    intro c hc x hx
    have hm := (h.recd.1 c hc).1
    obtain ⟨a, ha, hao, -⟩ := h.tree.2.2.1 c (TC.co_desTree hc) (by omega)
    exact (c6 c a hc hao ha.symm).2 x hx
  -- clause 1
  have k1 : ∀ a b, TC.TreeAg R (t + 1) a → TC.TreeAg R (t + 1) b →
      TC.nextDisc R t disc a = TC.nextDisc R t disc b → a = b := by
    intro a b ha hb he
    by_cases ha0 : TC.TreeAg R t a <;> by_cases hb0 : TC.TreeAg R t b
    · rw [nd_old a ha0, nd_old b hb0] at he; exact c1 a b ha0 hb0 he
    · rw [nd_old a ha0, nd_new b hb0] at he; have := hdle a ha0; omega
    · rw [nd_new a ha0, nd_old b hb0] at he; have := hdle b hb0; omega
    · exact huniq1 a b (hfresh a ha ha0).1 (hfresh b hb hb0).1
  -- clause 2
  have k2 : ∀ p c, TC.Own R (t + 1) p → (decode (R.lt (t + 1) p).reg).last = 0 →
      TC.Own R (t + 1) c → (decode (R.lt (t + 1) c).reg).par ≠ R.lab p + 1 := by
    intro p c _ hl hc hpar
    have hc0 := ownOld c hc
    obtain ⟨-, -, kpar, -⟩ := hkeep c hc0
    rw [kpar] at hpar
    have hp0 : TC.Own R t p := TC.co_parOwn R h c p hc0 hpar
    have hpos : 0 < (decode (R.lt t p).reg).last := by
      rcases TC.co_treeCases hc0 with hco' | hcd
      · by_contra h0; exact c2 p c hp0 (by omega) hco' hpar
      · have := hlastExec c p hcd hc hp0 hpar; omega
    have := lastPos p hp0 hpos
    omega
  -- clause 3
  have k3 : ∀ p, TC.Own R (t + 1) p → 0 < (decode (R.lt (t + 1) p).reg).last → ∃ c,
      TC.TreeAg R (t + 1) c ∧ (decode (R.lt (t + 1) c).reg).par = R.lab p + 1 ∧
      (decode (R.lt (t + 1) c).reg).pAt + 1 = (decode (R.lt (t + 1) p).reg).last ∧
      ∀ c', TC.Own R (t + 1) c' → (decode (R.lt (t + 1) c').reg).par = R.lab p + 1 →
        TC.nextDisc R t disc c' ≤ TC.nextDisc R t disc c := by
    intro p hp hl
    have child : ∀ c', TC.Own R (t + 1) c' → (decode (R.lt (t + 1) c').reg).par = R.lab p + 1 →
        TC.TreeAg R t c' ∧ (decode (R.lt t c').reg).par = R.lab p + 1 ∧
          TC.nextDisc R t disc c' = disc c' := by
      intro c' hc' hpar
      have h0 := ownOld c' hc'
      obtain ⟨-, -, kpar, -⟩ := hkeep c' h0
      exact ⟨h0, by rw [← kpar]; exact hpar, nd_old c' h0⟩
    rcases TC.co_treeCases (ownOld p hp) with hp0 | hpd
    swap
    · exfalso; have := (hexec p hpd hp).2; omega
    rcases hown1 p hp0 with e | ⟨j, hj, hjpar, hjpat⟩
    · rw [e] at hl ⊢
      obtain ⟨c, hc, hcpar, hcpat, hcmax⟩ := c3 p hp0 hl
      obtain ⟨k1', -, kpar, kpat, -⟩ := hkeep c hc
      refine ⟨c, k1', by rw [kpar]; exact hcpar, by rw [kpat]; exact hcpat, ?_⟩
      intro c' hc' hpar'
      obtain ⟨h0, hpar0, hnd⟩ := child c' hc' hpar'
      rw [hnd, nd_old c hc]
      rcases TC.co_treeCases h0 with ho | hd
      · exact hcmax c' ho hpar0
      · have hl' := hlastExec c' p hd hc' hp0 hpar0
        have : c' = c := TC.co_homeEq R h c c' hc h0 (by omega) (by rw [hpar0, hcpar])
          (by omega)
        rw [this]
    · obtain ⟨k1', -, kpar, kpat, -⟩ := hkeep j (TC.co_desTree hj)
      refine ⟨j, k1', by rw [kpar]; exact hjpar, by rw [kpat]; exact hjpat, ?_⟩
      intro c' hc' hpar'
      obtain ⟨h0, -, hnd⟩ := child c' hc' hpar'
      rw [hnd, nd_old j (TC.co_desTree hj)]
      rcases TC.co_treeCases h0 with _ | hd
      · exact desMax j hj c' h0
      · rw [uniq0 c' j hd hj]
  -- clause 4
  have k4 : ∀ c, TC.TreeAg R (t + 1) c → 0 < (decode (R.lt (t + 1) c).reg).par →
      (decode (R.lt (t + 1) c).reg).sib = 0 → ∀ c', TC.Own R (t + 1) c' →
      (decode (R.lt (t + 1) c').reg).par = (decode (R.lt (t + 1) c).reg).par →
      TC.nextDisc R t disc c ≤ TC.nextDisc R t disc c' := by
    intro c hc hpar hsib c' hc' hpar'
    have h0' := ownOld c' hc'
    obtain ⟨-, -, kpar', -⟩ := hkeep c' h0'
    rw [nd_old c' h0']
    by_cases hc0 : TC.TreeAg R t c
    · obtain ⟨-, -, kpar, -, ksib, -⟩ := hkeep c hc0
      rw [nd_old c hc0]
      rcases TC.co_treeCases h0' with ho | hd
      · exact c4 c hc0 (by omega) (by omega) c' ho (by omega)
      · exact desMax c' hd c hc0
    · exfalso
      obtain ⟨-, -, o, ho, hpo, hso, -⟩ := hfresh c hc hc0
      have hpar0 : (decode (R.lt t c').reg).par = R.lab o + 1 := by rw [← kpar', hpar', hpo]
      rcases TC.co_treeCases h0' with hco' | hd
      · exact c2 o c' ho (by rw [← hso]; exact hsib) hco' hpar0
      · have := hlastExec c' o hd hc' ho hpar0
        omega
  -- clause 5
  have k5 : ∀ c, TC.TreeAg R (t + 1) c → 0 < (decode (R.lt (t + 1) c).reg).par →
      0 < (decode (R.lt (t + 1) c).reg).sib →
      ∃ d, TC.Own R (t + 1) d ∧
        (decode (R.lt (t + 1) d).reg).par = (decode (R.lt (t + 1) c).reg).par ∧
        (decode (R.lt (t + 1) d).reg).pAt + 1 = (decode (R.lt (t + 1) c).reg).sib ∧
        TC.nextDisc R t disc d < TC.nextDisc R t disc c ∧
        ∀ c', TC.Own R (t + 1) c' →
          (decode (R.lt (t + 1) c').reg).par = (decode (R.lt (t + 1) c).reg).par →
          TC.nextDisc R t disc c' < TC.nextDisc R t disc c →
          TC.nextDisc R t disc c' ≤ TC.nextDisc R t disc d := by
    intro c hc hpar hsib
    by_cases hc0 : TC.TreeAg R t c
    · obtain ⟨-, -, kpar, -, ksib, -⟩ := hkeep c hc0
      obtain ⟨d, hd, hdpar, hdpat, hdlt, hdmax⟩ := c5 c hc0 (by omega) (by omega)
      obtain ⟨-, kown, kpar', kpat', -⟩ := hkeep d (TC.co_ownTree hd)
      refine ⟨d, kown hd, by rw [kpar', kpar]; exact hdpar, by rw [kpat', ksib]; exact hdpat,
        by rw [nd_old _ (TC.co_ownTree hd), nd_old c hc0]; exact hdlt, ?_⟩
      intro c' hc' hpar' hlt
      have h0' := ownOld c' hc'
      obtain ⟨-, -, kparc', -⟩ := hkeep c' h0'
      rw [nd_old c' h0', nd_old c hc0] at hlt
      rw [nd_old c' h0', nd_old d (TC.co_ownTree hd)]
      rcases TC.co_treeCases h0' with ho | hdes
      · exact hdmax c' ho (by rw [← kparc', hpar', kpar]) hlt
      · exfalso; have := desMax c' hdes c hc0; omega
    · obtain ⟨hcD, -, o, ho, hpo, hso, -⟩ := hfresh c hc hc0
      rw [nd_new c hc0]
      have hlo : 0 < (decode (R.lt t o).reg).last := by rw [← hso]; exact hsib
      obtain ⟨d, hd, hdpar, hdpat, hdmax⟩ := c3 o ho hlo
      obtain ⟨kd1, -, kpar', kpat', -⟩ := hkeep d hd
      have hdown : TC.Own R (t + 1) d := by
        rcases TC.co_treeCases kd1 with h1 | h2
        · exact h1
        · exfalso
          have := huniq1 d c h2 hcD
          subst this
          exact hc0 hd
      refine ⟨d, hdown, by rw [kpar', hdpar, hpo], by rw [kpat', hdpat, hso],
        by rw [nd_old d hd]; have := hdle d hd; omega, ?_⟩
      intro c' hc' hpar' _
      have h0' := ownOld c' hc'
      obtain ⟨-, -, kparc', -⟩ := hkeep c' h0'
      have hpar0 : (decode (R.lt t c').reg).par = R.lab o + 1 := by rw [← kparc', hpar', hpo]
      rw [nd_old c' h0', nd_old d hd]
      rcases TC.co_treeCases h0' with hoc | hdes
      · exact hdmax c' hoc hpar0
      · have hl := hlastExec c' o hdes hc' ho hpar0
        have : c' = d := TC.co_homeEq R h d c' hd h0' (by omega) (by rw [hpar0, hdpar])
          (by omega)
        rw [this]
  -- the transient clause
  have hl1 : TC.CoTr R (t + 1) := by
    intro c p hc hp hpar
    by_cases hc0 : TC.TreeAg R t c
    · obtain ⟨-, -, -, -, -, kdes⟩ := hkeep c hc0
      obtain ⟨hcd, kpos, kreg⟩ := kdes hc
      rw [kreg] at hpar ⊢
      rw [kpos]
      have hp0 := TC.co_parOwn R h c p hc0 hpar
      rcases htr c p hcd hp0 hpar with e | ⟨hpos, htk, hsib⟩
      · left
        rcases hown1 p hp0 with e' | ⟨j, hj, -, hjpat⟩
        · rw [e', e]
        · rw [← hjpat, uniq0 j c hj hcd]
      · rcases hown2 p c hp0 hcd hpar htk with ⟨el, et, ep⟩ | e
        · right
          exact ⟨by rw [ep, hpos], by rw [et]; exact htk, by rw [el]; exact hsib⟩
        · left; exact e
    · obtain ⟨-, -, o, ho, hpo, hso, hlo, hposo, htko⟩ := hfresh c (TC.co_desTree hc) hc0
      have : p = o := R.hlab (by omega)
      subst this
      right
      exact ⟨hposo, htko, by rw [hso, hlo]⟩
  -- clause 6
  have k6 : ∀ c p, TC.DesigF R (t + 1) c → TC.Own R (t + 1) p →
      (decode (R.lt (t + 1) c).reg).par = R.lab p + 1 →
      ((decode (R.lt (t + 1) c).reg).sib = (decode (R.lt (t + 1) p).reg).last ∨
        (decode (R.lt (t + 1) p).reg).last = (decode (R.lt (t + 1) c).reg).pAt + 1) ∧
      ∀ c', TC.TreeAg R (t + 1) c' → TC.nextDisc R t disc c' ≤ TC.nextDisc R t disc c := by
    intro c p hc hp hpar
    refine ⟨?_, ?_⟩
    · rcases hl1 c p hc hp hpar with e | ⟨-, -, e⟩
      · exact Or.inr e
      · exact Or.inl e
    · intro c' hc'
      by_cases hc0 : TC.TreeAg R t c
      · obtain ⟨-, -, -, -, -, kdes⟩ := hkeep c hc0
        have hcd := (kdes hc).1
        rw [nd_old c hc0]
        by_cases hc0' : TC.TreeAg R t c'
        · rw [nd_old c' hc0']; exact desMax c hcd c' hc0'
        · exfalso
          have := huniq1 c' c (hfresh c' hc' hc0').1 hc
          subst this
          exact hc0' hc0
      · rw [nd_new c hc0]
        by_cases hc0' : TC.TreeAg R t c'
        · rw [nd_old c' hc0']; have := hdle c' hc0'; omega
        · rw [nd_new c' hc0']
  exact ⟨⟨k1, k2, k3, k4, k5, k6⟩, hl1⟩

/-! ## One step: pure facts -/

set_option maxHeartbeats 1000000 in
theorem TC.co_lastX (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (¬ (decideDfs deg revN o ms G).kind = 2 → (decideDfs deg revN o ms G).oreg.last = o.r.last) ∧
    ((decideDfs deg revN o ms G).kind = 2 →
      (decideDfs deg revN o ms G).oreg.last = (decideDfs deg revN o ms G).port + 1) := by
  refine ⟨fun hk => ?_, ?_⟩
  · rcases TC.ta_oreg_last deg revN o ms G with e | ⟨e, -⟩
    · exact e
    · exact absurd e hk
  · generalize hd : decideDfs deg revN o ms G = d
    revert hd
    unfold decideDfs
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

theorem TC.co_setS_tick (r : Reg) (i q : ℕ) : (setS r i q).tick = r.tick := by
  unfold setS; split <;> rfl

theorem TC.co_walk_tick (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    (walk deg revN me os).reg.tick = me.r.tick := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals simp [push, TC.co_setS_tick]

/-- One step of a settled agent: `last` and `tick` kept, or an acknowledgement. -/
theorem TC.co_setStep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    ((stepSettled deg revN me os).reg.last = me.r.last ∧
      (stepSettled deg revN me os).reg.tick = me.r.tick) ∨
    ∃ g0, (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).head? = some g0 ∧
      ((os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz ∧
      me.r.tick ≠ g0.r.dtgt ∧ g0.r.stage = 4 ∧
      (stepSettled deg revN me os).reg.tick = 1 - me.r.tick ∧
      (stepSettled deg revN me os).reg.last = (decideDfs deg revN me
        (os.filter (fun v => isMem v && v.r.mode == 0 && v.r.head == me.lab)) g0.r.gsz).oreg.last := by
  unfold stepSettled
  simp only []
  split
  · left; exact ⟨rfl, rfl⟩
  · rename_i g0 hg
    split_ifs with hc hv
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, by simp [withDec, clearScout, TC.st_oreg_tick],
        by simp [withDec, clearScout]⟩
    · right
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      exact ⟨g0, hg, hc.1.1, hc.1.2, hc.2, TC.st_oreg_tick _ _ _ _ _, rfl⟩
    · left; exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- One step of a member: `last` and `tick` kept, the forward designation, or the
self-acknowledgement of a helper owner. -/
theorem TC.co_memStep (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    ((stepMember deg revN me os).reg.last = me.r.last ∧
      (stepMember deg revN me os).reg.tick = me.r.tick) ∨
    (∃ o, ((decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).kind == 2 &&
        me.lab + 1 == (decideDfs deg revN o ((me :: os).filter isMem) me.r.gsz).new) = true) ∨
    (me.r.stage = 4 ∧ me.r.mode = 0 ∧ me.lab = me.r.head ∧ me.role = 3 ∧
      (((me :: os).filter isMem).filter (fun v => [4].contains v.r.stage)).length = me.r.gsz ∧
      me.r.tick ≠ me.r.dtgt ∧
      (stepMember deg revN me os).reg =
        (decideDfs deg revN me ((me :: os).filter isMem) me.r.gsz).oreg) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inl ⟨TC.ta_walk_last deg revN me os, TC.co_walk_tick deg revN me os⟩
  by_cases h0 : me.r.mode = 0
  · simp only [stepMember, h2, h0, beq_self_eq_true, ite_true, beq_iff_eq, ite_false]
    split
    all_goals (try split_ifs)
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inl ⟨TC.ta_exec_last _, TC.st_extk _⟩
      | exact Or.inr (Or.inl ⟨_, ‹_›⟩)
      | (left; simp [push, TC.ta_setS_last, TC.co_setS_tick]; done)
      | (right; right
         simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at *
         obtain ⟨⟨⟨hl1, hl2⟩, hl3⟩, hl4⟩ := ‹_ ∧ _›
         exact ⟨by assumption, by simp, hl1, hl2, hl3, hl4, by first | rfl | trivial⟩)
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl ⟨rfl, rfl⟩
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inl ⟨TC.ta_exec_last _, TC.st_extk _⟩
set_option maxHeartbeats 1000000 in
open Classical in
/-- A settled owner's acknowledgement (as `TC.ta_ackS`): a kind-`2` decision names a designated
forward member at round `t`, and a designated forward member forces kind `2`. -/
theorem TC.co_ackS {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (c : Fin k) (hr1 : (R.lt t c).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
      v.r.head == (viewOf (R.lt t c)).lab)).head? = some g0)
    (hdecs : (((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v &&
      v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab)).filter
        (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htick : (viewOf (R.lt t c)).r.tick ≠ g0.r.dtgt) (hg0st : g0.r.stage = 4) :
    ((decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
          v.r.head == (viewOf (R.lt t c)).lab)) g0.r.gsz).kind = 2 →
      ∃ j, TC.DesigF R t j ∧ (decode (R.lt t j).reg).par = R.lab c + 1 ∧
        (decode (R.lt t j).reg).pAt + 1 = (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
          v.r.head == (viewOf (R.lt t c)).lab)) g0.r.gsz).port + 1) ∧
    (∀ c', TC.DesigF R t c' → (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
        ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter (fun v => isMem v && v.r.mode == 0 &&
          v.r.head == (viewOf (R.lt t c)).lab)) g0.r.gsz).kind = 2) := by
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  obtain ⟨g, -, hpos, rfl⟩ := TC.tk_os_mem R t c g0 hg0mem.1
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hvg : (viewOf (R.lt t g)).r = decode (R.lt t g).reg := rfl
  rw [hvg] at hdecs ⊢
  have hlabc : (viewOf (R.lt t c)).lab = R.lab c := by simp [viewOf, ARun.label_eq R t c]
  have hgM : IsMember R t g := (TC.isMem_viewOf _).mp hq.1.1
  have hgs4 : (decode (R.lt t g).reg).stage = 4 := hg0st
  have hgm0 : (decode (R.lt t g).reg).mode = 0 := hq.1.2
  have hghead : (decode (R.lt t g).reg).head = R.lab c := by rw [← hlabc, ← hq.2]; rfl
  have htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t g).reg).dtgt := htick
  have hnackg : ¬ TC.Acked R t g :=
    TC.ta_notAcked R t g c hpos.symm hghead.symm (Or.inl hr1) htk
  -- (M2): the record of `g` is the decision `c` recomputes from the members `g` reads
  have hrec := h.recd.2 g c hgM hgs4 hgm0 hpos.symm hghead.symm (Or.inl hr1) htk
  rw [hpos] at hrec
  have hXk := TC.ta_kinds (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  have hnew := TC.ds_decideDfs_new (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz
  generalize hX : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
    (viewOf (R.lt t c)) (TC.msAt R t g) (decode (R.lt t g).reg).gsz = X at hrec hXk hnew
  have hk : (decode (R.lt t g).reg).dkind = X.kind := congrArg Reg.dkind hrec
  have hp : (decode (R.lt t g).reg).dport = X.port := congrArg Reg.dport hrec
  have hn : (decode (R.lt t g).reg).dnew = X.new := congrArg Reg.dnew hrec
  -- the members: all at the node, in `DEC`, in DFS mode with head `lab c`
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
  have hdt : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      (decode (R.lt t a).reg).dtgt = (decode (R.lt t g).reg).dtgt := by
    intro a ha hsa
    have he := congrArg (fun l => l.getD 3 0) (h.sync.1 a g ha hsa hgM hgs4)
    simp only [decRec] at he
    simpa using he
  have hnack : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      R.pos t a = R.pos t c → (decode (R.lt t a).reg).head = R.lab c → ¬ TC.Acked R t a := by
    intro a ha hsa hpa hha hA
    exact htk ((hA c hpa.symm hha.symm (Or.inl hr1)).trans (hdt a ha hsa))
  -- the members `g` reads are order-free
  have hgrp : ∀ a, R.pos t a = R.pos t g → ((R.lt t a).mem.data.val = 2 ∨
      (R.lt t a).mem.data.val = 3) →
      (decode (R.lt t a).reg).mode = 0 ∧ (decode (R.lt t a).reg).head = R.lab c :=
    fun a _ ha => ⟨(hall a ha).2.1, (hall a ha).2.2.1⟩
  have member (v : View)
      (hv : v ∈ (viewOf (R.lt t g) :: sh_osOf (coLights (R.pos t) (R.lt t) g)).filter isMem) :
      ∃ a, IsMember R t a ∧ v = viewOf (R.lt t a) := by
    obtain ⟨a, ha, -, rfl⟩ := TC.ta_member_at R t g v hv
    exact ⟨a, ha, rfl⟩
  have homei : R.pos t c = home c := h.tree.1 c hr1
  have hok : TC.MsOk (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c))
      ((viewOf (R.lt t g) :: sh_osOf (coLights (R.pos t) (R.lt t) g)).filter isMem) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hl
      obtain ⟨x, _, rfl⟩ := member a ha
      obtain ⟨y, _, rfl⟩ := member b hb
      simp only [viewOf, ARun.label_eq, Option.getD_some] at hl
      rw [R.hlab hl]
    · intro a ha b hb ra rb hf he hp'
      exact TC.ta_anch R h g a ha b hb ra rb hf he hp'
    · intro a ha b hb hj' he
      obtain ⟨x, hx, rfl⟩ := member a ha
      obtain ⟨y, hy, rfl⟩ := member b hb
      rw [h.jobs.1 x y hx hy hj' he]
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := member a ha
      obtain ⟨hpx, hmx, hhx, hsx⟩ := hall x hx
      have jx := h.jobx x c hx hmx (Or.inr (Or.inr (Or.inr ⟨hsx, hnack x hx hsx hpx hhx⟩)))
        hhx.symm
      rw [← homei] at jx
      show (decode (R.lt t x).reg).job ≤ (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).length
      obtain ⟨jx1, jx2⟩ := jx
      by_cases hlt : (decode (R.lt t c).reg).ptr +
          (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab x)).card <
          (probeOrder (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
            (decode (R.lt t c).reg)).length
      · have := jx1 hlt; omega
      · have := jx2 (Nat.le_of_not_lt hlt); omega
  have hagree := TC.ack_agree R t g c hpos.symm hgM hr1 hgrp (R.G.degree (R.pos t c))
    (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t g).reg).gsz hok
  have hXF : X = decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) ((sh_osOf (coLights (R.pos t) (R.lt t) c)).filter
        (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t c)).lab))
        (decode (R.lt t g).reg).gsz :=
    hX.symm.trans hagree.symm
  rw [← hXF]
  refine ⟨fun hk2X => ?_, fun c' hc' => ?_⟩
  swap
  · have hag := h.sync.1 c' g hc'.1 hc'.2.1 hgM hgs4
    simp only [decRec, List.cons.injEq] at hag
    rw [← hk, ← hag.1]; exact hc'.2.2.1
  have hk2' : (decode (R.lt t g).reg).dkind = 2 := hk.trans hk2X
  have hfwd := TC.ta_fwd hX hk2X
  have hperm := TC.ta_perm_all R t g hgM (fun j hj => (hall j hj).1.trans hpos.symm)
  obtain ⟨y, hy, hy'⟩ := hnew hk2X
  rcases hy' with hy0 | ⟨v, hv, -, hvl⟩
  · -- no unsettled member: the target is the root's home, which is visited
    exfalso
    obtain ⟨a, -, hdn, hor⟩ := h.mode.2.2.1 g hgM hgm0 hgs4 (Or.inl hk2')
    have hla : R.lab a = 0 := by
      have := hdn hk2'
      rw [hn, hy, hy0] at this
      omega
    obtain ⟨hr1a, -⟩ := h.root a hla
    have hhome : home a = TC.mvP R.G (R.pos t c) (decode (R.lt t g).reg).dport := by
      rcases hor with ⟨-, hh⟩ | ⟨-, h2a, -⟩
      · rw [hh, hpos]
      · omega
    have hvis := h.homes.2.1 a (Or.inl hr1a)
    obtain ⟨m, hm, hjob, hres, hport⟩ := hfwd
    obtain ⟨jm, hjmM, -, rfl⟩ := TC.ta_member_at R t g m hm
    obtain ⟨hjmpos, hjmm0, hjmhead, hjms4⟩ := hall jm hjmM
    have hnAm : ¬ TC.Acked R t jm := hnack jm hjmM hjms4 hjmpos hjmhead
    have hpr := (h.probe jm c hjmM hjmm0 (Or.inr ⟨hjms4, hnAm⟩) hjob hjmhead.symm).1
    have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
      rw [← TC.resolve_perm hperm (TC.ta_anch R h g)]
      exact hres
    have hnv := hpr hres'
    rw [← homei] at hnv
    have e1 : (decode (R.lt t g).reg).dport = (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).getD
          ((decode (R.lt t jm).reg).job - 1) 0 := by
      rw [hp, hport]
      try rfl
    exact hnv (by rw [← e1, ← hhome]; exact hvis)
  · -- the designee `j`
    obtain ⟨j, hjm, -, rfl⟩ := TC.ta_member_at R t g v hv
    have hjs4 := (hall j hjm).2.2.2
    have hag := h.sync.1 g j hgM hgs4 hjm hjs4
    simp only [decRec, List.cons.injEq] at hag
    obtain ⟨a1, a2, a3, -⟩ := hag
    have hlj : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
    have hjD : TC.DesigF R t j := ⟨hjm, hjs4, by rw [← a1]; exact hk2',
      by rw [← a3, hn, hy, ← hvl, hlj]⟩
    obtain ⟨m1, m2, -, -⟩ := h.recd.1 j hjD
    have hhead : (decode (R.lt t j).reg).head = R.lab c := (hall j hjm).2.2.1
    exact ⟨j, hjD, by rw [m1, hhead], by rw [m2, ← a2, hp]⟩
set_option maxHeartbeats 1000000 in
/-- A helper owner's self-acknowledgement (as `TC.ta_ackH`). -/
theorem TC.co_ackH {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (c : Fin k) (h3 : (R.lt t c).mem.data.val = 3)
    (hs4 : (decode (R.lt t c).reg).stage = 4) (hm0 : (decode (R.lt t c).reg).mode = 0)
    (hlh : R.lab c = (decode (R.lt t c).reg).head)
    (hlen : ((TC.msAt R t c).filter (fun v => [4].contains v.r.stage)).length =
      (decode (R.lt t c).reg).gsz)
    (htk : (decode (R.lt t c).reg).tick ≠ (decode (R.lt t c).reg).dtgt) :
    ((decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (TC.msAt R t c) (decode (R.lt t c).reg).gsz).kind = 2 →
      ∃ j, TC.DesigF R t j ∧ (decode (R.lt t j).reg).par = R.lab c + 1 ∧
        (decode (R.lt t j).reg).pAt + 1 = (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (TC.msAt R t c) (decode (R.lt t c).reg).gsz).port + 1) ∧
    (∀ c', TC.DesigF R t c' → (decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c))
      (TC.msAt R t c) (decode (R.lt t c).reg).gsz).kind = 2) := by
  have hmem : IsMember R t c := Or.inr h3
  have hM2 := h.recd.2 c c hmem hs4 hm0 rfl hlh (Or.inr hmem) htk
  have hek : (decode (R.lt t c).reg).dkind = (decideDfs (R.G.degree (R.pos t c))
      (sh_revOf (R.G.rev (R.pos t c))) (viewOf (R.lt t c)) (TC.msAt R t c)
      (decode (R.lt t c).reg).gsz).kind := by
    have := congrArg Reg.dkind hM2
    simpa [withDec] using this
  refine ⟨fun hk2 => ?_, fun c' hc' => ?_⟩
  swap
  · have hag := h.sync.1 c' c hc'.1 hc'.2.1 hmem hs4
    simp only [decRec, List.cons.injEq] at hag
    rw [← hek, ← hag.1]; exact hc'.2.2.1
  have hnew := TC.ds_decideDfs_new (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz hk2
  have hfwd := TC.ta_fwd rfl hk2
  generalize hdd : decideDfs (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (TC.msAt R t c) (decode (R.lt t c).reg).gsz = d
    at hk2 hM2 hnew hfwd ⊢
  have ek := congrArg Reg.dkind hM2
  have ep := congrArg Reg.dport hM2
  have en := congrArg Reg.dnew hM2
  simp only [withDec] at ek ep en
  have hk2' : (decode (R.lt t c).reg).dkind = 2 := ek.trans hk2
  have hDfs : TC.DfsRec R t c := ⟨hmem, hs4, hm0, Or.inr (Or.inl hk2')⟩
  have hnA : ¬ TC.Acked R t c := TC.ta_notAcked R t c c rfl hlh (Or.inr hmem) htk
  have hcard := (h.count c hDfs).2 hnA
  have hall := TC.ta_allDec R t c _ hmem hs4 hcard hlen
  obtain ⟨y, hy, hy'⟩ := hnew
  rcases hy' with hy0 | ⟨v, hv, hv2, hvl⟩
  · -- no unsettled member: the target is the root's home, which is visited
    exfalso
    obtain ⟨a, -, hdn, hor⟩ := h.mode.2.2.1 c hmem hm0 hs4 (Or.inl hk2')
    have hla : R.lab a = 0 := by
      have := hdn hk2'
      rw [en, hy, hy0] at this
      omega
    obtain ⟨hr1a, -⟩ := h.root a hla
    have hhome : home a = TC.mvP R.G (R.pos t c) (decode (R.lt t c).reg).dport := by
      rcases hor with ⟨-, hh⟩ | ⟨-, h2a, -⟩
      · exact hh
      · omega
    have hvis := h.homes.2.1 a (Or.inl hr1a)
    obtain ⟨m, hm, hjob, hres, hport⟩ := hfwd
    obtain ⟨jm, hjmM, hjmpos, rfl⟩ := TC.ta_member_at R t c m hm
    have hjms4 := (hall jm hjmM).2
    obtain ⟨gm, gh⟩ := h.grp.1 c jm hmem hs4 hm0 (Or.inr (Or.inl hk2')) hnA hjmM hjmpos
    have hag := h.sync.1 c jm (Or.inr h3) hs4 hjmM hjms4
    simp only [decRec, List.cons.injEq] at hag
    have hnAm : ¬ TC.Acked R t jm := TC.ta_notAcked R t jm c hjmpos.symm (by rw [gh, ← hlh])
      (Or.inr hmem) (by rw [← hag.2.2.2.1]; exact htk)
    have hpr := (h.probe jm c hjmM gm (Or.inr ⟨hjms4, hnAm⟩) hjob (by rw [gh, ← hlh])).1
    have hres' : resolve (TC.allMs R t) (viewOf (R.lt t jm)) = none := by
      rw [← TC.resolve_perm (TC.ta_perm_all R t c hmem (fun j hj => (hall j hj).1))
        (TC.ta_anch R h c)]
      exact hres
    have hnv := hpr hres'
    obtain ⟨o', ho', -, hh⟩ := h.mode.1 c hmem hm0
    have hoc : o' = c := R.hlab (ho'.trans hlh.symm)
    rw [hoc] at hh
    have homeC : home c = R.pos t c := by simpa [TC.baseOf, hs4] using hh
    rw [homeC] at hnv
    have e1 : (decode (R.lt t c).reg).dport = (probeOrder (R.G.degree (R.pos t c))
        (sh_revOf (R.G.rev (R.pos t c))) (decode (R.lt t c).reg)).getD
          ((decode (R.lt t jm).reg).job - 1) 0 := by
      rw [ep, hport]
      try rfl
    exact hnv (by rw [← e1, ← hhome]; exact hvis)
  · -- the designee `j`
    obtain ⟨j, hjm, hjpos, rfl⟩ := TC.ta_member_at R t c v hv
    have hj2 : (R.lt t j).mem.data.val = 2 := hv2
    have hjs4 := (hall j hjm).2
    have hag := h.sync.1 c j (Or.inr h3) hs4 hjm hjs4
    simp only [decRec, List.cons.injEq] at hag
    obtain ⟨a1, a2, a3, -⟩ := hag
    have hlj : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
    have hjD : TC.DesigF R t j := ⟨hjm, hjs4, by rw [← a1]; exact hk2',
      by rw [← a3, en, hy, ← hvl, hlj]⟩
    obtain ⟨m1, m2, -, -⟩ := h.recd.1 j hjD
    have hhead : (decode (R.lt t j).reg).head = (decode (R.lt t c).reg).head :=
      (h.group.2.1 j c hjm hmem hjs4 hs4).2.2.1
    exact ⟨j, hjD, by rw [m1, hhead, ← hlh], by rw [m2, ← a2, ep]⟩


/-! ## One step along the run -/

/-- An unsettled agent stays unsettled or settles. -/
theorem TC.co_role2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h2 : (R.lt t c).mem.data.val = 2) :
    (R.lt (t + 1) c).mem.data.val = 1 ∨ (R.lt (t + 1) c).mem.data.val = 2 := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hout, -, hrol, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
    have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
    rw [hrol, ← hstep]
    rcases TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) with e | e
    · exact Or.inl e
    · right; rw [e]; exact h2
  · obtain ⟨-, hl⟩ := R.hidle t c ha
    right; rw [hl]; exact h2

/-- An unsettled agent with `last = 0` keeps `last = 0`. -/
theorem TC.co_last0 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (h2 : (R.lt t c).mem.data.val = 2) (hl : (decode (R.lt t c).reg).last = 0) :
    (decode (R.lt (t + 1) c).reg).last = 0 := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  by_cases ha : c ∈ R.act t
  · obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t c ha (hkk c) (hne c)
    have hstep : stepMember (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t c)).role = 2 from h2]
    obtain ⟨-, -, -, -, e_last, -⟩ := TC.tk_fin hdec
    rw [e_last, ← hstep]
    rcases TC.ta_member (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) with e | e | ⟨-, -, -, h3, -⟩
    · rw [e]; show min (decode (R.lt t c).reg).last _ = 0; rw [hl]; simp
    · rw [e]; simp
    · exfalso; have : (R.lt t c).mem.data.val = 3 := h3; omega
  · obtain ⟨-, hl'⟩ := R.hidle t c ha; rw [hl']; exact hl

/-- A designated forward member that becomes an owner was acknowledged, and has `last = 0`. -/
theorem TC.co_exec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (hdr : TC.DesR R t)
    (c : Fin k) (hc : TC.DesigF R t c) (hc' : TC.Own R (t + 1) c) :
    TC.Acked R t c ∧ (decode (R.lt (t + 1) c).reg).last = 0 := by
  have h2 := hdr c hc
  have hm0 : (decode (R.lt t c).reg).mode = 0 :=
    h.dsync.1 c hc.1 hc.2.1 (Or.inr (Or.inl hc.2.2.1))
  refine ⟨?_, TC.co_last0 R h c h2 (h.recd.1 c hc).2.2.2⟩
  have hg := TC.gc_run R h c hc.1
  unfold TC.GcR at hg
  rcases hg with ⟨hrole, -⟩ | ⟨-, -, hA, -⟩ | ⟨h3, -⟩ | ⟨h0, -⟩
  · exfalso
    unfold TC.Own at hc'
    rw [hrole, h2] at hc'
    rcases hc' with e | e <;> simp at e
  · exact hA hm0
  · exfalso; have := hc.2.1; omega
  · exfalso; have := hc.2.1; omega

/-- A fresh designated forward member: the owner `a` of its head stands at its node and keeps its
tick, which differs from the member's `dtgt`. -/
theorem TC.co_freshTick {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (c : Fin k)
    (hc0 : ¬ TC.TreeAg R t c) (hcD : TC.DesigF R (t + 1) c) :
    ∃ a, R.lab a = (decode (R.lt t c).reg).head ∧ R.pos (t + 1) a = R.pos t c ∧
      (decode (R.lt (t + 1) a).reg).tick = (decode (R.lt t a).reg).tick ∧
      (decode (R.lt (t + 1) a).reg).tick ≠ (decode (R.lt (t + 1) c).reg).dtgt ∧
      (decode (R.lt (t + 1) c).reg).head = (decode (R.lt t c).reg).head := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have h2 : (R.lt t c).mem.data.val = 2 := by
    have hn1 : ¬ (R.lt t c).mem.data.val = 1 := fun e => hc0 (Or.inl e)
    have hn3 : ¬ (R.lt t c).mem.data.val = 3 := fun e => hc0 (Or.inr (Or.inl e))
    have := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    omega
  have hmem : IsMember R t c := Or.inl h2
  have hg := TC.gc_run R h c hmem
  unfold TC.GcR at hg
  rcases hg with ⟨-, -, -, -, -, hst, hrec, -⟩ | ⟨-, -, -, -, hcs⟩ |
    ⟨hs3, hm0, -, -, hs4', -, -, hhead, -, a, hapos, hla, ha, -, hrec⟩ |
    ⟨-, -, -, -, -, -, -, -, -, a, -, -, -, hrec⟩
  · exfalso
    have hs4 : (decode (R.lt t c).reg).stage = 4 := hst.mp hcD.2.1
    have hr := hrec hs4
    simp only [decRec, List.cons.injEq] at hr
    exact hc0 (Or.inr (Or.inr ⟨hmem, hs4, by rw [← hr.1]; exact hcD.2.2.1,
      by rw [← hr.2.2.1]; exact hcD.2.2.2⟩))
  · exfalso
    rcases hcs with ⟨-, -, -, hs0, -⟩ | ⟨-, -, hr1, -⟩ | ⟨-, -, -, -, hs0, -⟩
    · have := hcD.2.1; omega
    · have := hcD.1; unfold IsMember at this; omega
    · have := hcD.2.1; omega
  · obtain ⟨hall, hnack⟩ := TC.st_fresh0 R h c hmem hm0 hs3 hs4'
    obtain ⟨hpa, -, hta⟩ := TC.st_tick R h c hmem hs3
      (fun b hb => ⟨(hall b hb).1, (hall b hb).2.1⟩) (fun g hg hg4 _ => hnack g hg hg4) a hla ha
    have hsc : ∀ x ∈ (decode (R.lt t a).reg).toList, x ≤ k + D + 8 := by
      have := sh_run_selfOk R t a
      rw [hkk a] at this
      exact this
    have btk : (decode (R.lt t a).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
    have hdt := congrArg (fun l => l.getD 3 0) hrec
    simp [decRec, withDec, TC.st_oreg_tick, viewOf] at hdt
    refine ⟨a, hla, by rw [hpa, hapos], hta, ?_, hhead⟩
    rw [hta, hdt]
    omega
  · exfalso
    have hk := congrArg (fun l => l.getD 0 0) hrec
    simp only [decRec, withDec, List.map_cons, List.getD_cons_zero] at hk
    rw [hcD.2.2.1] at hk
    exact TC.ds_decideRet_kind _ _ _ _ _ (TC.co_min2 (by omega) hk)

/-- **One step of an owner**: `last` and `tick` kept, or an acknowledgement (the tick changes);
an acknowledgement keeps `last` unless it names a designated forward member `j` with
`pAt j + 1 = last`, and every designated forward member forces that case. -/
theorem TC.co_own {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (p : Fin k)
    (hp : TC.Own R t p) :
    ((decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last ∧
      (decode (R.lt (t + 1) p).reg).tick = (decode (R.lt t p).reg).tick) ∨
    ((decode (R.lt (t + 1) p).reg).tick ≠ (decode (R.lt t p).reg).tick ∧ ∃ b : Prop,
      (¬ b → (decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last) ∧
      (b → ∃ j, TC.DesigF R t j ∧ (decode (R.lt t j).reg).par = R.lab p + 1 ∧
        (decode (R.lt t j).reg).pAt + 1 = (decode (R.lt (t + 1) p).reg).last) ∧
      (∀ c, TC.DesigF R t c → b)) := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t p).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t p
    rw [hkk p] at this
    exact this
  have btk : (decode (R.lt t p).reg).tick ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  have blast : (decode (R.lt t p).reg).last ≤ k + D + 8 := hsc _ (by simp [Reg.toList])
  by_cases ha : p ∈ R.act t
  swap
  · obtain ⟨-, hl⟩ := R.hidle t p ha; left; rw [hl]; exact ⟨rfl, rfl⟩
  obtain ⟨out, hout, hdec, -, -⟩ := TC.tk_bridge R t p ha (hkk p) (hne p)
  obtain ⟨-, -, -, -, e_last, -⟩ := TC.tk_fin hdec
  obtain ⟨e_tick, -⟩ := TC.st_fin hdec
  have hv : (viewOf (R.lt t p)).r = decode (R.lt t p).reg := rfl
  have jle : ∀ j, TC.DesigF R t j → (decode (R.lt t j).reg).par = R.lab p + 1 →
      (decode (R.lt t j).reg).pAt + 1 ≤ k + D + 8 := by
    intro j hj hjp
    obtain ⟨hq, -⟩ := h.port j p (Or.inr (Or.inr hj)) (by omega) hjp.symm
    omega
  rw [e_last, e_tick]
  rcases hp with hr1 | hr3
  · have hstep : stepSettled (R.G.degree (R.pos t p)) (sh_revOf (R.G.rev (R.pos t p)))
        (viewOf (R.lt t p)) (sh_osOf (coLights (R.pos t) (R.lt t) p)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t p)).role = 1 from hr1]
    rcases TC.co_setStep (R.G.degree (R.pos t p)) (sh_revOf (R.G.rev (R.pos t p)))
        (viewOf (R.lt t p)) (sh_osOf (coLights (R.pos t) (R.lt t) p)) with
      ⟨el, et⟩ | ⟨g0, hg0, hdecs, htick, hg0st, et, el⟩
    · left
      rw [hstep, hv] at el et
      rw [el, et]
      exact ⟨min_eq_left blast, min_eq_left btk⟩
    · right
      rw [hstep] at el et
      obtain ⟨hX2, hXall⟩ := TC.co_ackS R h p hr1 g0 hg0 hdecs htick hg0st
      refine ⟨?_, _, fun hnb => ?_, fun hb => ?_, hXall⟩
      · rw [et, hv]; omega
      · rw [el, (TC.co_lastX _ _ _ _ _).1 hnb, hv]; exact min_eq_left blast
      · obtain ⟨j, hj, hjp, hjq⟩ := hX2 hb
        refine ⟨j, hj, hjp, ?_⟩
        rw [el, (TC.co_lastX _ _ _ _ _).2 hb, ← hjq]
        exact (min_eq_left (jle j hj hjp)).symm
  · have hstep : stepMember (R.G.degree (R.pos t p)) (sh_revOf (R.G.rev (R.pos t p)))
        (viewOf (R.lt t p)) (sh_osOf (coLights (R.pos t) (R.lt t) p)) = out := by
      rw [← hout]; simp only [step, show (viewOf (R.lt t p)).role = 3 from hr3]
    have eV : viewOf (R.lt t p) = ⟨R.lab p, (R.lt t p).mem.data.val, decode (R.lt t p).reg⟩ := by
      simp [viewOf, ARun.label_eq R t p]
    rcases TC.co_memStep (R.G.degree (R.pos t p)) (sh_revOf (R.G.rev (R.pos t p)))
        (viewOf (R.lt t p)) (sh_osOf (coLights (R.pos t) (R.lt t) p)) with
      ⟨el, et⟩ | ⟨o, ho⟩ | ⟨hs4, hm0, hlh, -, hlen, htk, hreg⟩
    · left
      rw [hstep, hv] at el et
      rw [el, et]
      exact ⟨min_eq_left blast, min_eq_left btk⟩
    · exfalso
      rcases TC.st_desig _ _ _ _ _ _ ho with hl | ⟨v, hv', hv2, hvl⟩
      · rw [eV] at hl
        have := (h.root p hl).1
        omega
      · rcases List.mem_cons.1 (List.mem_of_mem_filter hv') with e | e
        · subst e
          have : (R.lt t p).mem.data.val = 2 := hv2
          omega
        · exact TC.bs_os_lab R t p v e hvl
    · right
      rw [hstep] at hreg
      rw [eV] at hlh
      dsimp only at hlh
      have hreg' : out.reg = (decideDfs (R.G.degree (R.pos t p)) (sh_revOf (R.G.rev (R.pos t p)))
          (viewOf (R.lt t p)) (TC.msAt R t p) (decode (R.lt t p).reg).gsz).oreg := hreg
      obtain ⟨hX2, hXall⟩ := TC.co_ackH R h p hr3 hs4 hm0 hlh hlen htk
      refine ⟨?_, _, fun hnb => ?_, fun hb => ?_, hXall⟩
      · rw [hreg', TC.st_oreg_tick, hv]; omega
      · rw [hreg', (TC.co_lastX _ _ _ _ _).1 hnb, hv]; exact min_eq_left blast
      · obtain ⟨j, hj, hjp, hjq⟩ := hX2 hb
        refine ⟨j, hj, hjp, ?_⟩
        rw [hreg', (TC.co_lastX _ _ _ _ _).2 hb, ← hjq]
        exact (min_eq_left (jle j hj hjp)).symm

/-- An owner of a designated forward member that has not acknowledged it does not move. -/
theorem TC.co_ownPos {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (p c : Fin k)
    (hp : TC.Own R t p) (hc : TC.DesigF R t c) (hpar : (decode (R.lt t c).reg).par = R.lab p + 1)
    (htk : (decode (R.lt t p).reg).tick ≠ (decode (R.lt t c).reg).dtgt) :
    R.pos (t + 1) p = R.pos t p := by
  rcases hp with hr1 | hr3
  · exact (TC.st_srun R h p hr1).1
  have hm : IsMember R t p := Or.inr hr3
  have hhc : (decode (R.lt t c).reg).head = R.lab p := by
    have := (h.recd.1 c hc).1; omega
  have hm0c : (decode (R.lt t c).reg).mode = 0 :=
    h.dsync.1 c hc.1 hc.2.1 (Or.inr (Or.inl hc.2.2.1))
  have hg := TC.gc_run R h p hm
  unfold TC.GcR at hg
  rcases hg with ⟨-, -, -, -, -, -, -, hpos, -⟩ | ⟨hs4, -, hA, -⟩ | ⟨-, -, -, hpos, -⟩ |
    ⟨-, -, -, hpos, -⟩
  · rcases hpos with e | ⟨-, hs12, -⟩
    · exact e
    · exfalso
      apply htk
      refine h.sync.2 c p hc.1 hc.2.1 hm0c (Or.inr (Or.inl hc.2.2.1)) ⟨p, hm, ?_, ?_⟩ hhc.symm
      · rcases hs12 with e | e <;> omega
      · rcases hs12 with e | e <;> omega
  · exfalso
    have hg2 := h.group.2.1 p c hm hc.1 hs4 hc.2.1
    have hag := h.sync.1 p c hm hs4 hc.1 hc.2.1
    simp only [decRec, List.cons.injEq] at hag
    have hAp := hA (by rw [hg2.2.1]; exact hm0c)
    apply htk
    rw [← hag.2.2.2.1]
    exact hAp p rfl (by rw [hg2.2.2.1, hhc]) (Or.inr hm)
  · exact hpos
  · exact hpos

/-! ## One round -/

/-- **One round of the child order** (with the private helpers `TC.DesR` and `TC.CoTr`). -/
theorem TC.co_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) (hdr : TC.DesR R t) (htr : TC.CoTr R t) :
    TC.ChildOrd R (t + 1) (TC.nextDisc R t disc) ∧ TC.DesR R (t + 1) ∧ TC.CoTr R (t + 1) := by
  have h' := TC.cert_succ R hroot hinit ht h
  have hkeep := TC.tree_keep R hroot hinit ht h
  have hdr1 : TC.DesR R (t + 1) := by
    intro c hc
    have h2 : (R.lt t c).mem.data.val = 2 := by
      by_cases hc0 : TC.TreeAg R t c
      · obtain ⟨-, -, -, -, -, -, -, kdes⟩ := hkeep c hc0
        exact hdr c (kdes hc).1
      · obtain ⟨-, hne, -, -⟩ := h.basic
        have hn1 : ¬ (R.lt t c).mem.data.val = 1 := fun e => hc0 (Or.inl e)
        have hn3 : ¬ (R.lt t c).mem.data.val = 3 := fun e => hc0 (Or.inr (Or.inl e))
        have := hne c
        have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
        omega
    have hm := hc.1
    unfold IsMember at hm
    rcases TC.co_role2 R h c h2 with e | e <;> omega
  have hO3 : ∀ p, TC.Own R t p →
      (decode (R.lt (t + 1) p).reg).tick = (decode (R.lt t p).reg).tick →
      (decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last := by
    intro p hp he
    rcases TC.co_own R h p hp with ⟨el, -⟩ | ⟨hne, -⟩
    · exact el
    · exact absurd he hne
  have hk' : ∀ c, TC.TreeAg R t c → TC.TreeAg R (t + 1) c ∧ (TC.Own R t c → TC.Own R (t + 1) c) ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par ∧
      (decode (R.lt (t + 1) c).reg).pAt = (decode (R.lt t c).reg).pAt ∧
      (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t c).reg).sib ∧
      (TC.DesigF R (t + 1) c → TC.DesigF R t c ∧ R.pos (t + 1) c = R.pos t c ∧
        decode (R.lt (t + 1) c).reg = decode (R.lt t c).reg) := by
    intro c hc
    obtain ⟨k1, k2, k3, k4, -, k6, -, k8⟩ := hkeep c hc
    exact ⟨k1, k2, k3, k4, k6, k8⟩
  have hf : ∀ c, TC.TreeAg R (t + 1) c → ¬ TC.TreeAg R t c → TC.DesigF R (t + 1) c ∧
      ¬ TC.Own R (t + 1) c ∧ ∃ o, TC.Own R t o ∧ (decode (R.lt (t + 1) c).reg).par = R.lab o + 1 ∧
        (decode (R.lt (t + 1) c).reg).sib = (decode (R.lt t o).reg).last ∧
        (decode (R.lt (t + 1) o).reg).last = (decode (R.lt t o).reg).last ∧
        R.pos (t + 1) o = R.pos (t + 1) c ∧
        (decode (R.lt (t + 1) o).reg).tick ≠ (decode (R.lt (t + 1) c).reg).dtgt := by
    intro c hc1 hc0
    obtain ⟨hcD, hposc, o, hlo, ho, -, hpo, -, -, -, hso, -⟩ :=
      TC.tree_fresh R hroot hinit ht h c hc1 hc0
    obtain ⟨a, hla, hpa, hta, htn, hhead⟩ := TC.co_freshTick R h c hc0 hcD
    have hao : a = o := R.hlab (by rw [hla, hlo, hhead])
    subst hao
    refine ⟨hcD, ?_, a, ho, hpo, hso, hO3 a ho hta, by rw [hpa, hposc], htn⟩
    intro hown
    have := hdr1 c hcD
    unfold TC.Own at hown
    omega
  have h1 : ∀ p, TC.Own R t p →
      (decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last ∨
      ∃ j, TC.DesigF R t j ∧ (decode (R.lt t j).reg).par = R.lab p + 1 ∧
        (decode (R.lt t j).reg).pAt + 1 = (decode (R.lt (t + 1) p).reg).last := by
    intro p hp
    rcases TC.co_own R h p hp with ⟨el, -⟩ | ⟨-, b, hb1, hb2, -⟩
    · exact Or.inl el
    · by_cases hb : b
      · exact Or.inr (hb2 hb)
      · exact Or.inl (hb1 hb)
  have h2 : ∀ p c, TC.Own R t p → TC.DesigF R t c → (decode (R.lt t c).reg).par = R.lab p + 1 →
      (decode (R.lt t p).reg).tick ≠ (decode (R.lt t c).reg).dtgt →
      ((decode (R.lt (t + 1) p).reg).last = (decode (R.lt t p).reg).last ∧
        (decode (R.lt (t + 1) p).reg).tick = (decode (R.lt t p).reg).tick ∧
        R.pos (t + 1) p = R.pos t p) ∨
      (decode (R.lt (t + 1) p).reg).last = (decode (R.lt t c).reg).pAt + 1 := by
    intro p c hp hc hpar htk
    rcases TC.co_own R h p hp with ⟨el, et⟩ | ⟨-, b, -, hb2, hb3⟩
    · exact Or.inl ⟨el, et, TC.co_ownPos R h p c hp hc hpar htk⟩
    · right
      obtain ⟨j, hj, -, hjq⟩ := hb2 (hb3 c hc)
      rw [TC.co_uniq R h j c hj hc] at hjq
      omega
  obtain ⟨r1, r2⟩ := TC.co_core R h hco htr (TC.co_uniq R h') hk' hf
    (fun c hc hc' => TC.co_exec R h hdr c hc hc') h1 h2
  exact ⟨r1, hdr1, r2⟩

/-! ## Along the run -/

/-- The child order after the start phase: one tree agent (the root, label `0`), no record. -/
theorem TC.co_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t1 : ℕ}
    (hinit : InitState R t1) :
    TC.ChildOrd R t1 (fun _ => 0) ∧ TC.DesR R t1 ∧ TC.CoTr R t1 := by
  have hc := TC.init_cases R hinit
  have hst : ∀ i, (decode (R.lt t1 i).reg).stage = 0 ∧ (decode (R.lt t1 i).reg).par = 0 ∧
      (decode (R.lt t1 i).reg).last = 0 := by
    intro i
    rcases hc i with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩
  have noD : ∀ c, ¬ TC.DesigF R t1 c := fun c hc' => by
    have := hc'.2.1; have := (hst c).1; omega
  have ownL : ∀ c, TC.Own R t1 c → R.lab c = 0 := by
    intro c ho
    rcases hc c with ⟨e, -⟩ | ⟨-, e, -⟩
    · exact e
    · rcases ho with h | h <;> omega
  have treeOwn : ∀ c, TC.TreeAg R t1 c → TC.Own R t1 c :=
    fun c h => (TC.co_treeCases h).resolve_right (noD c)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun c h => absurd h (noD c), fun c p h => absurd h (noD c)⟩
  · intro a b ha hb _
    exact R.hlab ((ownL a (treeOwn a ha)).trans (ownL b (treeOwn b hb)).symm)
  · intro p c _ _ _ hpar; rw [(hst c).2.1] at hpar; omega
  · intro p _ hl; rw [(hst p).2.2] at hl; omega
  · intro c _ hp; rw [(hst c).2.1] at hp; omega
  · intro c _ hp; rw [(hst c).2.1] at hp; omega
  · intro c _ hc'; exact absurd hc' (noD c)

/-- The ghost homes and stamps along the run from the round `t1` after the start phase. -/
noncomputable def TC.coSeq {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t1 : ℕ) : ℕ → (Fin k → Fin n) × (Fin k → ℕ)
  | 0 => (fun i => R.pos t1 i, fun _ => 0)
  | m + 1 => (TC.nextHome R (t1 + m + 1) (TC.coSeq R t1 m).1,
      TC.nextDisc R (t1 + m) (TC.coSeq R t1 m).2)

/-- **The certificate and the child order on every round** after the start phase. -/
theorem TC.co_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t1 : ℕ} (hpre : ∀ s ≤ t1, Inv R s)
    (hinit : InitState R t1) (m : ℕ) :
    TC.Cert R (t1 + m) (TC.coSeq R t1 m).1 (TC.coSeq R t1 m).2 ∧
      TC.ChildOrd R (t1 + m) (TC.coSeq R t1 m).2 ∧ TC.DesR R (t1 + m) ∧ TC.CoTr R (t1 + m) := by
  induction m with
  | zero => exact ⟨TC.cert_init R hroot hpre hinit, TC.co_init R hinit⟩
  | succ m ih =>
    obtain ⟨h, hco, hdr, htr⟩ := ih
    obtain ⟨a, b, c⟩ := TC.co_succ R hroot hinit (Nat.le_add_right t1 m) h hco hdr htr
    exact ⟨TC.cert_succ R hroot hinit (Nat.le_add_right t1 m) h, a, b, c⟩

/-- **The first Retrace entry.** At the first Retrace entry `u0` after the start phase, the
traversal certificate and the child order hold at `u0 + 1` for some homes and stamps; every member
is in mode `1`, and a settled agent at its node has the largest stamp among the tree agents. -/
theorem TC.first_ret {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0)
    (hfirst : ∀ w, t0 ≤ w → w < u0 → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0)) :
    ∃ home disc, TC.Cert R (u0 + 1) home disc ∧ TC.ChildOrd R (u0 + 1) disc ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode = 1 ∧
        ∃ m, (R.lt (u0 + 1) m).mem.data.val = 1 ∧ R.pos (u0 + 1) m = R.pos (u0 + 1) i ∧
          ∀ c, TC.TreeAg R (u0 + 1) c → disc c ≤ disc m := by
  classical
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 :=
    ⟨t0, fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit1 : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have ht1 : Nat.find hex ≤ t0 := Nat.find_min' hex
    (fun i => by rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega)
  generalize Nat.find hex = t1 at hpre hinit1 ht1
  have hrun := TC.co_run R hroot hpre hinit1
  have hs : ∀ s, t1 ≤ s → TC.Cert R s (TC.coSeq R t1 (s - t1)).1 (TC.coSeq R t1 (s - t1)).2 ∧
      TC.ChildOrd R s (TC.coSeq R t1 (s - t1)).2 ∧ TC.DesR R s ∧ TC.CoTr R s := by
    intro s hs
    have := hrun (s - t1)
    rw [Nat.add_sub_cancel' hs] at this
    exact this
  have hHn : ∀ s, t1 ≤ s → (TC.coSeq R t1 (s + 1 - t1)).1 =
      TC.nextHome R (s + 1) (TC.coSeq R t1 (s - t1)).1 := by
    intro s hs
    rw [show s + 1 - t1 = (s - t1) + 1 by omega]
    show TC.nextHome R (t1 + (s - t1) + 1) _ = _
    rw [Nat.add_sub_cancel' hs]
  have hDn : ∀ s, t1 ≤ s → (TC.coSeq R t1 (s + 1 - t1)).2 =
      TC.nextDisc R s (TC.coSeq R t1 (s - t1)).2 := by
    intro s hs
    rw [show s + 1 - t1 = (s - t1) + 1 by omega]
    show TC.nextDisc R (t1 + (s - t1)) _ = _
    rw [Nat.add_sub_cancel' hs]
  have hmax : ∀ s, t1 ≤ s → ∀ c, TC.DesigF R s c → ∀ c', TC.TreeAg R s c' →
      (TC.coSeq R t1 (s - t1)).2 c' ≤ (TC.coSeq R t1 (s - t1)).2 c := by
    intro s hs1 c hc c' hc'
    obtain ⟨h, hco, -, -⟩ := hs s hs1
    have hm := (h.recd.1 c hc).1
    obtain ⟨a, ha, hao, -⟩ := h.tree.2.2.1 c (TC.co_desTree hc) (by omega)
    exact (hco.2.2.2.2.2 c a hc hao ha.symm).2 c' hc'
  have hJ := TC.first_ret_J R hroot hinit hu0 hE0 hfirst (fun s => (TC.coSeq R t1 (s - t1)).1)
    (fun s => (TC.coSeq R t1 (s - t1)).2) (fun s h1 _ => (hs s (by omega)).1)
    (fun s h1 _ => hmax s (by omega)) (fun s h1 _ => (hs s (by omega)).2.2.1)
    (fun s h1 _ => hHn s (by omega)) (fun s h1 _ => hDn s (by omega))
  exact ⟨_, _, (hs (u0 + 1) (by omega)).1, (hs (u0 + 1) (by omega)).2.1, hJ⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
