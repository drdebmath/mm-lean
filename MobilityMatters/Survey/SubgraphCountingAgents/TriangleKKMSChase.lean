module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

@[expose] public section

/-!
# Token-head rule, piece P9: the chase of the zombies

Piece P9 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P9 | `weak_chase` | PROVED |
| own variant (rule of hub task #6919), piece P9 | `chase` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSChase

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## Distances along pointers -/

/-- `v` reaches `F` along `d` steps of `N`. -/
inductive Dst {α : Type*} (F : α → Prop) (N : α → α → Prop) : α → ℕ → Prop
  | z {v : α} : F v → Dst F N v 0
  | s {v u : α} {d : ℕ} : N v u → Dst F N u d → Dst F N v (d + 1)

/-- Weaker conditions keep a distance. -/
theorem Dst.mono {α : Type*} {F F' : α → Prop} {N N' : α → α → Prop} (hF : ∀ v, F v → F' v)
    (hN : ∀ v u, N v u → N' v u) {v : α} {d : ℕ} (h : Dst F N v d) : Dst F' N' v d := by
  induction h with
  | z h => exact .z (hF _ h)
  | s h _ ih => exact .s (hN _ _ h) ih

/-- Steps that raise a key end within `n` steps. -/
theorem exists_dst {n : ℕ} {K : Type*} [LinearOrder K] {F G : Fin n → Prop}
    {N : Fin n → Fin n → Prop} (key : Fin n → K)
    (h : ∀ v, G v → F v ∨ ∃ u, N v u ∧ (F u ∨ (G u ∧ key v < key u))) {v : Fin n} (hv : G v) :
    ∃ d ≤ n, Dst F N v d := by
  have main : ∀ c v, G v → (Finset.univ.filter fun u => key v < key u).card ≤ c →
      ∃ d ≤ c + 1, Dst F N v d := by
    intro c
    induction c with
    | zero =>
      intro v hv hc
      rcases h v hv with h | ⟨u, hN, h | ⟨-, hk⟩⟩
      · exact ⟨0, by omega, .z h⟩
      · exact ⟨1, by omega, .s hN (.z h)⟩
      · have : 0 < (Finset.univ.filter fun u => key v < key u).card :=
          Finset.card_pos.mpr ⟨u, by simpa using hk⟩
        omega
    | succ c ih =>
      intro v hv hc
      rcases h v hv with h | ⟨u, hN, h | ⟨hG, hk⟩⟩
      · exact ⟨0, by omega, .z h⟩
      · exact ⟨1, by omega, .s hN (.z h)⟩
      · have hlt : (Finset.univ.filter fun x => key u < key x).card <
            (Finset.univ.filter fun x => key v < key x).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hk.trans hx]
          exact ⟨u, by simpa using hk, by simp⟩
        obtain ⟨d, hd, hD⟩ := ih u hG (by omega)
        exact ⟨d + 1, by omega, .s hN hD⟩
  obtain ⟨d, hd, hD⟩ := main _ v hv le_rfl
  have hlt : (Finset.univ.filter fun u => key v < key u).card < Fintype.card (Fin n) :=
    Finset.card_lt_univ_of_notMem (x := v) (by simp)
  rw [Fintype.card_fin] at hlt
  exact ⟨d, by omega, hD⟩

/-- A function of the settlers, read at their nodes. -/
theorem exists_key {R : PhaseRun tkRule w k} {t : ℕ} (hI : Rest R t) {K : Type*} (f0 : K)
    (f : Fin k → K) : ∃ key : Fin w.n → K, ∀ x, Se R t x → key (R.pos t x) = f x := by
  classical
  refine ⟨fun v => if h : ∃ x, Se R t x ∧ R.pos t x = v then f h.choose else f0, fun x hx => ?_⟩
  have h : ∃ y, Se R t y ∧ R.pos t y = R.pos t x := ⟨x, hx, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact congrArg f (hI.inj _ _ h.choose_spec.1 hx h.choose_spec.2)

/-! ## Hot nodes: where weak zombies of level `i` end -/

/-- A token of level at least `i` is at the node `v`. -/
def Tok (R : PhaseRun tkRule w k) (i t : ℕ) (v : Fin w.n) : Prop :=
  ∃ x, R.pos t x = v ∧
    ((Hd R t x ∧ i ≤ (rc R t x).gl) ∨ (Cy R t x ∧ i ≤ (rc R t x).tl))

/-- The node `v` has a token, a larger level, a strong grave or a strong zombie. -/
def Hot (R : PhaseRun tkRule w k) (i t : ℕ) (v : Fin w.n) : Prop :=
  Tok R i t v ∨
  (∃ x, R.pos t x = v ∧ Se R t x ∧ (i < (rc R t x).gl ∨ i ≤ (rc R t x).grave)) ∨
  ∃ b, R.pos t b = v ∧ (rc R t b).role ≤ 1 ∧ i ≤ (rc R t b).lvl

/-- The settler of `v` has no token, a level of at least `i`, and points to `u`. -/
def Nx (R : PhaseRun tkRule w k) (i t : ℕ) (v u : Fin w.n) : Prop :=
  ∃ x, Se R t x ∧ R.pos t x = v ∧ (rc R t x).head = false ∧ i ≤ (rc R t x).gl ∧
    Lead w v (rc R t x).nxt u

/-- All carried tokens have a level of at least `i`. -/
def CyH (R : PhaseRun tkRule w k) (i t : ℕ) : Prop := ∀ c, Cy R t c → i ≤ (rc R t c).tl

/-- A settler that is still marked as away has only zombies that brought a token. -/
def Aw (R : PhaseRun tkRule w k) (t : ℕ) : Prop :=
  ∀ x, Se R t x → (rc R t x).away = true → ∀ b, (rc R t b).role ≤ 1 → R.pos t b = R.pos t x →
    ∃ c, Cy R t c ∧ R.pos t c = R.pos t x

/-! ## Slots 7 and 8 -/

/-- A settler in slots 7 and 8. -/
theorem se78 {R : PhaseRun tkRule w k} {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {x : Fin k} (hx : Se R t x) :
    Se R (t + 1) x ∧ R.pos (t + 1) x = R.pos t x ∧ (rc R (t + 1) x).gl = (rc R t x).gl ∧
      (rc R (t + 1) x).head = (rc R t x).head ∧ (rc R (t + 1) x).nxt = (rc R t x).nxt := by
  obtain ⟨h1, h2, -⟩ := (run_slot78 R hM h9).2 x hx
  obtain ⟨a, g, v, e, h⟩ := rec78 R hM h9 x
  exact ⟨h1, h2, by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl⟩

/-- Tokens stay in slots 7 and 8. -/
theorem tok78 {R : PhaseRun tkRule w k} {t i : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {v : Fin w.n} (h : Tok R i t v) : Tok R i (t + 1) v := by
  obtain ⟨x, hp, ⟨hx, hl⟩ | ⟨hx, hl⟩⟩ := h
  · obtain ⟨h1, h2⟩ := hd78 R hM h9 hx
    exact ⟨x, h2.trans hp, Or.inl ⟨h1, by rw [(se78 hM h9 hx.1).2.2.1]; exact hl⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := cy78 R hM h9 hx
    exact ⟨x, h2.trans hp, Or.inr ⟨h1, by rw [h3]; exact hl⟩⟩

/-- Pointers stay in slots 7 and 8. -/
theorem nx78 {R : PhaseRun tkRule w k} {t i : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {v u : Fin w.n} (h : Nx R i t v u) : Nx R i (t + 1) v u := by
  obtain ⟨x, hx, hp, hh, hl, hL⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := se78 hM h9 hx
  exact ⟨x, h1, h2.trans hp, h4.trans hh, by rw [h3]; exact hl, by rw [h5]; exact hL⟩

/-- The levels of the carried tokens stay in slots 7 and 8. -/
theorem cyh78 {R : PhaseRun tkRule w k} {t i : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (h : CyH R i t) : CyH R i (t + 1) := by
  intro c hc
  have hr := role78 R hM h9 c
  rcases tkn78 R hM h9 (Or.inr hc) with h' | h'
  · have h1 := h'.1
    have h2 := hc.1
    unfold Se at h1; omega
  · rw [(cy78 R hM h9 h').2.2.1]; exact h c h'

/-- The grave of a node without zombies stays in slots 7 and 8. -/
theorem grv78 {R : PhaseRun tkRule w k} {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {x : Fin k} (hx : Se R t x)
    (hno : ∀ b, (rc R t b).role ≤ 1 → R.pos t b ≠ R.pos t x) :
    (rc R (t + 1) x).grave = (rc R t x).grave := by
  have hc := co78 R hM h9 x
  unfold slot78 at hc
  rw [ite_eq_left ((isS_ag R).mpr hx), settle78_eq (hM.se x hx).2.1] at hc
  have ha : (al R t x).any isZ = false := by
    rw [List.any_eq_false]
    intro y hy hz
    obtain ⟨b, hb, rfl⟩ := (mem_al R).mp hy
    exact hno b ((isZ_ag R).mp hz) hb
  rw [(step_stay R (by unfold Se at hx; omega) hc).1]
  simp [ha, ag]

/-- How a zombie moves in slots 7 and 8. -/
theorem mv78 {R : PhaseRun tkRule w k} {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a : Fin k} (ha : (rc R t a).role ≤ 1) :
    R.pos (t + 1) a = R.pos t a ∨ ∃ j, Ho R t j ∧ R.pos t j = R.pos t a ∧
      (rc R t j).head = false ∧ Lead w (R.pos t a) (rc R t j).nxt (R.pos (t + 1) a) ∧
      (t % 9 = 8 ∨ ((rc R t j).grave < (rc R t j).gl ∧
        ∀ b, (rc R t b).role ≤ 1 → R.pos t b = R.pos t a → (rc R t b).lvl < (rc R t j).gl)) := by
  obtain ⟨v, -, hc⟩ := zo78 R hM h9 ha
  rcases step_any R (t := t) (i := a) (by omega) with ⟨-, e, -⟩ | ⟨e, -, hl, -⟩
  · exact Or.inl e
  · rw [hc] at hl
    dsimp only at hl
    unfold pt at hl
    cases hps : psi (al R t a) with
    | none => rw [hps] at hl; exact absurd rfl hl.1
    | some s =>
      rw [hps] at hl
      dsimp only at hl
      obtain ⟨j, hj, rfl, hho⟩ := psi_some R hps
      split_ifs at hl with h1 h2
      · exact absurd rfl hl.1
      · refine Or.inr ⟨j, hho, hj, ?_, hl, ?_⟩
        · have h1 := (not_or.mp h1).1
          simpa [ag] using h1
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · right
            unfold weak78 at h2
            rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
            refine ⟨h2.1, fun b hb hp => ?_⟩
            exact of_decide_eq_true (h2.2 (ag R t b) (List.mem_filter.mpr
              ⟨(mem_al R).mpr ⟨b, hp, rfl⟩, (isZ_ag R).mpr hb⟩))
      · exact absurd rfl hl.1

/-- A zombie follows the pointer in slot 8, and in slot 7 when it is weak. -/
theorem mvH {R : PhaseRun tkRule w k} {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a x : Fin k} {u : Fin w.n} (ha : (rc R t a).role ≤ 1)
    (hx : Ho R t x) (hp : R.pos t x = R.pos t a) (hh : (rc R t x).head = false)
    (hno : ∀ c, Cy R t c → R.pos t c ≠ R.pos t a)
    (hw : t % 9 = 8 ∨ ((rc R t x).grave < (rc R t x).gl ∧
        ∀ b, (rc R t b).role ≤ 1 → R.pos t b = R.pos t a → (rc R t b).lvl < (rc R t x).gl))
    (hl : Lead w (R.pos t a) (rc R t x).nxt u) : R.pos (t + 1) a = u := by
  obtain ⟨v, -, hc⟩ := zo78 R hM h9 ha
  have hpt : pt t (al R t a) = (rc R t x).nxt := by
    unfold pt
    rw [psi_eq R hp hx fun y hy hyo => hM.inj y x hyo.1 hx.1 hy]
    dsimp only
    rw [ite_eq_right (by
      rintro (h | h)
      · rw [show (ag R t x).2.head = (rc R t x).head from rfl, hh] at h; simp at h
      · obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp h
        have hy := List.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := (mem_al R).mp hy.1
        exact hno z ⟨(isZ_ag R).mp hy.2, hyt⟩ hz), ite_eq_left (by
      rcases hw with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right
        unfold weak78
        rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨h1, fun y hy => ?_⟩
        have hy := List.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := (mem_al R).mp hy.1
        exact decide_eq_true (h2 z ((isZ_ag R).mp hy.2) hz))]
    rfl
  rw [hpt] at hc
  obtain ⟨-, -, h, -⟩ := step_go R (by omega) hc hl
  exact h

/-- **Hot nodes in slots 7 and 8**: in slot 7 they stay hot, in slot 8 the strong zombies may move to
the next node. -/
theorem hot78 {R : PhaseRun tkRule w k} {t i : ℕ} {aw : Prop} {r : Fin k → ℕ} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hQ : Chain R t r) (hC : CyH R i t) (hA : Aw R t)
    {v : Fin w.n} (h : Hot R i t v) :
    Hot R i (t + 1) v ∨ (t % 9 = 8 ∧ ∃ u, Nx R i (t + 1) v u ∧ Hot R i (t + 1) u) := by
  by_cases hT : Tok R i t v
  · exact Or.inl (Or.inl (tok78 hM h9 hT))
  have hno : ∀ c, Cy R t c → R.pos t c ≠ v := fun c hc hp => hT ⟨c, hp, Or.inr ⟨hc, hC c hc⟩⟩
  by_cases hG : ∃ x, Se R t x ∧ R.pos t x = v ∧ i < (rc R t x).gl
  · obtain ⟨x, hx, hp, hl⟩ := hG
    obtain ⟨h1, h2, h3, -⟩ := se78 hM h9 hx
    exact Or.inl (Or.inr (Or.inl ⟨x, h2.trans hp, h1, Or.inl (by rw [h3]; exact hl)⟩))
  have go : ∀ y, (rc R t y).role ≤ 1 → R.pos t y = v → i ≤ (rc R (t + 1) y).lvl →
      (∀ j, Se R t j → R.pos t j = v → i ≤ (rc R t j).gl ∧ ¬ ((rc R t j).grave < (rc R t j).gl ∧
        ∀ b, (rc R t b).role ≤ 1 → R.pos t b = v → (rc R t b).lvl < (rc R t j).gl)) →
      Hot R i (t + 1) v ∨ (t % 9 = 8 ∧ ∃ u, Nx R i (t + 1) v u ∧ Hot R i (t + 1) u) := by
    intro y hy hp hl hj
    have hr : (rc R (t + 1) y).role ≤ 1 := by rw [role78 R hM h9]; exact hy
    rcases mv78 hM h9 hy with e | ⟨j, hho, hpj, hh, hL, hw⟩
    · exact Or.inl (Or.inr (Or.inr ⟨y, e.trans hp, hr, hl⟩))
    · rw [hp] at hpj hL hw
      obtain ⟨g1, g2⟩ := hj j hho.1 hpj
      refine Or.inr ⟨hw.resolve_right g2, _, nx78 hM h9 ⟨j, hho.1, hpj, hh, g1, hL⟩,
        Or.inr (Or.inr ⟨y, rfl, hr, hl⟩)⟩
  rcases h with h | ⟨x, hp, hx, hl | hl⟩ | ⟨b, hp, hb, hl⟩
  · exact absurd h hT
  · exact absurd ⟨x, hx, hp, hl⟩ hG
  · have hgl := hl.trans (hQ.gr x hx)
    have hh : (rc R t x).head = false := by
      by_contra hh
      exact hT ⟨x, hp, Or.inl ⟨⟨hx, by simpa using hh⟩, hgl⟩⟩
    by_cases hz : ∃ b, (rc R t b).role ≤ 1 ∧ R.pos t b = R.pos t x
    · obtain ⟨b, hb, hpb⟩ := hz
      have haw : (rc R t x).away = false := by
        by_contra haw
        obtain ⟨c, hc, hpc⟩ := hA x hx (by simpa using haw) b hb hpb
        exact hno c hc (hpc.trans hp)
      obtain ⟨y, hy, hpy, hly⟩ := grave78 R hM h9 ⟨hx, haw⟩ hh hb hpb
        fun z hz => by rw [hp]; exact hno z hz
      refine go y hy (hpy.trans hp) (hl.trans hly) fun j hj hpj => ?_
      obtain rfl := hM.inj j x hj hx (hpj.trans hp.symm)
      exact ⟨hgl, fun h => hG ⟨j, hj, hp, lt_of_le_of_lt hl h.1⟩⟩
    · obtain ⟨h1, h2, -⟩ := se78 hM h9 hx
      refine Or.inl (Or.inr (Or.inl ⟨x, h2.trans hp, h1, Or.inr ?_⟩))
      rw [grv78 hM h9 hx fun b hb hpb => hz ⟨b, hb, hpb⟩]
      exact hl
  · refine go b hb hp (hl.trans (lvl78_mono R hM h9 hb)) fun j hj hpj => ⟨?_, fun h => ?_⟩
    · rcases (hQ.zo b (by unfold Se; omega)).2 with ⟨s, hs, hps, h1⟩ | ⟨z, hz, hpz, -⟩
      · obtain rfl := hM.inj s j hs hj (hps.trans (hp.trans hpj.symm))
        exact hl.trans h1
      · exact absurd (hpz.trans hp) (hno z hz)
    · exact hG ⟨j, hj, hpj, lt_of_le_of_lt hl (h.2 b hb hp)⟩

/-- **A zombie at a hot node** is at a hot node after slots 7 and 8. -/
theorem stick78 {R : PhaseRun tkRule w k} {t i : ℕ} {aw : Prop} {r : Fin k → ℕ} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hQ : Chain R t r) (hC : CyH R i t) (hA : Aw R t) {a : Fin k}
    (ha : (rc R t a).role ≤ 1) (h : Hot R i t (R.pos t a)) : Hot R i (t + 1) (R.pos (t + 1) a) := by
  by_cases hT : Tok R i t (R.pos t a)
  · have e : R.pos (t + 1) a = R.pos t a := by
      obtain ⟨x, hp, ⟨hx, -⟩ | ⟨hx, -⟩⟩ := hT
      · exact (stay78 R hM h9 ha (Or.inl ⟨x, hx, hp⟩)).2
      · exact (stay78 R hM h9 ha (Or.inr ⟨x, hx, hp⟩)).2
    rw [e]
    exact Or.inl (tok78 hM h9 hT)
  rcases h with h | ⟨x, hp, hx, hl | hl⟩ | ⟨b, hp, hb, hl⟩
  · exact absurd h hT
  · rcases loc78 R (L := i + 1) hM h9 hQ ha (Or.inl ⟨x, hx, hp, hl⟩) with
      ⟨s, hs, hps, h1⟩ | ⟨z, hz, hpz, h1⟩
    · exact Or.inr (Or.inl ⟨s, hps, hs, Or.inl h1⟩)
    · exact Or.inl ⟨z, hpz, Or.inr ⟨hz, Nat.le_of_succ_le h1⟩⟩
  · have hno : ∀ c, Cy R t c → R.pos t c ≠ R.pos t x := fun c hc hpc =>
      hT ⟨c, hpc.trans hp, Or.inr ⟨hc, hC c hc⟩⟩
    have hh : (rc R t x).head = false := by
      by_contra hh
      exact hT ⟨x, hp, Or.inl ⟨⟨hx, by simpa using hh⟩, hl.trans (hQ.gr x hx)⟩⟩
    have haw : (rc R t x).away = false := by
      by_contra haw
      obtain ⟨c, hc, hpc⟩ := hA x hx (by simpa using haw) a ha hp.symm
      exact hno c hc hpc
    obtain ⟨y, hy, hpy, hly⟩ := grave78 R hM h9 ⟨hx, haw⟩ hh ha hp.symm hno
    exact Or.inr (Or.inr ⟨y, tog78 R hM h9 hy ha (hpy.trans hp),
      by rw [role78 R hM h9]; exact hy, hl.trans hly⟩)
  · exact Or.inr (Or.inr ⟨b, tog78 R hM h9 hb ha hp,
      by rw [role78 R hM h9]; exact hb, hl.trans (lvl78_mono R hM h9 hb)⟩)

/-- A zombie at a node that is not hot follows the pointer in both slots. -/
theorem mvN {R : PhaseRun tkRule w k} {t i : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hC : CyH R i t) (hA : Aw R t) {a : Fin k} {u : Fin w.n}
    (ha : (rc R t a).role ≤ 1) (hN : Nx R i t (R.pos t a) u) (hn : ¬ Hot R i t (R.pos t a)) :
    R.pos (t + 1) a = u := by
  obtain ⟨x, hx, hp, hh, hl, hL⟩ := hN
  have hno : ∀ c, Cy R t c → R.pos t c ≠ R.pos t a := fun c hc hpc =>
    hn (Or.inl ⟨c, hpc, Or.inr ⟨hc, hC c hc⟩⟩)
  have haw : (rc R t x).away = false := by
    by_contra haw
    obtain ⟨c, hc, hpc⟩ := hA x hx (by simpa using haw) a ha hp.symm
    exact hno c hc (hpc.trans hp)
  refine mvH hM h9 ha ⟨hx, haw⟩ hp hh hno (Or.inr ⟨?_, fun b hb hpb => ?_⟩) hL
  · by_contra h
    exact hn (Or.inr (Or.inl ⟨x, hp, hx, Or.inr (hl.trans (not_lt.mp h))⟩))
  · by_contra h
    exact hn (Or.inr (Or.inr ⟨b, hpb, hb, hl.trans (not_lt.mp h)⟩))

/-! ## Slot 0 -/

/-- The settler of a node in slot 0. -/
theorem nod_at {R : PhaseRun tkRule w k} {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0) {x : Fin k}
    (hx : Se R t x) : ∃ m, Nod R t x m ∧ (rc R t x).gl ≤ m.gl := by
  obtain ⟨o, m, hpo, N⟩ := exists_nod hM h9 x
  obtain rfl := N.uq x hpo.symm hx
  refine ⟨m, N, ?_⟩
  rcases N.ow.old with ⟨-, h⟩ | ⟨h, -⟩
  · exact lex_fst h
  · unfold Se at hx; omega

/-- The settler of a node is a settler after slot 0. -/
theorem nod_role {R : PhaseRun tkRule w k} {t : ℕ} {o : Fin k} {m : St} (N : Nod R t o m) :
    Se R (t + 1) o := by unfold Se; rw [N.new]

/-- A settler without a token keeps its record in slot 0. -/
theorem nod_still {R : PhaseRun tkRule w k} {t : ℕ} {o : Fin k} {m : St} (N : Nod R t o m)
    (h : m.head = false) :
    rc R (t + 1) o = { m with role := 2, clk := t + 1, away := false, tk := false } := by
  have h1 : mate0 (al R t o) (R.lab o, m) = none := by unfold mate0; simp [h]
  have h2 : endpass (w.G.degree (R.pos t o)) (levelup none m) = m := by
    unfold endpass levelup; simp [h]
  rw [N.new, h1, h2]

/-- A pointer in slot 0 stays, or the node gets a token. -/
theorem nx0 {R : PhaseRun tkRule w k} {t i : ℕ} {r : Fin k → ℕ} (hM : Mid R t True)
    (h9 : t % 9 = 0) (hQ : Chain R t r) {v u : Fin w.n} (h : Nx R i t v u) :
    Hot R i (t + 1) v ∨ Nx R i (t + 1) v u := by
  obtain ⟨x, hx, hp, hh, hl, hL⟩ := h
  obtain ⟨m, N, hm⟩ := nod_at hM h9 hx
  have hp' := (pos0 hM h9 x).trans hp
  cases hmh : m.head with
  | true =>
    exact Or.inl (Or.inl ⟨x, hp', Or.inl ⟨⟨nod_role N, N.res.1.trans hmh⟩,
      hl.trans (hm.trans N.res.2.2.1)⟩⟩)
  | false =>
    have e := nod_still N hmh
    have em := ((owner0_more R x hQ.gr N.own).1 hmh).2
    refine Or.inr ⟨x, nod_role N, hp', by rw [e]; exact hmh, by rw [e]; exact hl.trans hm, ?_⟩
    rw [e, em]; exact hL

/-- **Hot nodes stay hot in slot 0.** -/
theorem hot0 {R : PhaseRun tkRule w k} {t i : ℕ} {r : Fin k → ℕ} (hM : Mid R t True)
    (h9 : t % 9 = 0) (hQ : Chain R t r) {v : Fin w.n} (h : Hot R i t v) : Hot R i (t + 1) v := by
  have key : ∀ o m, Nod R t o m → R.pos t o = v → i ≤ m.gl → m.head = true →
      Hot R i (t + 1) v := fun o m N hp hl hh =>
    Or.inl ⟨o, (pos0 hM h9 o).trans hp,
      Or.inl ⟨⟨nod_role N, N.res.1.trans hh⟩, hl.trans N.res.2.2.1⟩⟩
  have cy : ∀ c, Cy R t c → R.pos t c = v → i ≤ (rc R t c).tl → Hot R i (t + 1) v := by
    intro c hc hp hl
    obtain ⟨o, m, hpo, N⟩ := exists_nod hM h9 c
    have M := owner0_more R o hQ.gr N.own
    have h1 := (M.2.1 c hpo.symm hc).1
    rw [tg_zo R hc.1] at h1
    have hlm := hl.trans (lex_fst h1)
    cases hh : m.head with
    | true => exact key o m N (hpo.trans hp) hlm hh
    | false =>
      have hso := (M.1 hh).1
      have hne : c ≠ o := by
        rintro rfl
        have := hc.1
        unfold Se at hso; omega
      rcases N.dead (N.res.2.2.2 hh) hpo.symm hne hc with h | ⟨h, -⟩
      · exact Or.inr (Or.inr ⟨c, (pos0 hM h9 c).trans hp,
          (congrArg St.role (N.oth c hpo.symm hne).2).le, hl.trans h⟩)
      · rw [hh] at h; simp at h
  rcases h with ⟨x, hp, ⟨hx, hl⟩ | ⟨hx, hl⟩⟩ | ⟨x, hp, hx, hl⟩ | ⟨b, hp, hb, hl⟩
  · obtain ⟨m, N, hm⟩ := nod_at hM h9 hx.1
    cases hh : m.head with
    | true => exact key x m N hp (hl.trans hm) hh
    | false =>
      have em := ((owner0_more R x hQ.gr N.own).1 hh).2
      rw [em, hx.2] at hh; simp at hh
  · exact cy x hx hp hl
  · obtain ⟨m, N, hm⟩ := nod_at hM h9 hx
    have hg := hQ.gr x hx
    cases hh : m.head with
    | true => exact key x m N hp (by omega) hh
    | false =>
      have em := ((owner0_more R x hQ.gr N.own).1 hh).2
      refine Or.inr (Or.inl ⟨x, (pos0 hM h9 x).trans hp, nod_role N, ?_⟩)
      rw [nod_still N hh, em]; exact hl
  · have hns : ¬ Se R t b := by unfold Se; omega
    obtain ⟨hr, ⟨j, hj, hpj, hlj⟩ | ⟨z, hz, hpz, hlz⟩⟩ := hQ.zo b hns
    · obtain ⟨m, N, hm⟩ := nod_at hM h9 hj
      cases hh : m.head with
      | true => exact key j m N (hpj.trans hp) (hl.trans (hlj.trans hm)) hh
      | false =>
        have hne : b ≠ j := by rintro rfl; exact hns hj
        exact Or.inr (Or.inr ⟨b, (pos0 hM h9 b).trans hp,
          (congrArg St.role (N.oth b hpj.symm hne).2).le,
          hl.trans (N.lvl_ge (N.res.2.2.2 hh) hpj.symm hne hr)⟩)
    · exact cy z hz (hpz.trans hp) (hl.trans hlz)

/-! ## Slots 5 and 6 -/

/-- A settler at home in slot 6 keeps its record, or it holds a token. -/
theorem home6 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {x : Fin k} (hx : Ho R (B + 1) x) :
    (rc R (B + 1 + 1) x).away = false ∧
      (rc R (B + 1 + 1) x = tick (rc R (B + 1) x) ∨ (rc R (B + 1 + 1) x).head = true) := by
  have h9 := F.h9
  obtain ⟨-, ⟨-, e⟩ | ⟨b, -, -, -, -, -, e⟩⟩ := slot6_home R F.go.clk (by omega) hx
  · rw [e]; exact ⟨hx.2, Or.inl rfl⟩
  · rw [e]
    refine ⟨(receive_keep _ _ _ _ _ _ _).2.2.2.2.1.trans hx.2, ?_⟩
    rcases receive_spec (w.G.degree (R.pos (B + 1) x)) (tick (rc R (B + 1) x)) (rc R (B + 1) b).tl
      (rc R (B + 1) b).tb (rc R (B + 1) b).tf (rc R (B + 1) b).tp (rc R (B + 1) b).entry with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h

/-- Only a lone settler with a token is still marked as away before slot 7. -/
theorem away56 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {x : Fin k} (hx : Se R B x)
    (ha : (rc R (B + 1 + 1) x).away = true) : Hd R B x ∧ Lone R B x := by
  have haw := (F.inv.rest.calm x).2.2.1
  have hs1 : Se R (B + 1) x := by unfold Se; rw [F.go.role]; exact hx
  have no : (rc R (B + 1) x).away = false → False := fun h => by
    rw [(home6 F ⟨hs1, h⟩).1] at ha; simp at ha
  rcases slot5_node R F.inv F.h9 hx with ⟨h, -⟩ | ⟨p, fw, u, hh, -, -, ⟨z, -, -, e, -⟩ | ⟨hl, -⟩⟩
  · exact (no (by rw [(h x rfl).1]; exact haw)).elim
  · exact (no (by rw [e]; exact haw)).elim
  · exact ⟨⟨hx, hh⟩, hl⟩

/-- Before slot 7 the zombies at a settler that is marked as away brought a token. -/
theorem aw2 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) : Aw R (B + 1 + 1) := by
  intro x hx ha b hb hp
  have hxB : Se R B x := by unfold Se at hx ⊢; rwa [F.r2] at hx
  obtain ⟨hd, hlo⟩ := away56 F hxB ha
  have hbB : Zo R B b := (F.inv.rest.role b).resolve_left fun h => by
    rw [F.r2] at hb; unfold Se at h; omega
  obtain ⟨j, hj, hpj⟩ := F.inv.rest.host b
  by_cases hh : (rc R B j).head = true
  · rcases F.withTok ⟨hj, hh⟩ hbB hpj.symm with ⟨-, h1, h2⟩ | ⟨c, -, -, hc, hpc, -⟩
    · obtain rfl := F.m2.inj j x h1.1 hx (h2.trans hp)
      exact absurd hpj.symm (hlo b hbB)
    · exact ⟨c, hc, hpc.trans hp⟩
  · have e := ((F.idle hj (by simpa using hh)).1 b hbB hpj.symm).2
    obtain rfl := F.inv.rest.inj j x hj hxB (e.symm.trans (hp.trans (F.mo x hxB).2.1))
    exact absurd hd.2 hh

/-- Carried tokens have a level of at least `i`, when every token with zombies has. -/
theorem cyh2 {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) (hH : Heavy R B i) :
    CyH R i (B + 1 + 1) := by
  intro c hc
  have hr := hc.1
  rw [F.r2] at hr
  obtain ⟨h, hh, ⟨hz, hp, htl, -⟩ | ⟨rfl, -⟩ | ⟨hs, -⟩⟩ := F.src2 (Or.inr hc)
  · rw [htl]
    exact hH h hh fun hl => hl c hz hp
  · have := hh.1; unfold Se at this; omega
  · unfold Se at hs; omega

/-- **The token of `x` after slots 5 and 6**: it stays, or the pointer of `x` leads to its new node,
where it survives or leaves its level in the grave of `x`. -/
theorem exit56 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {x : Fin k} (hx : Hd R B x) :
    Hd R (B + 1 + 1) x ∨ ((rc R (B + 1 + 1) x).head = false ∧ ∃ p fw u,
      tgt (rc R B x) = some (p, fw) ∧ Lead w (R.pos B x) p u ∧ (rc R (B + 1 + 1) x).nxt = p ∧
      (Tok R (rc R B x).gl (B + 1 + 1) u ∨ (rc R B x).gl ≤ (rc R (B + 1 + 1) x).grave)) := by
  have h9 := F.h9
  have haw := (F.inv.rest.calm x).2.2.1
  have hs1 : Se R (B + 1) x := by unfold Se; rw [F.go.role]; exact hx.1
  have hs2 := (F.mo x hx.1).1
  rcases slot5_node R F.inv h9 hx.1 with
    ⟨h, -⟩ | ⟨p, fw, u, hh, ht, hu, ⟨z, hz, hzp, e, -, hall⟩ | ⟨hl, e', e, hpu, -⟩⟩
  · have e := (h x rfl).1
    rcases (home6 F ⟨hs1, by rw [e]; exact haw⟩).2 with h2 | h2
    · exact Or.inl ⟨hs2, by rw [h2, e]; exact hx.2⟩
    · exact Or.inl ⟨hs2, h2⟩
  · rcases (home6 F ⟨hs1, by rw [e]; exact haw⟩).2 with h2 | h2
    · refine Or.inr ⟨by rw [h2, e]; rfl, p, fw, u, ht, hu, by rw [h2, e]; rfl, Or.inl ?_⟩
      obtain ⟨e', g1, g2, -⟩ := hall z hz hzp
      rw [ite_eq_left rfl] at g1
      obtain ⟨k1, k2⟩ := slot6_zo R F.go.clk (by omega) (i := z)
        (by rw [F.go.role]; exact le_of_eq hz)
      refine ⟨z, k2.trans g2, Or.inr ⟨⟨by rw [F.r2]; exact le_of_eq hz, by rw [k1, g1]; rfl⟩, ?_⟩⟩
      rw [k1, g1]; exact le_rfl
    · exact Or.inl ⟨hs2, h2⟩
  · have ha1 : (rc R (B + 1) x).away = true := by rw [e]
    have ht1 : (rc R (B + 1) x).tk = true := by rw [e]; rfl
    have hl1 : (rc R (B + 1) x).tl = (rc R B x).gl := by rw [e]; rfl
    obtain ⟨-, ⟨-, e2, h2⟩ | ⟨j, hj, hpj, e2, h2⟩⟩ := slot6_visitor R F.go (by omega) hx.1 ha1
    · exact Or.inl ⟨hs2, by rw [h2, e]; exact hx.2⟩
    · refine Or.inr ⟨by rw [h2], p, fw, u, ht, hu, by rw [h2, e], ?_⟩
      by_cases hd : dies6 (al R (B + 1) x) (ag R (B + 1) j) = true
      · right
        rw [h2]
        show _ ≤ (if _ then _ else _)
        rw [ite_eq_left hd, e]
        exact le_rfl
      · left
        obtain ⟨q1, ⟨hno, -⟩ | ⟨b, hb, hba, hbt, hbp, hmax, q2⟩⟩ :=
          slot6_home R F.go.clk (by omega) hj
        · exact absurd hpj.symm (hno x hs1 ha1 ht1)
        have hxb := lex_fst (hmax x hs1 ha1 ht1 hpj.symm)
        rw [hl1] at hxb
        have hjs : Se R (B + 1 + 1) j := (F.mo j (F.go.ho hj).1).1
        refine ⟨j, q1.trans (hpj.trans hpu), Or.inl ?_⟩
        rcases receive_spec (w.G.degree (R.pos (B + 1) j)) (tick (rc R (B + 1) j))
          (rc R (B + 1) b).tl (rc R (B + 1) b).tb (rc R (B + 1) b).tf (rc R (B + 1) b).tp
          (rc R (B + 1) b).entry with ⟨g1, g2⟩ | ⟨g1, -, g2, -⟩
        · rw [g1] at q2
          refine ⟨⟨hjs, ?_⟩, by rw [q2]; exact hxb.trans (lex_fst g2.le)⟩
          rw [q2]
          by_contra hjh
          have hjh : (rc R (B + 1) j).head = false := by simpa [tick] using hjh
          apply hd
          unfold dies6
          cases hbs : best6 (al R (B + 1) x) with
          | none =>
            have : ag R (B + 1) x ∈ (al R (B + 1) x).filter fun a => awayS a && a.2.tk :=
              List.mem_filter.mpr ⟨(mem_al R).mpr ⟨x, rfl, rfl⟩,
                by rw [Bool.and_eq_true]; exact ⟨(awayS_ag R).mpr ⟨hs1, ha1⟩, ht1⟩⟩
            rw [pick_none hbs] at this
            simp at this
          | some s =>
            have hs := List.mem_filter.mp (pick_mem hbs)
            obtain ⟨y, hy, rfl⟩ := (mem_al R).mp hs.1
            have hs' := hs.2
            rw [Bool.and_eq_true] at hs'
            obtain ⟨y1, y2⟩ := (awayS_ag R).mp hs'.1
            have h3 := hmax y y1 y2 hs'.2 (hy.trans hpj.symm)
            rw [Bool.and_eq_true]
            refine ⟨by rw [show (ag R (B + 1) j).2.head = (rc R (B + 1) j).head from rfl, hjh]; rfl,
              ?_⟩
            exact glt_iff.mpr (lt_of_le_of_lt h3 g2)
        · rw [← q2] at g1 g2
          exact ⟨⟨hjs, g1⟩, hxb.trans (lex_fst g2)⟩

/-- A smaller level is weaker. -/
theorem Tok.le {R : PhaseRun tkRule w k} {i l t : ℕ} {v : Fin w.n} (hl : i ≤ l) (h : Tok R l t v) :
    Tok R i t v := by
  obtain ⟨x, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨x, hp, Or.inl ⟨h1, hl.trans h2⟩⟩
  · exact ⟨x, hp, Or.inr ⟨h1, hl.trans h2⟩⟩

/-- **Hot nodes in slots 5 and 6**: they stay hot, or their token is at the next node. -/
theorem hot56 {R : PhaseRun tkRule w k} {B i : ℕ} {r : Fin k → ℕ} (F : Fr R B) (hQ : Chain R B r)
    {v : Fin w.n} (h : Hot R i B v) :
    Hot R i (B + 1 + 1) v ∨ ∃ u, Nx R i (B + 1 + 1) v u ∧ Tok R i (B + 1 + 1) u := by
  have hcy : ∀ z, ¬ Cy R B z := fun z hz => by
    have := hz.2; rw [(F.inv.rest.calm z).2.1] at this; simp at this
  have hd : ∀ x, Hd R B x → R.pos B x = v → i ≤ (rc R B x).gl →
      Hot R i (B + 1 + 1) v ∨ ∃ u, Nx R i (B + 1 + 1) v u ∧ Tok R i (B + 1 + 1) u := by
    intro x hx hp hl
    obtain ⟨m1, m2, m3⟩ := F.mo x hx.1
    have hl2 := hl.trans (gl_mono m3)
    rcases exit56 F hx with h | ⟨h, p, fw, u, -, hu, hn, ht | hg⟩
    · exact Or.inl (Or.inl ⟨x, m2.trans hp, Or.inl ⟨h, hl2⟩⟩)
    · exact Or.inr ⟨u, ⟨x, m1, m2.trans hp, h, hl2, by rw [hn, ← hp]; exact hu⟩, ht.le hl⟩
    · exact Or.inl (Or.inr (Or.inl ⟨x, m2.trans hp, m1, Or.inr (hl.trans hg)⟩))
  rcases h with ⟨x, hp, ⟨hx, hl⟩ | ⟨hx, -⟩⟩ | ⟨x, hp, hx, hl | hl⟩ | ⟨b, hp, hb, hl⟩
  · exact hd x hx hp hl
  · exact absurd hx (hcy x)
  · obtain ⟨m1, m2, m3⟩ := F.mo x hx
    exact Or.inl (Or.inr (Or.inl ⟨x, m2.trans hp, m1, Or.inl (lt_of_lt_of_le hl (gl_mono m3))⟩))
  · obtain ⟨m1, m2, m3⟩ := F.mo x hx
    have hg := hl.trans (hQ.gr x hx)
    by_cases hh : (rc R B x).head = true
    · exact hd x ⟨hx, hh⟩ hp hg
    · rcases (F.idle hx (by simpa using hh)).2 with e | e
      · exact Or.inl (Or.inr (Or.inl ⟨x, m2.trans hp, m1, Or.inr (by rw [e]; exact hl)⟩))
      · exact Or.inl (Or.inl ⟨x, m2.trans hp, Or.inl ⟨e, hg.trans (gl_mono m3)⟩⟩)
  · have hns : ¬ Se R B b := by unfold Se; omega
    obtain ⟨hz, ⟨j, hj, hpj, hlj⟩ | ⟨z, hz, -⟩⟩ := hQ.zo b hns
    swap
    · exact absurd hz (hcy z)
    by_cases hh : (rc R B j).head = true
    · exact hd j ⟨hj, hh⟩ (hpj.trans hp) (hl.trans hlj)
    · obtain ⟨e1, e2⟩ := (F.idle hj (by simpa using hh)).1 b hz hpj.symm
      exact Or.inl (Or.inr (Or.inr ⟨b, e2.trans (hpj.trans hp), by rw [F.r2]; exact hb,
        by rw [e1]; exact hl⟩))

/-- Pointers in slots 5 and 6 stay, or the node gets a token. -/
theorem nx56 {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) {v u : Fin w.n} (h : Nx R i B v u) :
    Hot R i (B + 1 + 1) v ∨ Nx R i (B + 1 + 1) v u := by
  obtain ⟨x, hx, hp, hh, hl, hL⟩ := h
  obtain ⟨m1, m2, m3⟩ := F.mo x hx
  have hl2 := hl.trans (gl_mono m3)
  rcases (F.idle hx hh).2 with e | e
  · exact Or.inr ⟨x, m1, m2.trans hp, by rw [e]; exact hh, hl2, by rw [e]; exact hL⟩
  · exact Or.inl (Or.inl ⟨x, m2.trans hp, Or.inl ⟨e, hl2⟩⟩)

/-! ## One unit for weak zombies -/

/-- Before slot 8 nobody is marked as away. -/
theorem aw3 {R : PhaseRun tkRule w k} {t : ℕ} (hM : Mid R t True) : Aw R t := by
  intro x hx ha
  rw [hM.away trivial x hx] at ha; simp at ha

/-- A node that is hot before slot 7 is hot after the unit, or the next node is. -/
theorem hot_rest {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) (hH : Heavy R B i) {v : Fin w.n}
    (h : Hot R i (B + 1 + 1) v) : Hot R i (B + 1 + 1 + 1) v ∧
      ∃ d ≤ 1, Dst (Hot R i (B + 1 + 1 + 1 + 1 + 1)) (Nx R i (B + 1 + 1 + 1 + 1 + 1)) v d := by
  have h9 := F.h9
  obtain ⟨r2, c2⟩ := F.c2
  obtain ⟨r3, c3⟩ := F.c3
  obtain ⟨r4, c4⟩ := F.c4
  have hC := cyh2 F hH
  have h3 : Hot R i (B + 1 + 1 + 1) v := by
    rcases hot78 F.m2 (by omega) c2 hC (aw2 F) h with h | ⟨h, -⟩
    · exact h
    · omega
  refine ⟨h3, ?_⟩
  rcases hot78 F.m3 (by omega) c3 (cyh78 F.m2 (by omega) hC) (aw3 F.m3) h3 with h | ⟨-, u, hN, hu⟩
  · exact ⟨0, by omega, .z (hot0 F.m4 (by omega) c4 h)⟩
  · rcases nx0 F.m4 (by omega) c4 hN with h | h
    · exact ⟨0, by omega, .z h⟩
    · exact ⟨1, le_rfl, .s h (.z (hot0 F.m4 (by omega) c4 hu))⟩

/-- **The distance to a hot node grows by at most one** in a unit. -/
theorem dst_unit {R : PhaseRun tkRule w k} {B i : ℕ} {r : Fin k → ℕ} (F : Fr R B)
    (hQ : Chain R B r) (hH : Heavy R B i) {v : Fin w.n} {d : ℕ}
    (h : Dst (Hot R i B) (Nx R i B) v d) :
    ∃ d' ≤ d + 1, Dst (Hot R i (B + 1 + 1 + 1 + 1 + 1)) (Nx R i (B + 1 + 1 + 1 + 1 + 1)) v d' := by
  have h9 := F.h9
  obtain ⟨r4, c4⟩ := F.c4
  have nx : ∀ {v u}, Nx R i (B + 1 + 1) v u → Hot R i (B + 1 + 1 + 1 + 1 + 1) v ∨
      Nx R i (B + 1 + 1 + 1 + 1 + 1) v u := fun h =>
    nx0 F.m4 (by omega) c4 (nx78 F.m3 (by omega) (nx78 F.m2 (by omega) h))
  induction h with
  | z h =>
    rcases hot56 F hQ h with h | ⟨u, hN, hT⟩
    · exact (hot_rest F hH h).2
    · rcases nx hN with h | h
      · exact ⟨0, by omega, .z h⟩
      · exact ⟨1, le_rfl, .s h (.z (hot0 F.m4 (by omega) c4
          (Or.inl (tok78 F.m3 (by omega) (tok78 F.m2 (by omega) hT)))))⟩
  | s hN _ ih =>
    obtain ⟨d', hd, hD⟩ := ih
    rcases nx56 F hN with h | h
    · obtain ⟨-, d2, h2, hD2⟩ := hot_rest F hH h
      exact ⟨d2, by omega, hD2⟩
    · rcases nx h with h | h
      · exact ⟨0, by omega, .z h⟩
      · exact ⟨d' + 1, by omega, .s h hD⟩

/-- **A weak zombie comes nearer to a hot node** in every unit. -/
theorem prog {R : PhaseRun tkRule w k} {B i : ℕ} {r : Fin k → ℕ} (F : Fr R B)
    (hQ : Chain R B r) (hH : Heavy R B i) {a : Fin k} {d : ℕ}
    (ha : Zo R B a) (hn : ¬ Hot R i B (R.pos B a))
    (h : Dst (Hot R i B) (Nx R i B) (R.pos B a) d) :
    ∃ d' < d, Dst (Hot R i (B + 1 + 1 + 1 + 1 + 1)) (Nx R i (B + 1 + 1 + 1 + 1 + 1))
      (R.pos (B + 1 + 1 + 1 + 1 + 1) a) d' := by
  have h9 := F.h9
  obtain ⟨r2, c2⟩ := F.c2
  obtain ⟨r3, c3⟩ := F.c3
  obtain ⟨r4, c4⟩ := F.c4
  have hC2 := cyh2 F hH
  have hC3 := cyh78 F.m2 (by omega) hC2
  have ra : (rc R B a).role ≤ 1 := le_of_eq ha
  have ra2 : (rc R (B + 1 + 1) a).role ≤ 1 := by rw [F.r2]; exact ra
  have ra3 : (rc R (B + 1 + 1 + 1) a).role ≤ 1 := by rw [F.r3]; exact ra
  have p5 := pos0 F.m4 (by omega) a
  have st4 : Hot R i (B + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1) a) →
      Hot R i (B + 1 + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1 + 1) a) := fun h => by
    rw [p5]; exact hot0 F.m4 (by omega) c4 h
  have st3 : Hot R i (B + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1) a) →
      Hot R i (B + 1 + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1 + 1) a) := fun h =>
    st4 (stick78 F.m3 (by omega) c3 hC3 (aw3 F.m3) ra3 h)
  have st2 : Hot R i (B + 1 + 1) (R.pos (B + 1 + 1) a) →
      Hot R i (B + 1 + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1 + 1) a) := fun h =>
    st3 (stick78 F.m2 (by omega) c2 hC2 (aw2 F) ra2 h)
  cases h with
  | z h => exact absurd h hn
  | @s _ u d0 hN hD =>
    have zero : Hot R i (B + 1 + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1 + 1) a) →
        ∃ d' < d0 + 1, Dst (Hot R i (B + 1 + 1 + 1 + 1 + 1)) (Nx R i (B + 1 + 1 + 1 + 1 + 1))
          (R.pos (B + 1 + 1 + 1 + 1 + 1) a) d' := fun h => ⟨0, Nat.succ_pos _, .z h⟩
    have p2 : R.pos (B + 1 + 1) a = R.pos B a := by
      obtain ⟨x, hx, hp, hh, -⟩ := hN
      exact ((F.idle hx hh).1 a ha hp.symm).2.trans hp
    by_cases h2 : Hot R i (B + 1 + 1) (R.pos (B + 1 + 1) a)
    · exact zero (st2 h2)
    have hN2 : Nx R i (B + 1 + 1) (R.pos (B + 1 + 1) a) u := by
      rw [p2] at h2 ⊢
      exact (nx56 F hN).resolve_left h2
    have p3 := mvN F.m2 (by omega) hC2 (aw2 F) ra2 hN2 h2
    by_cases h3 : Hot R i (B + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1) a)
    · exact zero (st3 h3)
    have h2u : ¬ Hot R i (B + 1 + 1) u := fun h => h3 (by rw [p3]; exact (hot_rest F hH h).1)
    have next : ∀ u2, Nx R i (B + 1 + 1) u u2 → R.pos (B + 1 + 1 + 1 + 1) a = u2 := fun u2 h =>
      mvN F.m3 (by omega) hC3 (aw3 F.m3) ra3 (by rw [p3]; exact nx78 F.m2 (by omega) h) h3
    cases hD with
    | z hu =>
      obtain ⟨u2, hN', hT⟩ := (hot56 F hQ hu).resolve_left h2u
      refine zero (st4 ?_)
      rw [next u2 hN']
      exact Or.inl (tok78 F.m3 (by omega) (tok78 F.m2 (by omega) hT))
    | @s _ u2 d1 hN' hD' =>
      have p4 := next u2 ((nx56 F hN').resolve_left h2u)
      obtain ⟨d', hd, h'⟩ := dst_unit F hQ hH hD'
      exact ⟨d', by omega, by rw [p5, p4]; exact h'⟩

/-! ## From the rest round to slot 5 -/

/-- The frame of a unit with its chain. -/
theorem fr_chain (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) :
    ∃ r, Chain R (rest U + 4) r := by
  have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
  obtain ⟨r, -, hc⟩ := chain_rest R h0 hU'
  exact ⟨r, chain_probe R (inv_rest R h0 hU') (by unfold rest; omega) hc⟩

/-- Hot nodes are the same before and after the probe. -/
theorem hot_eq {R : PhaseRun tkRule w k} {T B : ℕ} (hp : R.pos B = R.pos T)
    (hf : ∀ i, fr (rc R B i) = fr (rc R T i)) (i : ℕ) (v : Fin w.n) :
    Hot R i B v ↔ Hot R i T v := by
  have h1 : ∀ x, (rc R B x).role = (rc R T x).role := fun x => fr_get (hf x) St.role fun _ => rfl
  have h2 : ∀ x, (rc R B x).head = (rc R T x).head := fun x => fr_get (hf x) St.head fun _ => rfl
  have h3 : ∀ x, (rc R B x).gl = (rc R T x).gl := fun x => fr_get (hf x) St.gl fun _ => rfl
  have h4 : ∀ x, (rc R B x).tk = (rc R T x).tk := fun x => fr_get (hf x) St.tk fun _ => rfl
  have h5 : ∀ x, (rc R B x).tl = (rc R T x).tl := fun x => fr_get (hf x) St.tl fun _ => rfl
  have h6 : ∀ x, (rc R B x).grave = (rc R T x).grave := fun x =>
    fr_get (hf x) St.grave fun _ => rfl
  have h7 : ∀ x, (rc R B x).lvl = (rc R T x).lvl := fun x => fr_get (hf x) St.lvl fun _ => rfl
  unfold Hot Tok Hd Cy Se
  simp only [h1, h2, h3, h4, h5, h6, h7, hp]

/-- A node with a settler of level at least `i` has a distance of at most `n` to a hot node. -/
theorem weak_start (R : PhaseRun tkRule w k) (h0 : Start R) {U i : ℕ} (hU : Pre R U) {x : Fin k}
    (hx : Se R (rest U) x) (hl : i ≤ (rc R (rest U) x).gl) :
    ∃ d ≤ w.n, Dst (Hot R i (rest U)) (Nx R i (rest U)) (R.pos (rest U) x) d := by
  have hI := inv_rest R h0 hU
  obtain ⟨r, hr, hc⟩ := pointers R h0 hU
  obtain ⟨key, hk⟩ := exists_key hI.rest (toLex (toLex (0, 0), 0) : (ℕ ×ₗ ℕ) ×ₗ ℕ)
    fun x => toLex (gp R (rest U) x, r x)
  refine exists_dst (G := fun v => ∃ x, Se R (rest U) x ∧ R.pos (rest U) x = v ∧
    i ≤ (rc R (rest U) x).gl) key ?_ ⟨x, hx, rfl, hl⟩
  rintro v ⟨x, hx, rfl, hl⟩
  by_cases hh : (rc R (rest U) x).head = true
  · exact Or.inl (Or.inl ⟨x, rfl, Or.inl ⟨⟨hx, hh⟩, hl⟩⟩)
  have hh : (rc R (rest U) x).head = false := by simpa using hh
  obtain ⟨j, hn, hg, hrj⟩ := hc x hx hh
  have hlj := hl.trans (gl_mono hg)
  refine Or.inr ⟨R.pos (rest U) j, ⟨x, hx, rfl, hh, hl, TriangleKKMSProbe.nb_lead R hn⟩, ?_⟩
  by_cases hjh : (rc R (rest U) j).head = true
  · exact Or.inl (Or.inl ⟨j, rfl, Or.inl ⟨⟨hn.2.1, hjh⟩, hlj⟩⟩)
  · refine Or.inr ⟨⟨j, hn.2.1, rfl, hlj⟩, ?_⟩
    rw [hk x hx, hk j hn.2.1, Prod.Lex.toLex_lt_toLex]
    rcases hg.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hrj h.symm (by simpa using hjh)⟩

/-- **The chase of a weak zombie**: after at most `d` units it is at a hot node. -/
theorem weak_run (R : PhaseRun tkRule w k) (h0 : Start R) {T i : ℕ} (hU : Pre R T) {a : Fin k} :
    ∀ d V, V + d ≤ T → (∀ W, V ≤ W → W ≤ T → Heavy R (rest W) i) → Zo R (rest V) a →
      Dst (Hot R i (rest V)) (Nx R i (rest V)) (R.pos (rest V) a) d →
      ∃ W, V ≤ W ∧ W ≤ V + d ∧ (¬ Zo R (rest W) a ∨ Hot R i (rest W) (R.pos (rest W) a)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V hV hs ha hD
    by_cases hn : Hot R i (rest V) (R.pos (rest V) a)
    · exact ⟨V, le_rfl, by omega, Or.inr hn⟩
    have hd : 0 < d := by
      cases hD with
      | z h => exact absurd h hn
      | s _ _ => exact Nat.succ_pos _
    by_cases ha' : Zo R (rest (V + 1)) a
    swap
    · exact ⟨V + 1, by omega, by omega, Or.inl ha'⟩
    have hP : Pre R (V + 1) := fun W hW => hU W (by omega)
    obtain ⟨F, hp, hf⟩ := fr_unit R h0 hP
    have E := eqs_of hp hf
    obtain ⟨r, hQ⟩ := fr_chain R h0 hP
    have hIV := inv_rest R h0 fun W hW => hP W (Nat.lt_succ_of_lt hW)
    have hH := hs V le_rfl (by omega)
    rw [E.heavy] at hH
    rw [E.zo] at ha
    have hN : ∀ v u, Nx R i (rest V) v u → Nx R i (rest V + 4) v u := by
      rintro v u ⟨x, hx, hpx, hh, hl, hL⟩
      refine ⟨x, by rw [← E.se]; exact hx, by rw [hp]; exact hpx, by rw [← E.head]; exact hh,
        by rw [← E.gl]; exact hl, ?_⟩
      rw [probe_nxt R hIV (by unfold rest; omega) hh]; exact hL
    have hD' := hD.mono (fun v => (hot_eq hp hf i v).mpr) hN
    rw [← hp] at hD' hn
    obtain ⟨d', hd', h'⟩ := prog F hQ hH ha (fun h => hn ((hot_eq hp hf i _).mp h)) hD'
    rw [← rest_succ] at h'
    obtain ⟨W, h1, h2, h3⟩ := ih d' hd' (V + 1) (by omega)
      (fun W hW => hs W (by omega)) ha' h'
    exact ⟨W, by omega, by omega, h3⟩

/-! ## One unit when the tokens up to level `i` are stuck -/

/-- The node `v` is empty or has a settler of a level above `i`. -/
def Fd (R : PhaseRun tkRule w k) (i t : ℕ) (v : Fin w.n) : Prop :=
  ∀ x, Se R t x → R.pos t x = v → i < (rc R t x).gl

/-- The pointer of `x`, or the next move of its token, leads to `u`. -/
def Pt (R : PhaseRun tkRule w k) (t : ℕ) (x : Fin k) (u : Fin w.n) : Prop :=
  ((rc R t x).head = false ∧ Lead w (R.pos t x) (rc R t x).nxt u) ∨
    ((rc R t x).head = true ∧ ∃ p fw, tgt (rc R t x) = some (p, fw) ∧ Lead w (R.pos t x) p u)

/-- The settler of `v` has a level of at most `i` and leads to `u`. -/
def Nc (R : PhaseRun tkRule w k) (i t : ℕ) (v u : Fin w.n) : Prop :=
  ∃ x, Se R t x ∧ R.pos t x = v ∧ (rc R t x).gl ≤ i ∧ Pt R t x u

/-- All tokens up to level `i` are stuck. -/
def St' (R : PhaseRun tkRule w k) (i t : ℕ) : Prop :=
  ∀ h, Hd R t h → (rc R t h).gl ≤ i → Stuck R t h

/-- Settlers in a whole unit. -/
theorem mono5 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {x : Fin k} (hx : Se R B x) :
    gp R B x ≤ gp R (B + 1 + 1 + 1 + 1) x ∧ Se R (B + 1 + 1 + 1 + 1 + 1) x ∧
      R.pos (B + 1 + 1 + 1 + 1 + 1) x = R.pos B x ∧
      gp R B x ≤ gp R (B + 1 + 1 + 1 + 1 + 1) x := by
  have h9 := F.h9
  obtain ⟨a1, a2, a3⟩ := F.mo x hx
  obtain ⟨b1, b2, b3⟩ := (run_slot78 R F.m2 (by omega)).2 x a1
  obtain ⟨c1, c2, c3⟩ := (run_slot78 R F.m3 (by omega)).2 x b1
  obtain ⟨d1, d2, d3⟩ := (run_slot0 R F.m4 (by omega)).2 x c1
  have h4 : gp R B x ≤ gp R (B + 1 + 1 + 1 + 1) x := by rw [c3, b3]; exact a3
  exact ⟨h4, d1, by rw [d2, c2, b2, a2], h4.trans d3⟩

/-- A held token stays held in slots 7, 8 and 0; without a token the pointer stays. -/
theorem keep5 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {x : Fin k}
    (hx : Se R (B + 1 + 1) x) :
    ((rc R (B + 1 + 1) x).head = true → (rc R (B + 1 + 1 + 1 + 1 + 1) x).head = true) ∧
    ((rc R (B + 1 + 1 + 1 + 1 + 1) x).head = false →
      (rc R (B + 1 + 1 + 1 + 1 + 1) x).nxt = (rc R (B + 1 + 1) x).nxt) := by
  have h9 := F.h9
  obtain ⟨a1, -, -, a2, a3⟩ := se78 F.m2 (by omega) hx
  obtain ⟨b1, -, -, b2, b3⟩ := se78 F.m3 (by omega) a1
  obtain ⟨r4, c4⟩ := F.c4
  obtain ⟨m, N, -⟩ := nod_at F.m4 (by omega) b1
  have hm := fun h => ((owner0_more R x c4.gr N.own).1 h).2
  constructor
  · intro h
    rw [N.res.1]
    by_contra hh
    have hh : m.head = false := by simpa using hh
    rw [hm hh, b2, a2, h] at hh; simp at hh
  · intro h
    rw [N.res.1] at h
    rw [nod_still N h, hm h]
    exact b3.trans a3

/-- After slots 5 and 6 a settler without a token points along its former way. -/
theorem pt2 {R : PhaseRun tkRule w k} {B : ℕ} (F : Fr R B) {x : Fin k} {u : Fin w.n}
    (hx : Se R B x) (h : Pt R B x u) (hh : (rc R (B + 1 + 1) x).head = false) :
    Lead w (R.pos B x) (rc R (B + 1 + 1) x).nxt u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, p, fw, ht, h2⟩
  · rcases (F.idle hx h1).2 with e | e
    · rw [e]; exact h2
    · rw [e.2] at hh; simp at hh
  · rcases exit56 F ⟨hx, h1⟩ with e | ⟨-, p', fw', u', ht', -, hn, -⟩
    · rw [e.2] at hh; simp at hh
    · rw [ht] at ht'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ht')
      rw [hn]; exact h2

/-- A node of a level above `i`, seen from its settler. -/
theorem fd_of {R : PhaseRun tkRule w k} {i t : ℕ} (hI : Rest R t) {x : Fin k} {v : Fin w.n}
    (hx : Se R t x) (hp : R.pos t x = v) (hl : i < (rc R t x).gl) : Fd R i t v := by
  intro y hy hpy
  obtain rfl := hI.inj y x hy hx (hpy.trans hp.symm)
  exact hl

/-- An empty or high node stays so. -/
theorem fd_unit {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) (hS : St' R i B) {v : Fin w.n}
    (h : Fd R i B v) : Fd R i (B + 1 + 1 + 1 + 1 + 1) v := by
  intro x hx hp
  rcases F.inv.rest.role x with hs | hz
  · obtain ⟨-, -, h2, h3⟩ := mono5 F hs
    exact lt_of_lt_of_le (h x hs (h2.symm.trans hp)) (gl_mono h3)
  · obtain ⟨h', hh, hl, hg, -⟩ := F.fill hz hx
    by_contra hc
    exact hl (hS h' hh ((gl_mono hg).trans (not_lt.mp hc))).2.1

/-- **The way of a settler of a level up to `i` stays**, or its level rises above `i`. -/
theorem nc_unit {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) (hS : St' R i B)
    (hS' : St' R i (B + 1 + 1 + 1 + 1 + 1)) {v u : Fin w.n} (h : Nc R i B v u) :
    Fd R i (B + 1 + 1 + 1 + 1 + 1) v ∨ Nc R i (B + 1 + 1 + 1 + 1 + 1) v u := by
  have h9 := F.h9
  have hI5 := (run_slot0 R F.m4 (by omega)).1
  obtain ⟨x, hx, hp, hl, hP⟩ := h
  obtain ⟨g4, s5, p5, g5⟩ := mono5 F hx
  by_cases hl' : (rc R (B + 1 + 1 + 1 + 1 + 1) x).gl ≤ i
  swap
  · exact Or.inl (fd_of hI5.rest s5 (p5.trans hp) (not_le.mp hl'))
  refine Or.inr ⟨x, s5, p5.trans hp, hl', ?_⟩
  cases hh : (rc R (B + 1 + 1 + 1 + 1 + 1) x).head with
  | false =>
    obtain ⟨k1, k2⟩ := keep5 F (F.mo x hx).1
    refine Or.inl ⟨hh, ?_⟩
    rw [p5, k2 hh]
    refine pt2 F hx hP ?_
    by_contra hc
    rw [k1 (by simpa using hc)] at hh; simp at hh
  | true =>
    obtain ⟨h, m, hhd, N, -, hgb, hgl, alt⟩ := F.tok ⟨s5, hh⟩
    have hst := hS h hhd (hgl.trans (N.res.2.2.1.trans hl'))
    rcases alt with ⟨z, hz, hpz, -⟩ | ⟨-, hm, -, ⟨hz, hpz, -⟩ | ⟨hxh, K, -⟩ | ⟨-, -, p, fw, ht, hL, alt⟩⟩
    · exact absurd hpz (hst.2.1 z hz)
    · exact absurd hpz (hst.2.1 x hz)
    · subst hxh
      have hgl5 : (rc R (B + 1 + 1 + 1 + 1 + 1) x).gl = m.gl := by
        by_contra hne
        obtain ⟨z, hz, hpz⟩ := N.rise hne
        have hzx : z ≠ x := by
          rintro rfl
          have := F.r4 z
          unfold Se at hx; omega
        refine (hS' x ⟨s5, hh⟩ hl').2.1 z (congrArg St.role (N.oth z hpz hzx).2) ?_
        rw [pos0 F.m4 (by omega) z, pos0 F.m4 (by omega) x]; exact hpz
      have hgp : gp R (B + 1 + 1 + 1 + 1 + 1) x = gp R B x := by
        unfold TriangleKKMSInv.gp
        rw [hgl5, N.res.2.1, hgb, hm, K.gl]
      rcases hP with ⟨h1, -⟩ | ⟨-, p, fw, ht, hL⟩
      · rw [hhd.2] at h1; simp at h1
      · rcases (F.token_move hhd ⟨s5, hh⟩ hgp).2.2 p fw hL.1 ht with ⟨-, -, h2, -⟩ | ⟨h2, -⟩
        · exact Or.inr ⟨hh, p, fw, h2, by rw [p5]; exact hL⟩
        · exact absurd rfl h2
    · obtain ⟨-, -, p', fw', -, -, ht', hall⟩ := hst
      rw [ht] at ht'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ht')
      have hlt := hall x (TriangleKKMSProbe.lead_nb R hx hL)
      rcases alt with ⟨a1, a2, -⟩ | ⟨-, -, a3, -⟩
      · have : gp R (B + 1 + 1 + 1 + 1) x = gp R B h := by
          unfold TriangleKKMSInv.gp; rw [a1, a2]
        rw [this] at g4
        exact absurd hlt (not_lt.mpr g4)
      · exact absurd hlt (not_lt.mpr a3.le)

/-- **Distances do not grow** when the tokens are stuck. -/
theorem dst_unit' {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) (hS : St' R i B)
    (hS' : St' R i (B + 1 + 1 + 1 + 1 + 1)) {v : Fin w.n} {d : ℕ}
    (h : Dst (Fd R i B) (Nc R i B) v d) :
    ∃ d' ≤ d, Dst (Fd R i (B + 1 + 1 + 1 + 1 + 1)) (Nc R i (B + 1 + 1 + 1 + 1 + 1)) v d' := by
  induction h with
  | z h => exact ⟨0, le_rfl, .z (fd_unit F hS h)⟩
  | s hN _ ih =>
    obtain ⟨d', hd, hD⟩ := ih
    rcases nc_unit F hS hS' hN with h | h
    · exact ⟨0, Nat.zero_le _, .z h⟩
    · exact ⟨d' + 1, by omega, .s h hD⟩

/-- **Every zombie comes nearer** in a unit when the tokens are stuck. -/
theorem prog' {R : PhaseRun tkRule w k} {B i : ℕ} (F : Fr R B) (hS : St' R i B)
    (hS' : St' R i (B + 1 + 1 + 1 + 1 + 1)) {a : Fin k} {d : ℕ}
    (ha' : Zo R (B + 1 + 1 + 1 + 1 + 1) a) (hn : ¬ Fd R i B (R.pos B a))
    (h : Dst (Fd R i B) (Nc R i B) (R.pos B a) d) :
    ∃ d' < d, Dst (Fd R i (B + 1 + 1 + 1 + 1 + 1)) (Nc R i (B + 1 + 1 + 1 + 1 + 1))
      (R.pos (B + 1 + 1 + 1 + 1 + 1) a) d' := by
  have h9 := F.h9
  have ha := F.zo ha'
  have hI5 := (run_slot0 R F.m4 (by omega)).1
  obtain ⟨r2, c2⟩ := F.c2
  obtain ⟨r3, c3⟩ := F.c3
  have hC2 : CyH R (i + 1) (B + 1 + 1) := cyh2 F fun h hh hl => by
    by_contra hc
    exact hl (hS h hh (by omega)).2.1
  have hC3 := cyh78 F.m2 (by omega) hC2
  have ra : (rc R B a).role ≤ 1 := le_of_eq ha
  have ra2 : (rc R (B + 1 + 1) a).role ≤ 1 := by rw [F.r2]; exact ra
  have ra3 : (rc R (B + 1 + 1 + 1) a).role ≤ 1 := by rw [F.r3]; exact ra
  have p5 := pos0 F.m4 (by omega) a
  have lo3 : Loc R (B + 1 + 1 + 1) (i + 1) a →
      Fd R i (B + 1 + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1 + 1) a) := fun h => by
    have h4 := loc78 R F.m3 (by omega) c3 ra3 h
    obtain ⟨o, m, hpo, N⟩ := exists_nod F.m4 (by omega) a
    exact fd_of hI5.rest (nod_role N) (by rw [pos0 F.m4 (by omega) o, p5]; exact hpo)
      (lt_of_lt_of_le (F.loc_le N h4 hpo.symm) N.res.2.2.1)
  cases h with
  | z h => exact absurd h hn
  | @s _ u d0 hN hD =>
    have zero : Fd R i (B + 1 + 1 + 1 + 1 + 1) (R.pos (B + 1 + 1 + 1 + 1 + 1) a) →
        ∃ d' < d0 + 1, Dst (Fd R i (B + 1 + 1 + 1 + 1 + 1)) (Nc R i (B + 1 + 1 + 1 + 1 + 1))
          (R.pos (B + 1 + 1 + 1 + 1 + 1) a) d' := fun h => ⟨0, Nat.succ_pos _, .z h⟩
    have atu : R.pos (B + 1 + 1 + 1 + 1) a = u →
        ∃ d' < d0 + 1, Dst (Fd R i (B + 1 + 1 + 1 + 1 + 1)) (Nc R i (B + 1 + 1 + 1 + 1 + 1))
          (R.pos (B + 1 + 1 + 1 + 1 + 1) a) d' := fun h => by
      obtain ⟨d', hd, h'⟩ := dst_unit' F hS hS' hD
      exact ⟨d', by omega, by rw [p5, h]; exact h'⟩
    obtain ⟨x, hx, hp, hl, hP⟩ := hN
    have hh : (rc R B x).head = false := by
      by_contra hh
      exact (hS x ⟨hx, by simpa using hh⟩ hl).2.1 a ha hp.symm
    have p2 := ((F.idle hx hh).1 a ha hp.symm).2
    obtain ⟨m1, m2, -⟩ := F.mo x hx
    by_cases h2 : (rc R (B + 1 + 1) x).head = true
    · obtain ⟨-, k2⟩ := F.stayHd ha ⟨m1, h2⟩ (m2.trans p2.symm)
      obtain ⟨-, s5, -, -⟩ := mono5 F hx
      have hpx : R.pos (B + 1 + 1 + 1 + 1 + 1) x = R.pos (B + 1 + 1 + 1 + 1 + 1) a := by
        rw [pos0 F.m4 (by omega) x, p5]; exact k2
      refine zero (fd_of hI5.rest s5 hpx ?_)
      by_contra hc
      exact (hS' x ⟨s5, (keep5 F m1).1 h2⟩ (not_lt.mp hc)).2.1 a ha' hpx.symm
    have h2 : (rc R (B + 1 + 1) x).head = false := by simpa using h2
    have hL := pt2 F hx hP h2
    obtain ⟨n1, n2, -, n4, n5⟩ := se78 F.m2 (by omega) m1
    rcases mv78 F.m2 (by omega) ra2 with e | ⟨j, hj, hpj, -, hLj, -⟩
    · have hpa : R.pos (B + 1 + 1 + 1) x = R.pos (B + 1 + 1 + 1) a := by
        rw [n2, m2, e, p2]
      by_cases hcy : ∃ c, Cy R (B + 1 + 1 + 1) c ∧
          R.pos (B + 1 + 1 + 1) c = R.pos (B + 1 + 1 + 1) a
      · obtain ⟨c, hc, hpc⟩ := hcy
        exact zero (lo3 (Or.inr ⟨c, hc, hpc, hC3 c hc⟩))
      · refine atu (mvH F.m3 (by omega) ra3 ⟨n1, F.m3.away trivial x n1⟩ hpa (n4.trans h2)
          (fun c hc hpc => hcy ⟨c, hc, hpc⟩) (Or.inl (by omega)) ?_)
        rw [n5, e, p2]; exact hL
    · obtain rfl := F.m2.inj j x hj.1 m1 (hpj.trans (p2.trans m2.symm))
      rw [p2] at hLj
      have p3 := hLj.unique hL
      rcases mv78 F.m3 (by omega) ra3 with e | ⟨y, hy, hpy, hhy, hLy, -⟩
      · exact atu (e.trans p3)
      · have hyB : Se R B y := by have := hy.1; unfold Se at this ⊢; rwa [F.r3] at this
        obtain ⟨y1, y2, y3⟩ := F.mo y hyB
        obtain ⟨z1, z2, z3, z4, z5⟩ := se78 F.m2 (by omega) y1
        have hpyB : R.pos B y = u := by rw [← y2, ← z2, hpy, p3]
        cases hD with
        | z hu =>
          refine zero (lo3 (Or.inl ⟨y, hy.1, hpy, ?_⟩))
          rw [z3]
          exact lt_of_lt_of_le (hu y hyB hpyB) (gl_mono y3)
        | @s _ u2 d1 hN' hD' =>
          obtain ⟨y', hy', hpy', -, hP'⟩ := hN'
          obtain rfl := F.inv.rest.inj y' y hy' hyB (hpy'.trans hpyB.symm)
          have hL' := pt2 F hyB hP' (z4.symm.trans hhy)
          rw [z5, p3, ← hpyB] at hLy
          obtain ⟨d', hd, h'⟩ := dst_unit' F hS hS' hD'
          exact ⟨d', by omega, by rw [p5, hLy.unique hL']; exact h'⟩

/-- The distance of a node to an empty or high node is at most `n`, when the tokens are stuck. -/
theorem chase_start (R : PhaseRun tkRule w k) (h0 : Start R) {U i : ℕ} (hU : Pre R U)
    (hS : St' R i (rest U)) (v : Fin w.n) :
    ∃ d ≤ w.n, Dst (Fd R i (rest U)) (Nc R i (rest U)) v d := by
  have hI := inv_rest R h0 hU
  obtain ⟨r, hr, hc⟩ := pointers R h0 hU
  obtain ⟨key, hk⟩ := exists_key hI.rest (toLex (toLex (0, 0), 0) : (ℕ ×ₗ ℕ) ×ₗ ℕ)
    fun x => toLex (gp R (rest U) x, if (rc R (rest U) x).head = true then U + 1 else r x)
  refine exists_dst (G := fun _ => True) key ?_ trivial
  rintro v -
  by_cases hF : Fd R i (rest U) v
  · exact Or.inl hF
  unfold Fd at hF
  push Not at hF
  obtain ⟨x, hx, rfl, hl⟩ := hF
  right
  by_cases hh : (rc R (rest U) x).head = true
  · obtain ⟨-, -, p, fw, hp0, hple, ht, hall⟩ := hS x ⟨hx, hh⟩ hl
    obtain ⟨u, hu⟩ := exists_lead hp0 hple
    refine ⟨u, ⟨x, hx, rfl, hl, Or.inr ⟨hh, p, fw, ht, hu⟩⟩, ?_⟩
    by_cases hj : ∃ j, Se R (rest U) j ∧ R.pos (rest U) j = u
    · obtain ⟨j, hj, rfl⟩ := hj
      refine Or.inr ⟨trivial, ?_⟩
      rw [hk x hx, hk j hj, Prod.Lex.toLex_lt_toLex]
      exact Or.inl (hall j (TriangleKKMSProbe.lead_nb R hj hu))
    · exact Or.inl fun j hj' hp => absurd ⟨j, hj', hp⟩ hj
  · have hh' : (rc R (rest U) x).head = false := by simpa using hh
    obtain ⟨j, hn, hg, hrj⟩ := hc x hx hh'
    refine ⟨R.pos (rest U) j, ⟨x, hx, rfl, hl, Or.inl ⟨hh', TriangleKKMSProbe.nb_lead R hn⟩⟩,
      Or.inr ⟨trivial, ?_⟩⟩
    rw [hk x hx, hk j hn.2.1, Prod.Lex.toLex_lt_toLex]
    rcases hg.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      dsimp only
      rw [ite_eq_right hh]
      split
      · exact Nat.lt_succ_of_le (hr x)
      · rename_i hjh
        exact hrj h.symm (by simpa using hjh)

/-- **The chase of a zombie**: after at most `d` units it is at a node of a level above `i`. -/
theorem chase_run (R : PhaseRun tkRule w k) (h0 : Start R) {T i : ℕ} (hU : Pre R T) {a : Fin k} :
    ∀ d V, V + d ≤ T → (∀ W, V ≤ W → W ≤ T → St' R i (rest W)) → Zo R (rest V) a →
      Dst (Fd R i (rest V)) (Nc R i (rest V)) (R.pos (rest V) a) d →
      ∃ W, V ≤ W ∧ W ≤ V + d ∧ (¬ Zo R (rest W) a ∨ Fd R i (rest W) (R.pos (rest W) a)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V hV hs ha hD
    by_cases hn : Fd R i (rest V) (R.pos (rest V) a)
    · exact ⟨V, le_rfl, by omega, Or.inr hn⟩
    have hd : 0 < d := by
      cases hD with
      | z h => exact absurd h hn
      | s _ _ => exact Nat.succ_pos _
    by_cases ha' : Zo R (rest (V + 1)) a
    swap
    · exact ⟨V + 1, by omega, by omega, Or.inl ha'⟩
    have hP : Pre R (V + 1) := fun W hW => hU W (by omega)
    have hPV : Pre R V := fun W hW => hP W (Nat.lt_succ_of_lt hW)
    obtain ⟨F, hp, hf⟩ := fr_unit R h0 hP
    have E := eqs_of hp hf
    have hIV := inv_rest R h0 hPV
    have hFd : ∀ v, Fd R i (rest V) v ↔ Fd R i (rest V + 4) v := fun v => by
      unfold Fd; simp only [E.se, E.pos, E.gl]
    have hS : St' R i (rest V + 4) := by
      intro h hh hl
      rw [← E.hd] at hh
      rw [← E.gl] at hl
      obtain ⟨-, h2, p, fw, h3, h4, h5, h6⟩ := hs V le_rfl (by omega) h hh hl
      rw [E.hd] at hh
      rw [E.lone] at h2
      rw [E.pos] at h4
      rw [E.nb, E.gp] at h6
      exact ⟨hh, h2, p, fw, h3, h4,
        TriangleKKMSProbe.probe_frame R h0 hPV (by rw [E.hd]; exact hh) h5, h6⟩
    have hS' : St' R i (rest V + 4 + 1 + 1 + 1 + 1 + 1) := by
      rw [← rest_succ]; exact hs (V + 1) (by omega) (by omega)
    have hN : ∀ v u, Nc R i (rest V) v u → Nc R i (rest V + 4) v u := by
      rintro v u ⟨x, hx, hpx, hl, hP⟩
      refine ⟨x, by rw [← E.se]; exact hx, by rw [hp]; exact hpx, by rw [← E.gl]; exact hl, ?_⟩
      rcases hP with ⟨hh, hL⟩ | ⟨hh, p, fw, ht, hL⟩
      · refine Or.inl ⟨by rw [← E.head]; exact hh, ?_⟩
        rw [probe_nxt R hIV (by unfold rest; omega) hh, hp]; exact hL
      · exact Or.inr ⟨by rw [← E.head]; exact hh, p, fw,
          TriangleKKMSProbe.probe_frame R h0 hPV ⟨hx, hh⟩ ht, by rw [hp]; exact hL⟩
    have hD' := hD.mono (fun v => (hFd v).mp) hN
    rw [← hp] at hD' hn
    rw [rest_succ] at ha'
    obtain ⟨d', hd', h'⟩ := prog' F hS hS' ha' (fun h => hn ((hFd _).mpr h)) hD'
    rw [← rest_succ] at h' ha'
    obtain ⟨W, h1, h2, h3⟩ := ih d' hd' (V + 1) (by omega)
      (fun W hW => hs W (by omega)) ha' h'
    exact ⟨W, by omega, by omega, h3⟩

/-! ## P9 -/

/-- Free weak zombies end their chase within `n + 1` units, when every token with zombies has at least
their level. -/
theorem weak_chase (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + w.n + 1))
    {a : Fin k} (ha : Zo R (rest U) a) (i : ℕ)
    (hi : ∀ j, Se R (rest U) j → R.pos (rest U) j = R.pos (rest U) a → i ≤ (rc R (rest U) j).gl)
    (hs : ∀ V, U ≤ V → V ≤ U + w.n + 1 → Heavy R (rest V) i) :
    ∃ V, U ≤ V ∧ V ≤ U + w.n + 1 ∧ (¬ Zo R (rest V) a ∨
      ∃ j, Se R (rest V) j ∧ R.pos (rest V) j = R.pos (rest V) a ∧
        (i < (rc R (rest V) j).gl ∨ (rc R (rest V) j).head = true ∨
          (rc R (rest V) j).gl ≤ (rc R (rest V) j).grave ∨
          ∃ b, Zo R (rest V) b ∧ R.pos (rest V) b = R.pos (rest V) a ∧
            (rc R (rest V) j).gl ≤ (rc R (rest V) b).lvl)) := by
  have hP : ∀ {V}, V ≤ U + w.n + 1 → Pre R V := fun hV W hW => hU W (by omega)
  obtain ⟨x, hx, hpx⟩ := (inv_rest R h0 (hP (V := U) (by omega))).rest.host a
  obtain ⟨d, hd, hD⟩ := weak_start R h0 (hP (by omega)) hx (hi x hx hpx)
  rw [hpx] at hD
  obtain ⟨V, h1, h2, h3⟩ := weak_run R h0 hU d U (by omega) hs ha hD
  refine ⟨V, h1, by omega, ?_⟩
  rcases h3 with h3 | h3
  · exact Or.inl h3
  have hI := inv_rest R h0 (hP (V := V) (by omega))
  obtain ⟨j, hj, hpj⟩ := hI.rest.host a
  refine Or.inr ⟨j, hj, hpj, ?_⟩
  by_cases hl : i < (rc R (rest V) j).gl
  · exact Or.inl hl
  have hl := not_lt.mp hl
  rcases h3 with ⟨y, hp, ⟨hy, -⟩ | ⟨hy, -⟩⟩ | ⟨y, hp, hy, h | h⟩ | ⟨b, hp, hb, h⟩
  · obtain rfl := hI.rest.inj y j hy.1 hj (hp.trans hpj.symm)
    exact Or.inr (Or.inl hy.2)
  · have := hy.2; rw [(hI.rest.calm y).2.1] at this; simp at this
  · obtain rfl := hI.rest.inj y j hy hj (hp.trans hpj.symm)
    exact Or.inl h
  · obtain rfl := hI.rest.inj y j hy hj (hp.trans hpj.symm)
    exact Or.inr (Or.inr (Or.inl (hl.trans h)))
  · refine Or.inr (Or.inr (Or.inr ⟨b, (hI.rest.role b).resolve_left fun hs => ?_, hp, hl.trans h⟩))
    unfold Se at hs; omega

/-- Every zombie passes level `i` within `n + 1` units, when the tokens up to that level are stuck. -/
theorem chase (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + w.n + 1))
    {a : Fin k} (ha : Zo R (rest U) a) (i : ℕ)
    (hl : ∀ j, Se R (rest U) j → R.pos (rest U) j = R.pos (rest U) a → i ≤ (rc R (rest U) j).gl)
    (hs : ∀ V, U ≤ V → V ≤ U + w.n + 1 → ∀ h, Hd R (rest V) h → (rc R (rest V) h).gl ≤ i →
      Stuck R (rest V) h) :
    ∃ V, U ≤ V ∧ V ≤ U + w.n + 1 ∧ (¬ Zo R (rest V) a ∨
      ∃ j, Se R (rest V) j ∧ R.pos (rest V) j = R.pos (rest V) a ∧ i < (rc R (rest V) j).gl) := by
  have _ := hl
  obtain ⟨d, hd, hD⟩ := chase_start R h0 (fun W hW => hU W (by omega)) (hs U le_rfl (by omega))
    (R.pos (rest U) a)
  obtain ⟨V, h1, h2, h3⟩ := chase_run R h0 hU d U (by omega) hs ha hD
  refine ⟨V, h1, by omega, h3.imp_right fun h3 => ?_⟩
  obtain ⟨j, hj, hpj⟩ := (inv_rest R h0 (U := V) fun W hW => hU W (by omega)).rest.host a
  exact ⟨j, hj, hpj, h3 j hj hpj⟩

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSChase
