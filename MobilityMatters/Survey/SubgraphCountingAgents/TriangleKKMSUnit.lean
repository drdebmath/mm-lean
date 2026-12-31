module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers

@[expose] public section

/-!
# Token-head rule, piece P4: what one unit does to tokens, zombies and empty nodes

Piece P4 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant, piece P4 | `Light`, `Heavy` | DEFINED |
| own variant: origin of a token; zombies of a node stay together | `Fr.src4`, `tog78` | PROVED |
| own variant (rule of hub task #6919), piece P4 | `token_step` | PROVED |
| own variant (rule of hub task #6919), piece P4 | `token_move` | PROVED |
| own variant (rule of hub task #6919), piece P4 | `lone_stay` | PROVED |
| own variant (rule of hub task #6919), piece P4 | `fill` | PROVED |
| own variant (rule of hub task #6919), piece P4 | `zombie_step` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSProbe
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers

variable {w : GraphAgentInstance} {k : ℕ}

/-- All zombies at the node of `j` are below the level of `j`. -/
def Light (R : PhaseRun tkRule w k) (t : ℕ) (j : Fin k) : Prop :=
  ∀ a, Zo R t a → R.pos t a = R.pos t j → (rc R t a).lvl < (rc R t j).gl
/-- Every token with zombies has a level of at least `l`. -/
def Heavy (R : PhaseRun tkRule w k) (t l : ℕ) : Prop :=
  ∀ h, Hd R t h → ¬ Lone R t h → l ≤ (rc R t h).gl

/-! ## The frame of one unit -/

/-- The rounds of one unit from slot 5 (round `B`) to the next rest round, with the invariants of
the pieces P1 and P3. -/
structure Fr (R : PhaseRun tkRule w k) (B : ℕ) : Prop where
  h9 : B % 9 = 5
  inv : Inv R B
  ps : ∀ i, Hd R B i → (rc R B i).pass ≤ 2
  go : Go R B (B + 1)
  m2 : Mid R (B + 1 + 1) False
  m3 : Mid R (B + 1 + 1 + 1) True
  m4 : Mid R (B + 1 + 1 + 1 + 1) True
  mo : ∀ i, Se R B i → Se R (B + 1 + 1) i ∧ R.pos (B + 1 + 1) i = R.pos B i ∧
    gp R B i ≤ gp R (B + 1 + 1) i
  c2 : ∃ r, Chain R (B + 1 + 1) r
  c3 : ∃ r, Chain R (B + 1 + 1 + 1) r
  c4 : ∃ r, Chain R (B + 1 + 1 + 1 + 1) r
  lv : ∀ a j, Zo R (B + 1 + 1 + 1 + 1 + 1) a → Se R (B + 1 + 1 + 1 + 1 + 1) j →
    R.pos (B + 1 + 1 + 1 + 1 + 1) j = R.pos (B + 1 + 1 + 1 + 1 + 1) a →
    (rc R (B + 1 + 1 + 1 + 1 + 1) a).lvl ≤ (rc R (B + 1 + 1 + 1 + 1 + 1) j).gl

/-! ## Slots 7 and 8: what is kept, and that the zombies of a node stay together -/

/-- The rule in slots 7 and 8. -/
theorem co78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (i : Fin k) : co R t i = slot78 (ag R t i) (al R t i) := by
  have : (ag R t i).2.clk % 9 = 7 ∨ (ag R t i).2.clk % 9 = 8 := by
    show (rc R t i).clk % 9 = 7 ∨ (rc R t i).clk % 9 = 8
    rw [hM.clk]; exact h9
  rcases this with this | this <;> simp [co, core, this]

/-- Slots 7 and 8 change only the clock, the marks `away` and `grave`, the level and the entry. -/
theorem rec78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (i : Fin k) : ∃ a g v e, rc R (t + 1) i =
      { tick (rc R t i) with away := a, grave := g, lvl := v, entry := e } := by
  have hc := co78 R hM h9 i
  have h3 : (rc R t i).role ≠ 3 := by have := hM.role i; omega
  by_cases hi : Se R t i
  · unfold slot78 at hc
    rw [ite_eq_left ((isS_ag R).mpr hi), settle78_eq (hM.se i hi).2.1] at hc
    exact ⟨_, _, (rc R t i).lvl, (rc R t i).entry, (step_stay R h3 hc).1⟩
  · obtain ⟨v, p, h⟩ := slot78_zo (l := al R t i) (me := ag R t i) (by
      rw [← Bool.not_eq_true, isS_ag]; exact hi)
    rw [← hc] at h
    rcases step_any R h3 with ⟨e1, -⟩ | ⟨e, e1, -⟩
    · rw [h] at e1
      exact ⟨(rc R t i).away, (rc R t i).grave, v, (rc R t i).entry, e1⟩
    · rw [h] at e1
      exact ⟨(rc R t i).away, (rc R t i).grave, v, e, e1⟩

/-- Slots 7 and 8 keep the roles. -/
theorem role78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (i : Fin k) : (rc R (t + 1) i).role = (rc R t i).role := by
  obtain ⟨a, g, v, e, h⟩ := rec78 R hM h9 i
  rw [h]; rfl

/-- The port that the zombies of a node with the list `l` use in slot 7 or 8. -/
def pt (t : ℕ) (l : List Ag) : ℕ :=
  match psi l with
  | none => 0
  | some s =>
    if s.2.head = true ∨ (l.filter isZ).any (fun a => a.2.tk) = true then 0
    else if t % 9 = 8 ∨ weak78 l s = true then s.2.nxt else 0

/-- All zombies of a node use the same port in slot 7 or 8, and no level decreases. -/
theorem zo78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a : Fin k} (ha : (rc R t a).role ≤ 1) :
    ∃ v, (rc R t a).lvl ≤ v ∧ co R t a = ({ tick (rc R t a) with lvl := v }, pt t (al R t a)) := by
  have hc := co78 R hM h9 a
  unfold slot78 at hc
  rw [ite_eq_right (by rw [isS_ag]; unfold Se; omega)] at hc
  cases hps : psi (al R t a) with
  | none =>
    have hp : pt t (al R t a) = 0 := by unfold pt; rw [hps]
    rw [hps] at hc
    rw [hp]
    exact ⟨_, le_rfl, hc⟩
  | some s =>
    rw [hps] at hc
    dsimp only at hc
    by_cases hb : s.2.head = true ∨ ((al R t a).filter isZ).any (fun a => a.2.tk) = true
    · have hp : pt t (al R t a) = 0 := by unfold pt; rw [hps]; exact ite_eq_left hb
      rw [ite_eq_left hb] at hc
      rw [hp]
      exact ⟨_, le_rfl, hc⟩
    · have hp : pt t (al R t a) =
          if t % 9 = 8 ∨ weak78 (al R t a) s = true then s.2.nxt else 0 := by
        unfold pt; rw [hps]; exact ite_eq_right hb
      have hk : (ag R t a).2.clk = t := hM.clk a
      rw [ite_eq_right hb, hk] at hc
      rw [hp]
      refine ⟨_, ?_, hc⟩
      unfold lvl78
      split
      · exact le_max_left _ _
      · exact le_rfl

/-- Agents of one node that use the same port stay together. -/
theorem pos_port (R : PhaseRun tkRule w k) {t : ℕ} {a y : Fin k} (ha : (rc R t a).role ≠ 3)
    (hy : (rc R t y).role ≠ 3) (hp : R.pos t a = R.pos t y) (h : (co R t a).2 = (co R t y).2) :
    R.pos (t + 1) a = R.pos (t + 1) y := by
  rcases step_any R ha with ⟨-, a2, a3⟩ | ⟨e, -, a2, -⟩ <;>
    rcases step_any R hy with ⟨-, b2, b3⟩ | ⟨e', -, b2, -⟩
  · rw [a2, b2, hp]
  · rw [h, hp] at a3; exact absurd ⟨b2.1, b2.2.1⟩ a3
  · rw [h, hp] at a2; exact absurd ⟨a2.1, a2.2.1⟩ b3
  · rw [h, hp] at a2; exact a2.unique b2

/-- **The zombies of a node stay together** in slots 7 and 8. -/
theorem tog78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a y : Fin k} (ha : (rc R t a).role ≤ 1)
    (hy : (rc R t y).role ≤ 1) (hp : R.pos t a = R.pos t y) :
    R.pos (t + 1) a = R.pos (t + 1) y := by
  obtain ⟨v, -, h1⟩ := zo78 R hM h9 ha
  obtain ⟨v', -, h2⟩ := zo78 R hM h9 hy
  refine pos_port R (by omega) (by omega) hp ?_
  rw [h1, h2, al_congr R hp]

/-- The level of a zombie does not decrease in slots 7 and 8. -/
theorem lvl78_mono (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a : Fin k} (ha : (rc R t a).role ≤ 1) :
    (rc R t a).lvl ≤ (rc R (t + 1) a).lvl := by
  obtain ⟨v, hv, h⟩ := zo78 R hM h9 ha
  rcases step_any R (t := t) (i := a) (by omega) with ⟨e, -⟩ | ⟨e', e, -⟩ <;>
    (rw [e, h]; exact hv)

/-- A zombie stays in slots 7 and 8 at a node with a token. -/
theorem stay78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {a : Fin k} (ha : (rc R t a).role ≤ 1)
    (h : (∃ j, Hd R t j ∧ R.pos t j = R.pos t a) ∨ ∃ c, Cy R t c ∧ R.pos t c = R.pos t a) :
    rc R (t + 1) a = tick (rc R t a) ∧ R.pos (t + 1) a = R.pos t a := by
  rcases slot78_zombie R hM h9 ha with h' | ⟨j, v, p, hj, hpj, hhj, hno, -⟩
  · exact h'
  · rcases h with ⟨x, hx, hxp⟩ | ⟨c, hc, hcp⟩
    · have := hM.inj x j hx.1 hj (hxp.trans hpj.symm)
      have h2 := hx.2
      rw [this, hhj] at h2; simp at h2
    · exact absurd hcp (hno c hc)

/-- A held token stays in slots 7 and 8. -/
theorem hd78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {j : Fin k} (hj : Hd R t j) :
    Hd R (t + 1) j ∧ R.pos (t + 1) j = R.pos t j := by
  obtain ⟨h1, h2, -⟩ := (run_slot78 R hM h9).2 j hj.1
  obtain ⟨a, g, v, e, h⟩ := rec78 R hM h9 j
  exact ⟨⟨h1, by rw [h]; exact hj.2⟩, h2⟩

/-- A carried token stays in slots 7 and 8. -/
theorem cy78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {c : Fin k} (hc : Cy R t c) :
    Cy R (t + 1) c ∧ R.pos (t + 1) c = R.pos t c ∧ (rc R (t + 1) c).tl = (rc R t c).tl ∧
      (rc R (t + 1) c).tb = (rc R t c).tb := by
  obtain ⟨e, h⟩ := stay78 R hM h9 hc.1 (Or.inr ⟨c, hc, rfl⟩)
  refine ⟨?_, h, by rw [e]; rfl, by rw [e]; rfl⟩
  unfold Cy
  rw [e]; exact hc

/-- Slots 7 and 8 make no token. -/
theorem tkn78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {x : Fin k} (hx : Tkn R (t + 1) x) : Tkn R t x := by
  obtain ⟨a, g, v, e, h⟩ := rec78 R hM h9 x
  unfold Tkn Hd Se at hx ⊢
  rw [h] at hx; exact hx

/-- The smallest zombie at a node without a token takes the grave. -/
theorem grave78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) {j a : Fin k} (hj : Ho R t j) (hh : (rc R t j).head = false)
    (ha : (rc R t a).role ≤ 1) (hp : R.pos t a = R.pos t j)
    (hno : ∀ z, Cy R t z → R.pos t z ≠ R.pos t j) :
    ∃ y, (rc R t y).role ≤ 1 ∧ R.pos t y = R.pos t j ∧
      (rc R t j).grave ≤ (rc R (t + 1) y).lvl := by
  cases hpk : pick labLt ((al R t j).filter isZ) with
  | none =>
    have : ag R t a ∈ (al R t j).filter isZ :=
      List.mem_filter.mpr ⟨(mem_al R).mpr ⟨a, hp, rfl⟩, (isZ_ag R).mpr ha⟩
    rw [pick_none hpk] at this
    simp at this
  | some s =>
    have hs := List.mem_filter.mp (pick_mem hpk)
    obtain ⟨y, hy, rfl⟩ := (mem_al R).mp hs.1
    have hyr := (isZ_ag R).mp hs.2
    refine ⟨y, hyr, hy, ?_⟩
    have hc := co78 R hM h9 y
    unfold slot78 at hc
    rw [ite_eq_right (by rw [isS_ag]; unfold Se; omega), al_congr R hy,
      psi_eq R rfl hj fun x hx hxo => hM.inj x j hxo.1 hj.1 hx] at hc
    dsimp only at hc
    rw [ite_eq_right (by
      rintro (h | h)
      · rw [show (ag R t j).2.head = (rc R t j).head from rfl, hh] at h; simp at h
      · obtain ⟨x, hx, hxt⟩ := List.any_eq_true.mp h
        have hx := List.mem_filter.mp hx
        obtain ⟨z, hz, rfl⟩ := (mem_al R).mp hx.1
        exact hno z ⟨(isZ_ag R).mp hx.2, hxt⟩ hz)] at hc
    have hl : lvl78 (ag R t y) (al R t j) (ag R t j) = max (rc R t y).lvl (rc R t j).grave := by
      unfold lvl78
      rw [hpk]
      exact ite_eq_left rfl
    rw [hl] at hc
    rcases step_any R (t := t) (i := y) (by omega) with ⟨e, -⟩ | ⟨e', e, -⟩ <;>
      (rw [e, hc]; exact le_max_right _ _)

/-! ## From slot 5 to slot 0 -/

/-- The roles before slot 7. -/
theorem Fr.r2 {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) (i : Fin k) : (rc R (B + 1 + 1) i).role = (rc R B i).role := by
  rcases F.inv.rest.role i with h | h
  · exact (F.mo i h).1.trans h.symm
  · have h1 : (rc R (B + 1) i).role = (rc R B i).role := F.go.role i
    unfold Zo at h
    rw [(slot6_zo R F.go.clk (by have := F.h9; omega) (by omega)).1]
    exact h1

/-- The roles before slot 8. -/
theorem Fr.r3 {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) (i : Fin k) : (rc R (B + 1 + 1 + 1) i).role = (rc R B i).role :=
  (role78 R F.m2 (by have := F.h9; omega) i).trans (F.r2 i)

/-- The roles before slot 0. -/
theorem Fr.r4 {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) (i : Fin k) : (rc R (B + 1 + 1 + 1 + 1) i).role = (rc R B i).role :=
  (role78 R F.m3 (by have := F.h9; omega) i).trans (F.r3 i)

/-- Zombies that share a node before slot 7 share a node before slot 0. -/
theorem Fr.tog {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a y : Fin k} (ha : Zo R B a) (hy : Zo R B y)
    (hp : R.pos (B + 1 + 1) a = R.pos (B + 1 + 1) y) :
    R.pos (B + 1 + 1 + 1 + 1) a = R.pos (B + 1 + 1 + 1 + 1) y := by
  have h9 := F.h9
  unfold Zo at ha hy
  have a2 := F.r2 a; have a3 := F.r3 a; have y2 := F.r2 y; have y3 := F.r3 y
  exact tog78 R F.m3 (by omega) (by omega) (by omega)
    (tog78 R F.m2 (by omega) (by omega) (by omega) hp)

/-- A zombie that shares its node with a held token before slot 7 stays there. -/
theorem Fr.stayHd {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a j : Fin k} (ha : Zo R B a) (hj : Hd R (B + 1 + 1) j)
    (hp : R.pos (B + 1 + 1) j = R.pos (B + 1 + 1) a) : Hd R (B + 1 + 1 + 1 + 1) j ∧
      R.pos (B + 1 + 1 + 1 + 1) j = R.pos (B + 1 + 1 + 1 + 1) a := by
  have h9 := F.h9
  unfold Zo at ha
  have a2 := F.r2 a; have a3 := F.r3 a
  obtain ⟨j3, p3⟩ := hd78 R F.m2 (by omega) hj
  obtain ⟨-, q3⟩ := stay78 R F.m2 (by omega) (a := a) (by omega) (Or.inl ⟨j, hj, hp⟩)
  have hp3 : R.pos (B + 1 + 1 + 1) j = R.pos (B + 1 + 1 + 1) a := by rw [p3, q3, hp]
  obtain ⟨j4, p4⟩ := hd78 R F.m3 (by omega) j3
  obtain ⟨-, q4⟩ := stay78 R F.m3 (by omega) (a := a) (by omega) (Or.inl ⟨j, j3, hp3⟩)
  exact ⟨j4, by rw [p4, q4, hp3]⟩

/-- A zombie that shares its node with a carried token before slot 7 stays there. -/
theorem Fr.stayCy {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a c : Fin k} (ha : Zo R B a) (hc : Cy R (B + 1 + 1) c)
    (hp : R.pos (B + 1 + 1) c = R.pos (B + 1 + 1) a) : Cy R (B + 1 + 1 + 1 + 1) c ∧
      R.pos (B + 1 + 1 + 1 + 1) c = R.pos (B + 1 + 1 + 1 + 1) a ∧
      (rc R (B + 1 + 1 + 1 + 1) c).tl = (rc R (B + 1 + 1) c).tl ∧
      (rc R (B + 1 + 1 + 1 + 1) c).tb = (rc R (B + 1 + 1) c).tb := by
  have h9 := F.h9
  unfold Zo at ha
  have a2 := F.r2 a; have a3 := F.r3 a
  obtain ⟨j3, p3, l3, b3⟩ := cy78 R F.m2 (by omega) hc
  obtain ⟨-, q3⟩ := stay78 R F.m2 (by omega) (a := a) (by omega) (Or.inr ⟨c, hc, hp⟩)
  have hp3 : R.pos (B + 1 + 1 + 1) c = R.pos (B + 1 + 1 + 1) a := by rw [p3, q3, hp]
  obtain ⟨j4, p4, l4, b4⟩ := cy78 R F.m3 (by omega) j3
  obtain ⟨-, q4⟩ := stay78 R F.m3 (by omega) (a := a) (by omega) (Or.inr ⟨c, j3, hp3⟩)
  exact ⟨j4, by rw [p4, q4, hp3], l4.trans l3, b4.trans b3⟩

/-- Slots 5 and 6 at a node without a token: the zombies stay, and the settler keeps its record or
gets a token. -/
theorem Fr.idle {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {j : Fin k} (hj : Se R B j) (hh : (rc R B j).head = false) :
    (∀ a, Zo R B a → R.pos B a = R.pos B j → rc R (B + 1 + 1) a = tick (tick (rc R B a)) ∧
      R.pos (B + 1 + 1) a = R.pos B j) ∧
    (rc R (B + 1 + 1) j = tick (tick (rc R B j)) ∨ Hd R (B + 1 + 1) j) := by
  have h9 := F.h9
  rcases slot5_node R F.inv h9 hj with ⟨h, -⟩ | ⟨p, fw, u, h, -⟩
  swap
  · rw [hh] at h; simp at h
  refine ⟨fun a ha hp => ?_, ?_⟩
  · obtain ⟨e, ep⟩ := h a hp
    have hr : (rc R (B + 1) a).role ≤ 1 := by rw [F.go.role]; exact le_of_eq ha
    obtain ⟨e', ep'⟩ := slot6_zo R F.go.clk (by omega) hr
    exact ⟨by rw [e', e], by rw [ep', ep, hp]⟩
  · obtain ⟨e, ep⟩ := h j rfl
    have hho : Ho R (B + 1) j := by
      unfold Ho Se; rw [e]; exact ⟨hj, (F.inv.rest.calm j).2.2.1⟩
    obtain ⟨-, ⟨-, e'⟩ | ⟨b, -, -, -, -, -, e'⟩⟩ := slot6_home R F.go.clk (by omega) hho
    · exact Or.inl (by rw [e', e])
    · rcases receive_spec (w.G.degree (R.pos (B + 1) j)) (tick (rc R (B + 1) j)) (rc R (B + 1) b).tl
        (rc R (B + 1) b).tb (rc R (B + 1) b).tf (rc R (B + 1) b).tp (rc R (B + 1) b).entry with
        ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (by rw [e', h1, e])
      · exact Or.inr ⟨(F.mo j hj).1, by rw [e']; exact h1⟩

/-- **A token with zombies** stays with them, or one of them carries it and they stay together. -/
theorem Fr.withTok {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {j a : Fin k} (hj : Hd R B j) (ha : Zo R B a)
    (hp : R.pos B a = R.pos B j) :
    ((rc R (B + 1) j).head = true ∧ Hd R (B + 1 + 1) j ∧
      R.pos (B + 1 + 1) j = R.pos (B + 1 + 1) a) ∨
    ∃ c, Zo R B c ∧ R.pos B c = R.pos B j ∧ Cy R (B + 1 + 1) c ∧
      R.pos (B + 1 + 1) c = R.pos (B + 1 + 1) a ∧ (rc R (B + 1 + 1) c).tl = (rc R B j).gl ∧
      (rc R (B + 1 + 1) c).tb = (rc R B j).gb := by
  have h9 := F.h9
  have z6 : ∀ i, Zo R B i → rc R (B + 1 + 1) i = tick (rc R (B + 1) i) ∧
      R.pos (B + 1 + 1) i = R.pos (B + 1) i := fun i hi =>
    slot6_zo R F.go.clk (by omega) (by rw [F.go.role]; exact le_of_eq hi)
  rcases slot5_node R F.inv h9 hj.1 with
    ⟨h, -⟩ | ⟨p, fw, u, -, -, -, ⟨z, hz, hzp, -, -, hall⟩ | ⟨hl, -⟩⟩
  · obtain ⟨e, ep⟩ := h j rfl
    have hho : Ho R (B + 1) j := by
      unfold Ho Se; rw [e]; exact ⟨hj.1, (F.inv.rest.calm j).2.2.1⟩
    have h1 : (rc R (B + 1) j).head = true := by rw [e]; exact hj.2
    refine Or.inl ⟨h1, ⟨(F.mo j hj.1).1, ?_⟩, ?_⟩
    · obtain ⟨-, ⟨-, e'⟩ | ⟨b, -, -, -, -, -, e'⟩⟩ := slot6_home R F.go.clk (by omega) hho
      · rw [e']; exact h1
      · rcases receive_spec (w.G.degree (R.pos (B + 1) j)) (tick (rc R (B + 1) j))
          (rc R (B + 1) b).tl (rc R (B + 1) b).tb (rc R (B + 1) b).tf (rc R (B + 1) b).tp
          (rc R (B + 1) b).entry with ⟨h2, -⟩ | ⟨h2, -⟩
        · rw [e', h2]; exact h1
        · rw [e']; exact h2
    · rw [(F.mo j hj.1).2.1, (z6 a ha).2, (h a hp).2, hp]
  · obtain ⟨e, e1, e2, -⟩ := hall z hz hzp
    obtain ⟨-, -, a2, -⟩ := hall a ha hp
    rw [ite_eq_left rfl] at e1
    refine Or.inr ⟨z, hz, hzp, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [F.r2]; exact le_of_eq hz
    · rw [(z6 z hz).1, e1]; rfl
    · rw [(z6 z hz).2, (z6 a ha).2, e2, a2]
    · rw [(z6 z hz).1, e1]; rfl
    · rw [(z6 z hz).1, e1]; rfl
  · exact absurd hp (hl a ha)

/-! ## Where a zombie is: the level of its node does not decrease -/

/-- At the node of `a` there is a settler or a carried token of level at least `L`. -/
def Loc (R : PhaseRun tkRule w k) (t L : ℕ) (a : Fin k) : Prop :=
  (∃ s, Se R t s ∧ R.pos t s = R.pos t a ∧ L ≤ (rc R t s).gl) ∨
    ∃ z, Cy R t z ∧ R.pos t z = R.pos t a ∧ L ≤ (rc R t z).tl

/-- Slots 7 and 8 lead a zombie to a level that is not smaller. -/
theorem loc78 (R : PhaseRun tkRule w k) {t L : ℕ} {aw : Prop} {r : Fin k → ℕ} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hQ : Chain R t r) {a : Fin k} (ha : (rc R t a).role ≤ 1)
    (h : Loc R t L a) : Loc R (t + 1) L a := by
  have hS : ∀ s, Se R t s → Se R (t + 1) s ∧ R.pos (t + 1) s = R.pos t s ∧
      (rc R t s).gl ≤ (rc R (t + 1) s).gl := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := (run_slot78 R hM h9).2 s hs
    exact ⟨h1, h2, gl_mono h3.ge⟩
  rcases slot78_zombie R hM h9 ha with ⟨-, e2⟩ | ⟨j, v, p, hj, hpj, hhj, hno, -, hp, hc⟩
  · rcases h with ⟨s, hs, hsp, hl⟩ | ⟨z, hz, hzp, hl⟩
    · obtain ⟨h1, h2, h3⟩ := hS s hs
      exact Or.inl ⟨s, h1, by rw [h2, e2, hsp], hl.trans h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := cy78 R hM h9 hz
      exact Or.inr ⟨z, h1, by rw [h2, e2, hzp], by rw [h3]; exact hl⟩
  · have hL : L ≤ (rc R t j).gl := by
      rcases h with ⟨s, hs, hsp, hl⟩ | ⟨z, hz, hzp, -⟩
      · rw [hM.inj j s hj hs (hpj.trans hsp.symm)]; exact hl
      · exact absurd hzp (hno z hz)
    have h3 : (rc R t a).role ≠ 3 := by omega
    rcases hp with rfl | rfl
    · obtain ⟨-, e2⟩ := step_stay R h3 hc
      obtain ⟨h1, h2, h3⟩ := hS j hj
      exact Or.inl ⟨j, h1, by rw [h2, e2, hpj], hL.trans h3⟩
    · rcases hQ.nx j hj hhj with ⟨x, hx, hl, hg, -⟩ | ⟨z, hz, hl, hg⟩
      · rw [hpj] at hl
        obtain ⟨e, -, e2, -⟩ := step_go R h3 hc hl
        obtain ⟨h1, h2, h3⟩ := hS x hx
        exact Or.inl ⟨x, h1, by rw [h2, e2], hL.trans ((gl_mono hg).trans h3)⟩
      · rw [hpj] at hl
        obtain ⟨e, -, e2, -⟩ := step_go R h3 hc hl
        obtain ⟨h1, h2, h3, -⟩ := cy78 R hM h9 hz
        rw [tg_zo R hz.1] at hg
        exact Or.inr ⟨z, h1, by rw [h2, e2], by rw [h3]; exact hL.trans (lex_fst hg)⟩

/-- Before slot 0 a zombie is at a level that is at least the level of its node before. -/
theorem Fr.loc {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a j : Fin k} (ha : Zo R B a) (hj : Se R B j)
    (hp : R.pos B j = R.pos B a) : Loc R (B + 1 + 1 + 1 + 1) (rc R B j).gl a := by
  have h9 := F.h9
  have ha' := ha
  unfold Zo at ha'
  have a2 := F.r2 a; have a3 := F.r3 a
  obtain ⟨r, hr⟩ := F.c2
  obtain ⟨r', hr'⟩ := F.c3
  refine loc78 R F.m3 (by omega) hr' (by omega) (loc78 R F.m2 (by omega) hr (by omega) ?_)
  by_cases hh : (rc R B j).head = true
  · rcases F.withTok ⟨hj, hh⟩ ha hp.symm with ⟨-, h1, h2⟩ | ⟨c, -, -, h1, h2, h3, -⟩
    · exact Or.inl ⟨j, h1.1, h2, gl_mono (F.mo j hj).2.2⟩
    · exact Or.inr ⟨c, h1, h2, h3.ge⟩
  · obtain ⟨h1, -⟩ := F.idle hj (by simpa using hh)
    exact Or.inl ⟨j, (F.mo j hj).1, by rw [(F.mo j hj).2.1, (h1 a ha hp.symm).2],
      gl_mono (F.mo j hj).2.2⟩

/-! ## Where a token comes from -/

/-- The fields of a token that waits. -/
structure Keep (r m : St) : Prop where
  head : m.head = r.head
  pass : m.pass = r.pass
  pdone : m.pdone = r.pdone
  nxt : m.nxt = r.nxt
  cur : m.cur = r.cur
  par : m.par = r.par
  gl : m.gl = r.gl
  gb : m.gb = r.gb

/-- A token that waits keeps its next move. -/
theorem Keep.next_move {r m : St} (h : Keep r m) : tgt m = tgt r := by
  unfold TriangleKKMSRule.tgt tport
  rw [h.pass, h.pdone, h.nxt, h.cur, h.par]

/-- The token of `x` in round `t` is the token that `h` held in slot 5: the zombie `x` carries it
through its port; or it waits; or the lone settler `h` brought it to the settler `x`. -/
def Src (R : PhaseRun tkRule w k) (B t : ℕ) (h x : Fin k) : Prop :=
  Hd R B h ∧
  ((Zo R B x ∧ R.pos B x = R.pos B h ∧ (rc R t x).tl = (rc R B h).gl ∧
      (rc R t x).tb = (rc R B h).gb ∧
      ∃ p fw, tgt (rc R B h) = some (p, fw) ∧ Lead w (R.pos B h) p (R.pos t x)) ∨
    (x = h ∧ Keep (rc R B h) (rc R t h) ∧
      ∀ p fw, tgt (rc R B h) = some (p, fw) → p ≠ 0 → Lone R B h) ∨
    (Se R B x ∧ Lone R B h ∧ ∃ p fw, tgt (rc R B h) = some (p, fw) ∧
      Lead w (R.pos B h) p (R.pos B x) ∧
      (((rc R t x).gl = (rc R B h).gl ∧ (rc R t x).gb = (rc R B h).gb ∧
          ((rc R (B + 1) x).head = true → (rc R B x).gl ≠ (rc R B h).gl)) ∨
        (Hd R B x ∧ (rc R B x).gl = (rc R B h).gl ∧ gp R B x < gp R B h ∧
          (rc R t x).gb = (rc R B h).gb ∧ (rc R t x).gl = (rc R B h).gl + 1))))

/-- The tokens before slot 7. -/
theorem Fr.src2 {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {x : Fin k} (hx : Tkn R (B + 1 + 1) x) :
    ∃ h, Src R B (B + 1 + 1) h x := by
  have h5 := F.h9
  have calm := fun i => F.inv.rest.calm i
  have r2 := F.r2 x
  rcases F.inv.rest.role x with hs | hz
  · have hd : (rc R (B + 1 + 1) x).head = true := by
      rcases hx with h | ⟨h, -⟩
      · exact h.2
      · unfold Se at hs; omega
    have hn5 := slot5_node R F.inv h5 hs
    have kp : (rc R (B + 1) x).away = false → rc R (B + 1 + 1) x = tick (rc R (B + 1) x) →
        ∃ h, Src R B (B + 1 + 1) h x := by
      intro ha he
      have hh1 : (rc R (B + 1) x).head = true := by rw [he] at hd; exact hd
      rcases hn5 with ⟨h, h'⟩ | ⟨p, fw, u, -, -, -, ⟨z, -, -, e, -⟩ | ⟨-, e, e1, -⟩⟩
      · have e := (h x rfl).1
        have hh0 : (rc R B x).head = true := by rw [e] at hh1; exact hh1
        refine ⟨x, ⟨hs, hh0⟩, Or.inr (Or.inl ⟨rfl, ?_, fun p fw ht hp => (h' hh0 _ ht hp).1⟩)⟩
        rw [he, e]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [e] at hh1; simp at hh1
      · rw [e1] at ha; simp at ha
    by_cases ha : (rc R (B + 1) x).away = true
    · obtain ⟨-, ⟨-, e, he⟩ | ⟨j, -, -, e, he⟩⟩ := slot6_visitor R F.go (by omega) hs ha
      · rcases hn5 with ⟨h, -⟩ | ⟨p, fw, u, hh0, -, -, ⟨z, -, -, e', -⟩ | ⟨hl, e', e1, -⟩⟩
        · rw [(h x rfl).1] at ha
          exact absurd ((calm x).2.2.1.symm.trans ha) (by simp)
        · rw [e'] at ha
          exact absurd ((calm x).2.2.1.symm.trans ha) (by simp)
        · refine ⟨x, ⟨hs, hh0⟩, Or.inr (Or.inl ⟨rfl, ?_, fun _ _ _ _ => hl⟩)⟩
          rw [he, e1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [he] at hd; simp at hd
    · have ha : (rc R (B + 1) x).away = false := by simpa using ha
      have hho : Ho R (B + 1) x := ⟨by unfold Se; rw [F.go.role]; exact hs, ha⟩
      have hpx := (F.go.ho hho).2
      obtain ⟨-, ⟨-, he⟩ | ⟨b, hb, hba, hbt, hbp, -, he⟩⟩ := slot6_home R F.go.clk (by omega) hho
      · exact kp ha he
      · have hb0 : Se R B b := by unfold Se at hb ⊢; rwa [F.go.role] at hb
        rcases slot5_node R F.inv h5 hb0 with
          ⟨h, -⟩ | ⟨p, fw, u, hhb, htb, hl, ⟨z, -, -, e', -⟩ | ⟨hlo, e', e1, e2, -⟩⟩
        · rw [(h b rfl).1] at hba
          exact absurd ((calm b).2.2.1.symm.trans hba) (by simp)
        · rw [e'] at hba
          exact absurd ((calm b).2.2.1.symm.trans hba) (by simp)
        · have t1 : (rc R (B + 1) b).tl = (rc R B b).gl := by rw [e1]; rfl
          have t2 : (rc R (B + 1) b).tb = (rc R B b).gb := by rw [e1]; rfl
          have hxb : x ≠ b := by rintro rfl; rw [ha] at hba; simp at hba
          have hl' : Lead w (R.pos B b) p (R.pos B x) := by rw [← hpx, ← hbp, e2]; exact hl
          have g1 : (rc R (B + 1) x).gl = (rc R B x).gl :=
            congrArg (fun q => (ofLex q).1) (F.go.gp x)
          have g2 : (rc R (B + 1) x).gb = (rc R B x).gb :=
            congrArg (fun q => (ofLex q).2) (F.go.gp x)
          have hhx : (rc R (B + 1) x).head = true → Hd R B x := by
            intro hh1
            rcases hn5 with ⟨h, -⟩ | ⟨p, fw, u, h, -⟩
            · rw [(h x rfl).1] at hh1; exact ⟨hs, hh1⟩
            · exact ⟨hs, h⟩
          unfold receive at he
          split at he
          · rename_i hlt
            have hlt : toLex ((rc R (B + 1) x).gl, (rc R (B + 1) x).gb) <
              toLex ((rc R (B + 1) b).tl, (rc R (B + 1) b).tb) := glt_iff.mp hlt
            rw [g1, g2, t1, t2] at hlt
            split at he
            · rename_i hc
              have hc1 : (rc R (B + 1) x).head = true := hc.1
              have hc2 : (rc R (B + 1) x).gl = (rc R (B + 1) b).tl := hc.2
              refine ⟨b, ⟨hb0, hhb⟩, Or.inr (Or.inr ⟨hs, hlo, p, fw, htb, hl', Or.inr
                ⟨hhx hc1, by rw [← g1, hc2, t1], hlt, ?_, ?_⟩⟩)⟩
              · rw [he]; exact t2
              · rw [he]; exact congrArg (· + 1) t1
            · rename_i hc
              refine ⟨b, ⟨hb0, hhb⟩, Or.inr (Or.inr ⟨hs, hlo, p, fw, htb, hl', Or.inl
                ⟨?_, ?_, fun h1 h2 => hc ⟨h1, ?_⟩⟩⟩)⟩
              · rw [he]; exact t1
              · rw [he]; exact t2
              · show (rc R (B + 1) x).gl = _
                rw [g1, t1, h2]
          · split at he
            · rename_i hc
              have hc1 : (rc R (B + 1) x).gl = (rc R (B + 1) b).tl := hc.1
              have hc2 : (rc R (B + 1) x).gb = (rc R (B + 1) b).tb := hc.2
              have h1 : (rc R (B + 1 + 1) x).gl = (rc R (B + 1) x).gl := by
                rw [he]; split <;> rfl
              have h2 : (rc R (B + 1 + 1) x).gb = (rc R (B + 1) x).gb := by
                rw [he]; split <;> rfl
              refine ⟨b, ⟨hb0, hhb⟩, Or.inr (Or.inr ⟨hs, hlo, p, fw, htb, hl', Or.inl
                ⟨by rw [h1, hc1, t1], by rw [h2, hc2, t2], fun h3 _ => hxb ?_⟩⟩)⟩
              refine hd_eq F.inv (hhx h3) ⟨hb0, hhb⟩ ?_
              unfold gp
              rw [← g1, ← g2, hc1, hc2, t1, t2]
            · exact kp ha he
  · have hr : (rc R (B + 1) x).role ≤ 1 := by rw [F.go.role]; exact le_of_eq hz
    obtain ⟨e, ep⟩ := slot6_zo R F.go.clk (by omega) hr
    have ht : (rc R (B + 1) x).tk = true := by
      rcases hx with h | ⟨-, h⟩
      · have := h.1; unfold Se at this; unfold Zo at hz; omega
      · rw [e] at h; exact h
    obtain ⟨j, hj, hjp⟩ := F.inv.rest.host x
    rcases slot5_node R F.inv h5 hj with
      ⟨h, -⟩ | ⟨p, fw, u, hh, htg, hl, ⟨z, hzz, -, -, -, hall⟩ | ⟨hl, -⟩⟩
    · rw [(h x hjp.symm).1] at ht
      exact absurd ((calm x).2.1.symm.trans ht) (by simp)
    · obtain ⟨e', e1, e2, -⟩ := hall x hz hjp.symm
      by_cases hxz : x = z
      · rw [ite_eq_left hxz] at e1
        refine ⟨j, ⟨hj, hh⟩, Or.inl ⟨hz, hjp.symm, ?_, ?_, p, fw, htg, ?_⟩⟩
        · rw [e, e1]; rfl
        · rw [e, e1]; rfl
        · rw [ep, e2]; exact hl
      · rw [ite_eq_right hxz] at e1
        rw [e1] at ht
        exact absurd ((calm x).2.1.symm.trans ht) (by simp)
    · exact absurd hjp.symm (hl x hz)

/-- Slots 7 and 8 keep the origin of a token. -/
theorem Src.step {R : PhaseRun tkRule w k} {B : ℕ}
    {t : ℕ} {aw : Prop} {h x : Fin k} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) (hx : Tkn R t x) (hs : Src R B t h x) : Src R B (t + 1) h x := by
  have hp : R.pos (t + 1) x = R.pos t x := by
    rcases hx with hx | hx
    · exact (hd78 R hM h9 hx).2
    · exact (cy78 R hM h9 hx).2.1
  obtain ⟨a, g, v, e, he⟩ := rec78 R hM h9 x
  obtain ⟨hh, h1 | ⟨rfl, h2, h3⟩ | h1⟩ := hs
  · refine ⟨hh, Or.inl ?_⟩
    rw [hp, he]; exact h1
  · refine ⟨hh, Or.inr (Or.inl ⟨rfl, ?_, h3⟩)⟩
    rw [he]
    exact ⟨h2.head, h2.pass, h2.pdone, h2.nxt, h2.cur, h2.par, h2.gl, h2.gb⟩
  · refine ⟨hh, Or.inr (Or.inr ?_)⟩
    rw [he]; exact h1

/-- **The tokens before slot 0** and where they come from. -/
theorem Fr.src4 {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {x : Fin k} (hx : Tkn R (B + 1 + 1 + 1 + 1) x) :
    ∃ h, Src R B (B + 1 + 1 + 1 + 1) h x := by
  have h9 := F.h9
  have h3 := tkn78 R F.m3 (by omega) hx
  have h2 := tkn78 R F.m2 (by omega) h3
  obtain ⟨h, hs⟩ := F.src2 h2
  exact ⟨h, (hs.step F.m2 (by omega) h2).step F.m3 (by omega) h3⟩

/-! ## Slot 0 -/

/-- Slot 0 at the node of the settler `o`, whose record is `m` after the arrival of the tokens. -/
structure Nod (R : PhaseRun tkRule w k) (t : ℕ) (o : Fin k) (m : St) : Prop where
  own : owner0 (w.G.degree (R.pos t o)) (al R t o) = some (R.lab o, m)
  uq : ∀ a, R.pos t a = R.pos t o → Se R t a → a = o
  ow : Own R t (R.pos t o) o m
  new : rc R (t + 1) o = { endpass (w.G.degree (R.pos t o))
      (levelup (mate0 (al R t o) (R.lab o, m)) m) with
    role := 2, clk := t + 1, away := false, tk := false }
  oth : ∀ a, R.pos t a = R.pos t o → a ≠ o → (rc R t a).role ≤ 1 ∧
    rc R (t + 1) a = { tick (rc R t a) with
      role := 1, tk := false
      lvl := if (mate0 (al R t o) (R.lab o, m)).map Prod.fst = some (R.lab a) then 0
        else lev0 (al R t o) (ag R t a) }

/-- Every node with agents has its settler. -/
theorem exists_nod {R : PhaseRun tkRule w k}
    {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0) (i : Fin k) :
    ∃ o m, R.pos t o = R.pos t i ∧ Nod R t o m := by
  obtain ⟨o, m, h1, h2, h3, h4, h5, h6⟩ := slot0_node R hM h9 i
  rw [← al_congr R h2] at h1 h5 h6
  rw [← h2] at h1 h3 h4 h5 h6
  exact ⟨o, m, h2, h1, h3, h4, h5, h6⟩

/-- A settler after slot 0 is the settler of its node. -/
theorem nod_se {R : PhaseRun tkRule w k}
    {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0) {i : Fin k} (hi : Se R (t + 1) i) :
    ∃ m, Nod R t i m := by
  obtain ⟨o, m, h, hN⟩ := exists_nod hM h9 i
  by_cases hio : i = o
  · rw [hio]; exact ⟨m, hN⟩
  · have := (hN.oth i h.symm hio).2
    unfold Se at hi
    rw [this] at hi; simp at hi

/-- Nobody moves in slot 0. -/
theorem pos0 {R : PhaseRun tkRule w k}
    {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0) (a : Fin k) :
    R.pos (t + 1) a = R.pos t a := by
  refine (step_stay R (m := slot0 (w.G.degree (R.pos t a)) (ag R t a) (al R t a))
    (by have := hM.role a; omega) ?_).2
  have : (ag R t a).2.clk % 9 = 0 := by show (rc R t a).clk % 9 = 0; rw [hM.clk]; exact h9
  simp [co, core, this]

/-- The end of a pass keeps the level. -/
theorem endpass_gl (deg : ℕ) (q : St) : (endpass deg q).gl = q.gl := by
  unfold endpass
  split
  · split <;> rfl
  · rfl

/-- The new record against `m`. -/
theorem Nod.res {R : PhaseRun tkRule w k}
    {t : ℕ} {o : Fin k} {m : St} (N : Nod R t o m) :
    (rc R (t + 1) o).head = m.head ∧ (rc R (t + 1) o).gb = m.gb ∧ m.gl ≤ (rc R (t + 1) o).gl ∧
      (m.head = false → (rc R (t + 1) o).gl = m.gl) := by
  obtain ⟨-, -, -, r4, r5, r6, r7, -⟩ :=
    resolve_spec (z := mate0 (al R t o) (R.lab o, m)) (fun h => mate0_head h)
      N.ow.dn N.ow.frz N.ow.xp N.ow.pass N.ow.bd
  rw [N.new]
  exact ⟨r4, r5, r6, r7⟩

/-- Without a rise no zombie of the level of the token is there. -/
theorem Nod.mate {R : PhaseRun tkRule w k}
    {t : ℕ} {o : Fin k} {m : St} (N : Nod R t o m)
    (h : (rc R (t + 1) o).gl = m.gl) : mate0 (al R t o) (R.lab o, m) = none := by
  cases hm : mate0 (al R t o) (R.lab o, m) with
  | none => rfl
  | some z =>
    have h' := N.new
    rw [hm] at h'
    rw [h'] at h
    have h : (endpass (w.G.degree (R.pos t o)) (levelup (some z) m)).gl = m.gl := h
    rw [endpass_gl] at h
    exact absurd h (Nat.succ_ne_self _)

/-- A rise in slot 0 needs a zombie at the node. -/
theorem Nod.rise {R : PhaseRun tkRule w k}
    {t : ℕ} {o : Fin k} {m : St} (N : Nod R t o m)
    (h : (rc R (t + 1) o).gl ≠ m.gl) :
    ∃ z, (rc R t z).role ≤ 1 ∧ R.pos t z = R.pos t o := by
  cases hm : mate0 (al R t o) (R.lab o, m) with
  | none =>
    have h' := N.new
    rw [hm] at h'
    rw [h'] at h
    exact absurd (endpass_gl _ _) h
  | some z =>
    unfold mate0 at hm
    split at hm
    · have hz := List.mem_filter.mp (pick_mem hm)
      obtain ⟨x, hx, rfl⟩ := (mem_al R).mp hz.1
      have h2 := hz.2
      simp only [Bool.and_eq_true] at h2
      exact ⟨x, (isZ_ag R).mp h2.1.1, hx⟩
    · simp at hm

/-- The level of a zombie after slot 0, when the token does not rise. -/
theorem Nod.lvl_eq {R : PhaseRun tkRule w k}
    {t : ℕ} {o a : Fin k} {m : St} (N : Nod R t o m)
    (h : (rc R (t + 1) o).gl = m.gl) (hp : R.pos t a = R.pos t o) (hne : a ≠ o) :
    (rc R (t + 1) a).lvl = lev0 (al R t o) (ag R t a) := by
  rw [(N.oth a hp hne).2, N.mate h]
  show (if Option.map Prod.fst (none : Option Ag) = some (R.lab a) then 0
    else lev0 (al R t o) (ag R t a)) = _
  simp

/-- A zombie keeps at least its level in slot 0, when the token does not rise. -/
theorem Nod.lvl_ge {R : PhaseRun tkRule w k}
    {t : ℕ} {o a : Fin k} {m : St} (N : Nod R t o m)
    (h : (rc R (t + 1) o).gl = m.gl) (hp : R.pos t a = R.pos t o) (hne : a ≠ o)
    (hr : (rc R t a).role = 1) : (rc R t a).lvl ≤ (rc R (t + 1) a).lvl := by
  have he : el (ag R t a) = (rc R t a).lvl := by
    unfold el
    exact ite_eq_right (by show ¬ (rc R t a).role = 0; omega)
  rw [N.lvl_eq h hp hne, ← he]
  unfold lev0
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- The surviving carrier brings the label of the node. -/
theorem winner_gb {R : PhaseRun tkRule w k}
    {t deg : ℕ} {o a : Fin k} {m : St}
    (h : owner0 deg (al R t o) = some (R.lab o, m)) (hw : winner0 (al R t o) (ag R t a) = true) :
    m.head = true ∧ m.gb = (rc R t a).tb := by
  unfold winner0 at hw
  unfold owner0 at h
  rcases best0_spec R t o with ⟨hb, -⟩ | ⟨b, hb, -⟩
  · rw [hb] at hw; simp at hw
  · rw [hb] at hw h
    dsimp only at hw
    rw [Bool.and_eq_true, beq_iff_eq] at hw
    obtain rfl := ag_inj R hw.2
    have ha := hw.1
    unfold alive0 at ha
    cases hps : psi (al R t o) with
    | some s =>
      rw [hps] at h ha
      dsimp only at h ha
      have hm := congrArg Prod.snd (Option.some.inj h)
      dsimp only at hm
      rcases receive_spec deg s.2 (ag R t a).2.tl (ag R t a).2.tb (ag R t a).2.tf (ag R t a).2.tp
        (ag R t a).2.entry with ⟨-, h2⟩ | ⟨h1, h2, -⟩
      · rw [glt_iff.mpr h2] at ha; simp at ha
      · rw [hm] at h1 h2; exact ⟨h1, h2⟩
    | none =>
      rw [hps] at h
      dsimp only at h
      split at h
      · simp at h
      · have hm := congrArg Prod.snd (Option.some.inj h)
        dsimp only at hm
        rw [← hm]; exact ⟨rfl, rfl⟩

/-- The carrier of a token that dies in slot 0 takes its level. -/
theorem Nod.dead {R : PhaseRun tkRule w k}
    {t : ℕ} {o a : Fin k} {m : St} (N : Nod R t o m)
    (h : (rc R (t + 1) o).gl = m.gl) (hp : R.pos t a = R.pos t o) (hne : a ≠ o)
    (hc : Cy R t a) : (rc R t a).tl ≤ (rc R (t + 1) a).lvl ∨
      (m.head = true ∧ m.gb = (rc R t a).tb) := by
  cases hw : winner0 (al R t o) (ag R t a) with
  | true => exact Or.inr (winner_gb N.own hw)
  | false =>
    left
    rw [N.lvl_eq h hp hne]
    unfold lev0
    rw [ite_eq_left ⟨hc.2, hw⟩]
    exact le_max_right _ _

/-- A token that does not rise in slot 0 has no zombie of its level. -/
theorem Nod.ne {R : PhaseRun tkRule w k}
    {t : ℕ} {o a : Fin k} {m : St} (N : Nod R t o m) (hh : m.head = true)
    (h : (rc R (t + 1) o).gl = m.gl) (hp : R.pos t a = R.pos t o) (hne : a ≠ o) :
    (rc R (t + 1) a).lvl ≠ m.gl := by
  intro hl
  rw [N.lvl_eq h hp hne] at hl
  have hm := N.mate h
  unfold mate0 at hm
  rw [ite_eq_left (show (R.lab o, m).2.head = true from hh)] at hm
  have : ag R t a ∈ (al R t o).filter fun a => isZ a && a.1 != (R.lab o, m).1 &&
      lev0 (al R t o) a == (R.lab o, m).2.gl := by
    refine List.mem_filter.mpr ⟨(mem_al R).mpr ⟨a, hp, rfl⟩, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨(isZ_ag R).mpr (N.oth a hp hne).1, fun h' => hne (R.hlab h')⟩, hl⟩
  rw [pick_none hm] at this
  simp at this

/-- The token of a node after the arrivals: the old one, or a carried one; or nobody was there. -/
theorem own_head {R : PhaseRun tkRule w k}
    {t deg : ℕ} {o : Fin k} {m : St} (hM : Mid R t True)
    (h : owner0 deg (al R t o) = some (R.lab o, m)) (hh : m.head = true) :
    (Se R t o ∧ m = rc R t o) ∨
    (∃ b, Cy R t b ∧ R.pos t b = R.pos t o ∧ m.gb = (rc R t b).tb ∧ (rc R t b).tl ≤ m.gl) ∨
    (¬ Se R t o ∧ ∀ b, Cy R t b → R.pos t b ≠ R.pos t o) := by
  unfold owner0 at h
  cases hps : psi (al R t o) with
  | some s =>
    obtain ⟨j, hj, rfl, hho⟩ := psi_some R hps
    rw [hps] at h
    rcases best0_spec R t o with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, hbm⟩
    · rw [hb0] at h
      have h := Option.some.inj h
      obtain rfl : j = o := R.hlab (congrArg Prod.fst h)
      exact Or.inl ⟨hho.1, (congrArg Prod.snd h).symm⟩
    · rw [hb0] at h
      have h := Option.some.inj h
      obtain rfl : j = o := R.hlab (congrArg Prod.fst h)
      have hm : receive deg (rc R t j) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry = m := congrArg Prod.snd h
      have hsp := receive_spec deg (rc R t j) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry
      rw [hm] at hsp
      rcases hsp with ⟨h1, -⟩ | ⟨-, h2, h3, -⟩
      · exact Or.inl ⟨hho.1, h1⟩
      · exact Or.inr (Or.inl ⟨b, ⟨hbr, hbt⟩, hbp, h2, lex_fst h3⟩)
  | none =>
    rw [hps] at h
    dsimp only at h
    split at h
    · simp at h
    · have hm := congrArg Prod.snd (Option.some.inj h)
      dsimp only at hm
      rcases best0_spec R t o with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, hbm⟩
      · refine Or.inr (Or.inr ⟨fun hs => psi_none R hps rfl ⟨hs, hM.away trivial o hs⟩,
          fun b hb hbp => ?_⟩)
        have := hb.2
        rw [hno b hbp hb.1] at this; simp at this
      · rw [hb0] at hm
        subst hm
        exact Or.inr (Or.inl ⟨b, ⟨hbr, hbt⟩, hbp, rfl, le_rfl⟩)

/-- The group of the node after the arrivals has at least the level of every zombie's place. -/
theorem Fr.loc_le {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {o a : Fin k} {m : St} {L : ℕ} (N : Nod R (B + 1 + 1 + 1 + 1) o m)
    (hl : Loc R (B + 1 + 1 + 1 + 1) L a)
    (hp : R.pos (B + 1 + 1 + 1 + 1) a = R.pos (B + 1 + 1 + 1 + 1) o) : L ≤ m.gl := by
  obtain ⟨r, hr⟩ := F.c4
  rcases hl with ⟨s, hs, hsp, h⟩ | ⟨z, hz, hzp, h⟩
  · obtain rfl := N.uq s (hsp.trans hp) hs
    rcases N.ow.old with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h.trans (lex_fst h1)
    · unfold Se at hs; omega
  · have h1 := ((owner0_more R o hr.gr N.own).2.1 z (hzp.trans hp) hz).1
    rw [tg_zo R hz.1] at h1
    exact h.trans (lex_fst h1)

/-- **The token after the unit** and its origin: a zombie carried it, or the settler `h'` had it
before slot 0. -/
theorem Fr.tok {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {h' : Fin k} (hh : Hd R (B + 1 + 1 + 1 + 1 + 1) h') :
    ∃ h m, Hd R B h ∧ Nod R (B + 1 + 1 + 1 + 1) h' m ∧ m.head = true ∧
      m.gb = (rc R B h).gb ∧ (rc R B h).gl ≤ m.gl ∧
      ((∃ x, Zo R B x ∧ R.pos B x = R.pos B h ∧ ∃ p fw, tgt (rc R B h) = some (p, fw) ∧
          Lead w (R.pos B h) p (R.pos (B + 1 + 1 + 1 + 1) h')) ∨
        (Se R B h' ∧ m = rc R (B + 1 + 1 + 1 + 1) h' ∧ Src R B (B + 1 + 1 + 1 + 1) h h')) := by
  have h9 := F.h9
  obtain ⟨m, N⟩ := nod_se F.m4 (by omega) hh.1
  have hm : m.head = true := N.res.1.symm.trans hh.2
  rcases own_head F.m4 N.own hm with ⟨hs, e⟩ | ⟨b, hb, hbp, hgb, hgl⟩ | ⟨hs, hno⟩
  · have hs0 : Se R B h' := by unfold Se at hs ⊢; rwa [F.r4] at hs
    obtain ⟨h, hsrc⟩ := F.src4 (x := h') (Or.inl ⟨hs, by rw [← e]; exact hm⟩)
    refine ⟨h, m, hsrc.1, N, hm, ?_, ?_, Or.inr ⟨hs0, e, hsrc⟩⟩
    · rw [e]
      obtain ⟨-, ⟨h1, -⟩ | ⟨rfl, h1, -⟩ | ⟨-, -, p, fw, -, -, ⟨-, h1, -⟩ | ⟨-, -, -, h1, -⟩⟩⟩ :=
        hsrc
      · unfold Zo at h1; unfold Se at hs0; omega
      · exact h1.gb
      · exact h1
      · exact h1
    · rw [e]
      obtain ⟨-, ⟨h1, -⟩ | ⟨rfl, h1, -⟩ | ⟨-, -, p, fw, -, -, ⟨h1, -⟩ | ⟨-, -, -, -, h1⟩⟩⟩ := hsrc
      · unfold Zo at h1; unfold Se at hs0; omega
      · exact h1.gl.ge
      · exact h1.ge
      · omega
  · have hb0 : (rc R B b).role ≤ 1 := by rw [← F.r4]; exact hb.1
    obtain ⟨h, hd, h1⟩ := F.src4 (x := b) (Or.inr hb)
    rcases h1 with ⟨h1, h2, h3, h4, p, fw, h5, h6⟩ | ⟨rfl, -⟩ | ⟨h1, -⟩
    · exact ⟨h, m, hd, N, hm, hgb.trans h4, h3 ▸ hgl, Or.inl ⟨b, h1, h2, p, fw, h5, hbp ▸ h6⟩⟩
    · have := hd.1; unfold Se at this; omega
    · unfold Se at h1; omega
  · obtain ⟨r, hr⟩ := F.c4
    rcases (hr.zo h' hs).2 with ⟨j, hj, hjp, -⟩ | ⟨z, hz, hzp, -⟩
    · exact absurd (N.uq j hjp hj ▸ hj) hs
    · exact absurd hzp (hno z hz)

/-- A label has one token. -/
theorem Fr.uq {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {i j : Fin k} (hi : Hd R B i) (hj : Hd R B j)
    (h : (rc R B i).gb = (rc R B j).gb) : i = j := by
  refine F.inv.tok.uniq i j (Or.inl hi) (Or.inl hj) ?_
  rw [tg_se R hi.1, tg_se R hj.1]; exact h

/-- A zombie after the unit was a zombie. -/
theorem Fr.zo {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a : Fin k} (ha : Zo R (B + 1 + 1 + 1 + 1 + 1) a) : Zo R B a := by
  have h9 := F.h9
  rcases F.inv.rest.role a with h | h
  · obtain ⟨o, m, hp, N⟩ := exists_nod F.m4 (by omega) a
    have hs : Se R (B + 1 + 1 + 1 + 1) a := by unfold Se; rw [F.r4]; exact h
    have := N.uq a hp.symm hs
    unfold Zo at ha
    rw [this, N.new] at ha; simp at ha
  · exact h

/-! ## The five statements, from slot 5 on -/

/-- `token_step` from slot 5 on. -/
theorem Fr.token_step {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {h' : Fin k} (hh : Hd R (B + 1 + 1 + 1 + 1 + 1) h') :
    ∃ h, Hd R B h ∧ (rc R B h).gb = (rc R (B + 1 + 1 + 1 + 1 + 1) h').gb ∧
      (rc R B h).gl ≤ (rc R (B + 1 + 1 + 1 + 1 + 1) h').gl ∧
      ((rc R B h).gl < (rc R (B + 1 + 1 + 1 + 1 + 1) h').gl →
        (∃ a j, Zo R B a ∧ Se R B j ∧ R.pos B j = R.pos B a ∧
          (rc R B j).gl ≤ (rc R B h).gl) ∨
        ∃ p fw j, tgt (rc R B h) = some (p, fw) ∧ Nb R B h p j ∧
          Hd R B j ∧ (rc R B j).gl = (rc R B h).gl ∧ gp R B j < gp R B h) := by
  obtain ⟨h, m, hd, N, hm, hgb, hgl, hc⟩ := F.tok hh
  obtain ⟨-, r2, r3, -⟩ := N.res
  refine ⟨h, hd, by rw [r2, hgb], hgl.trans r3, fun hlt => ?_⟩
  rcases hc with ⟨x, hx, hxp, -⟩ | ⟨hs, e, -, hc⟩
  · exact Or.inl ⟨x, h, hx, hd.1, hxp.symm, le_rfl⟩
  have key : m.gl = (rc R B h).gl → ∃ a j, Zo R B a ∧ Se R B j ∧ R.pos B j = R.pos B a ∧
      (rc R B j).gl ≤ (rc R B h).gl := by
    intro he
    obtain ⟨z, hz, hzp⟩ := N.rise (by omega)
    have hz0 : Zo R B z := by
      rw [F.r4] at hz
      rcases F.inv.rest.role z with h | h
      · unfold Se at h; omega
      · exact h
    obtain ⟨j, hj, hjp⟩ := F.inv.rest.host z
    exact ⟨z, j, hz0, hj, hjp, he ▸ F.loc_le N (F.loc hz0 hj hjp) hzp⟩
  rcases hc with ⟨h1, -⟩ | ⟨rfl, h1, -⟩ | ⟨-, -, p, fw, h1, h2, ⟨h3, -⟩ | ⟨h3, h4, h5, -⟩⟩
  · unfold Zo at h1; unfold Se at hs; omega
  · exact Or.inl (key (by rw [e]; exact h1.gl))
  · exact Or.inl (key (by rw [e]; exact h3))
  · exact Or.inr ⟨p, fw, h', h1, lead_nb R hs h2, h3, h4, h5⟩

/-- A token that keeps its group: its origin, and no rise in slot 0. -/
theorem Fr.same {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {h h' : Fin k} (hh : Hd R B h)
    (hh' : Hd R (B + 1 + 1 + 1 + 1 + 1) h')
    (hg : gp R (B + 1 + 1 + 1 + 1 + 1) h' = gp R B h) :
    ∃ m, Nod R (B + 1 + 1 + 1 + 1) h' m ∧ m.head = true ∧ m.gb = (rc R B h).gb ∧
      m.gl = (rc R B h).gl ∧ (rc R (B + 1 + 1 + 1 + 1 + 1) h').gl = m.gl ∧
      ((∃ x, Zo R B x ∧ R.pos B x = R.pos B h ∧ ∃ p fw, tgt (rc R B h) = some (p, fw) ∧
          Lead w (R.pos B h) p (R.pos (B + 1 + 1 + 1 + 1) h')) ∨
        (Se R B h' ∧ m = rc R (B + 1 + 1 + 1 + 1) h' ∧ Src R B (B + 1 + 1 + 1 + 1) h h')) := by
  have g1 : (rc R (B + 1 + 1 + 1 + 1 + 1) h').gl = (rc R B h).gl :=
    congrArg (fun q => (ofLex q).1) hg
  have g2 : (rc R (B + 1 + 1 + 1 + 1 + 1) h').gb = (rc R B h).gb :=
    congrArg (fun q => (ofLex q).2) hg
  obtain ⟨h1, m, hd, N, hm, hgb, hgl, hc⟩ := F.tok hh'
  obtain ⟨-, r2, r3, -⟩ := N.res
  obtain rfl := F.uq hd hh (by rw [← hgb, ← r2, g2])
  exact ⟨m, N, hm, hgb, by omega, by omega, hc⟩

/-- `token_move` from slot 5 on. -/
theorem Fr.token_move {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {h h' : Fin k} (hh : Hd R B h)
    (hh' : Hd R (B + 1 + 1 + 1 + 1 + 1) h')
    (hg : gp R (B + 1 + 1 + 1 + 1 + 1) h' = gp R B h) :
    (tgt (rc R B h) = none → h' = h) ∧
    (∀ fw, tgt (rc R B h) = some (0, fw) →
      h' = h ∧ (rc R (B + 1 + 1 + 1 + 1 + 1) h).pass = (rc R B h).pass + 1) ∧
    ∀ p fw, p ≠ 0 → tgt (rc R B h) = some (p, fw) →
      (h' = h ∧ Lone R B h ∧ tgt (rc R (B + 1 + 1 + 1 + 1 + 1) h) = some (p, fw) ∧
        (rc R (B + 1 + 1 + 1 + 1 + 1) h).pass = (rc R B h).pass) ∨
      (h' ≠ h ∧ Lead w (R.pos B h) p (R.pos (B + 1 + 1 + 1 + 1 + 1) h')) := by
  have h9 := F.h9
  obtain ⟨m, N, hm, -, hgl, hgl', hc⟩ := F.same hh hh' hg
  have p0 := pos0 F.m4 (by omega)
  have hP : ∀ i, Se R B i → R.pos (B + 1 + 1 + 1 + 1) i = R.pos B i := by
    intro i hi
    obtain ⟨a, b, -⟩ := F.mo i hi
    obtain ⟨a', b', -⟩ := (run_slot78 R F.m2 (by omega)).2 i a
    obtain ⟨-, b'', -⟩ := (run_slot78 R F.m3 (by omega)).2 i a'
    rw [b'', b', b]
  have hc : (∃ p fw, tgt (rc R B h) = some (p, fw) ∧
        Lead w (R.pos B h) p (R.pos (B + 1 + 1 + 1 + 1) h')) ∨
      (h' = h ∧ Keep (rc R B h) m ∧
        ∀ p fw, tgt (rc R B h) = some (p, fw) → p ≠ 0 → Lone R B h) := by
    rcases hc with ⟨x, -, -, h1⟩ | ⟨hs, e, -, ⟨h1, -⟩ | ⟨rfl, h1, h2⟩ | ⟨-, -, p, fw, h1, h2, -⟩⟩
    · exact Or.inl h1
    · unfold Zo at h1; unfold Se at hs; omega
    · exact Or.inr ⟨rfl, e ▸ h1, h2⟩
    · exact Or.inl ⟨p, fw, h1, by rw [hP h' hs]; exact h2⟩
  rcases hc with ⟨p, fw, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have hne : h' ≠ h := by
      rintro rfl
      rw [hP h' hh.1] at h2
      exact lead_ne h2 rfl
    refine ⟨fun h => ?_, fun fw' h => ?_, fun p' fw' _ h => Or.inr ⟨hne, ?_⟩⟩
    · rw [h1] at h; simp at h
    · rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact absurd h.1 h2.1
    · rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, p0]; exact h2
  · have hn := N.new
    rw [N.mate hgl'] at hn
    have ht := h1.next_move
    refine ⟨fun _ => rfl, fun fw h => ⟨rfl, ?_⟩, fun p fw hp h => Or.inl ⟨rfl, h2 p fw h hp, ?_⟩⟩
    · have hp2 := F.ps h' hh
      have : endpass (w.G.degree (R.pos (B + 1 + 1 + 1 + 1) h')) (levelup none m) =
          { m with
            pass := m.pass + 1
            cur := nextKid (w.G.degree (R.pos (B + 1 + 1 + 1 + 1) h')) m.kids 0 } := by
        show endpass _ m = _
        unfold endpass
        rw [ite_eq_left ⟨hm, by rw [ht, h]; rfl⟩, ite_eq_left (by rw [h1.pass]; omega)]
      rw [hn, this]
      show m.pass + 1 = _
      rw [h1.pass]
    · have : endpass (w.G.degree (R.pos (B + 1 + 1 + 1 + 1) h')) (levelup none m) = m := by
        show endpass _ m = _
        unfold endpass
        rw [ite_eq_right]
        rintro ⟨-, h'⟩
        rw [ht, h] at h'
        exact hp (Option.some.inj h')
      rw [hn, this]
      exact ⟨ht.trans h, h1.pass⟩

/-- `fill` from slot 5 on. -/
theorem Fr.fill {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {i : Fin k} (hi : Zo R B i) (hi' : Se R (B + 1 + 1 + 1 + 1 + 1) i) :
    ∃ h, Hd R B h ∧ ¬ Lone R B h ∧ gp R B h ≤ gp R (B + 1 + 1 + 1 + 1 + 1) i ∧
      (rc R B h).gb = (rc R (B + 1 + 1 + 1 + 1 + 1) i).gb := by
  have h9 := F.h9
  unfold Zo at hi
  have hh : Hd R (B + 1 + 1 + 1 + 1 + 1) i := by
    obtain ⟨m, N⟩ := nod_se F.m4 (by omega) hi'
    refine ⟨hi', N.res.1.trans ?_⟩
    rcases N.ow.old with ⟨h, -⟩ | ⟨-, h⟩
    · unfold Se at h; rw [F.r4] at h; omega
    · exact h
  obtain ⟨h, m, hd, N, hm, hgb, hgl, ⟨x, hx, hxp, -⟩ | ⟨hs, -⟩⟩ := F.tok hh
  · obtain ⟨-, r2, r3, -⟩ := N.res
    refine ⟨h, hd, fun hl => hl x hx hxp, ?_, by rw [r2, hgb]⟩
    unfold gp
    rw [r2, hgb]
    rcases Nat.eq_or_lt_of_le (hgl.trans r3) with h | h
    · rw [h]
    · exact Prod.Lex.le_iff.mpr (Or.inl h)
  · unfold Se at hs; omega

/-- Zombies of a node without a token are together before slot 0, with levels that are not
smaller. -/
theorem Fr.idle4 {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a b j : Fin k} (hj : Se R B j) (hh : (rc R B j).head = false)
    (ha : Zo R B a) (hb : Zo R B b) (hpa : R.pos B a = R.pos B j) (hpb : R.pos B b = R.pos B j) :
    R.pos (B + 1 + 1 + 1 + 1) b = R.pos (B + 1 + 1 + 1 + 1) a ∧
      (rc R B b).lvl ≤ (rc R (B + 1 + 1 + 1 + 1) b).lvl := by
  have h9 := F.h9
  obtain ⟨h, -⟩ := F.idle hj hh
  obtain ⟨-, a2⟩ := h a ha hpa
  obtain ⟨b1, b2⟩ := h b hb hpb
  refine ⟨F.tog hb ha (b2.trans a2.symm), ?_⟩
  have hb' := hb
  unfold Zo at hb'
  have r2 := F.r2 b; have r3 := F.r3 b
  have h1 := lvl78_mono R F.m2 (by omega) (a := b) (by omega)
  have h2 := lvl78_mono R F.m3 (by omega) (a := b) (by omega)
  have h0 : (rc R (B + 1 + 1) b).lvl = (rc R B b).lvl := by rw [b1]; rfl
  omega

/-- `lone_stay` from slot 5 on. -/
theorem Fr.lone_stay {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {h h' : Fin k} (hh : Hd R B h) (hl : Lone R B h)
    (hh' : Hd R (B + 1 + 1 + 1 + 1 + 1) h')
    (hg : gp R (B + 1 + 1 + 1 + 1 + 1) h' = gp R B h)
    (hl' : ¬ Lone R (B + 1 + 1 + 1 + 1 + 1) h') :
    ∃ a j, Zo R B a ∧ Se R B j ∧ R.pos B j = R.pos B a ∧ (rc R B j).gl ≤ (rc R B h).gl ∧
      ((rc R B j).gl = (rc R B h).gl → (rc R B j).head = false ∧ Light R B j) := by
  have h9 := F.h9
  have p0 := pos0 F.m4 (by omega)
  obtain ⟨m, N, hm, hgb, hgl, hgl', hc⟩ := F.same hh hh' hg
  rcases hc with ⟨x, hx, hxp, -⟩ | ⟨hs, e, -, hc⟩
  · exact absurd hxp (hl x hx)
  unfold Lone at hl'
  push Not at hl'
  obtain ⟨a, ha', hap⟩ := hl'
  rw [p0, p0] at hap
  have ha := F.zo ha'
  obtain ⟨j, hj, hjp⟩ := F.inv.rest.host a
  refine ⟨a, j, ha, hj, hjp, hgl ▸ F.loc_le N (F.loc ha hj hjp) hap, fun hL => ?_⟩
  -- a zombie at the node of the token is light
  have light : ∀ z, Zo R B z → R.pos (B + 1 + 1 + 1 + 1) z = R.pos (B + 1 + 1 + 1 + 1) h' →
      (rc R (B + 1 + 1 + 1 + 1 + 1) z).lvl < (rc R B j).gl := by
    intro z hz hzp
    have hne : z ≠ h' := by rintro rfl; unfold Zo at hz; unfold Se at hs; omega
    have h1 := N.ne hm hgl' hzp hne
    have h2 := F.lv z h' (by unfold Zo; rw [(N.oth z hzp hne).2]) hh'.1 (by rw [p0, p0, hzp])
    omega
  have hjh : j ≠ h := by rintro rfl; exact hl a ha hjp.symm
  have hd : (rc R B j).head = false := by
    by_contra hd
    have hd : Hd R B j := ⟨hj, by simpa using hd⟩
    rcases F.withTok hd ha hjp.symm with ⟨h1, h2, h3⟩ | ⟨c, hc0, -, h1, h2, h3, h4⟩
    · obtain ⟨h5, h6⟩ := F.stayHd ha h2 h3
      obtain rfl := N.uq j (h6.trans hap) h5.1
      rcases hc with ⟨h7, -⟩ | ⟨h7, -⟩ | ⟨-, -, p, fw, -, -, ⟨-, -, h7⟩ | ⟨-, -, -, -, h7⟩⟩
      · unfold Zo at h7; unfold Se at hs; omega
      · exact hjh h7
      · exact h7 h1 hL
      · rw [← e] at h7; omega
    · obtain ⟨h5, h6, h7, h8⟩ := F.stayCy ha h1 h2
      have hcp := h6.trans hap
      have hne : c ≠ h' := by rintro rfl; unfold Zo at hc0; unfold Se at hs; omega
      have hlt := light c hc0 hcp
      rcases N.dead hgl' hcp hne h5 with h | ⟨-, h⟩
      · omega
      · exact hjh (F.uq hd hh (by rw [← hgb, h, h8, h4]))
  refine ⟨hd, fun b hb hbp => ?_⟩
  obtain ⟨h1, h2⟩ := F.idle4 hj hd ha hb hjp.symm hbp
  have hbq := h1.trans hap
  have hne : b ≠ h' := by rintro rfl; unfold Zo at hb; unfold Se at hs; omega
  have h3 := N.lvl_ge hgl' hbq hne (by rw [F.r4]; exact hb)
  have h4 := light b hb hbq
  omega

/-- `zombie_step` from slot 5 on. -/
theorem Fr.zombie_step {R : PhaseRun tkRule w k} {B : ℕ}
    (F : Fr R B) {a : Fin k} (ha' : Zo R (B + 1 + 1 + 1 + 1 + 1) a) :
    Zo R B a ∧ ∀ j j', Se R B j → R.pos B j = R.pos B a → Se R (B + 1 + 1 + 1 + 1 + 1) j' →
      R.pos (B + 1 + 1 + 1 + 1 + 1) j' = R.pos (B + 1 + 1 + 1 + 1 + 1) a →
      (rc R B j).gl ≤ (rc R (B + 1 + 1 + 1 + 1 + 1) j').gl ∧
      ((rc R B j).gl = (rc R (B + 1 + 1 + 1 + 1 + 1) j').gl → Heavy R B (rc R B j).gl →
        (rc R (B + 1 + 1 + 1 + 1 + 1) j').head = false →
        Light R (B + 1 + 1 + 1 + 1 + 1) j' →
        (rc R B j).head = false ∧ Weak R B j) := by
  have h9 := F.h9
  have p0 := pos0 F.m4 (by omega)
  have ha := F.zo ha'
  refine ⟨ha, fun j j' hj hjp hj' hjp' => ?_⟩
  rw [p0, p0] at hjp'
  obtain ⟨m, N⟩ := nod_se F.m4 (by omega) hj'
  obtain ⟨r1, -, r3, r4⟩ := N.res
  refine ⟨(F.loc_le N (F.loc ha hj hjp) hjp'.symm).trans r3, fun hL hv hh hlt => ?_⟩
  have hm : m.head = false := r1.symm.trans hh
  have hgl := r4 hm
  obtain ⟨r, hr⟩ := F.c4
  obtain ⟨hs4, e⟩ := (owner0_more R j' hr.gr N.own).1 hm
  have hs : (rc R B j').role = 2 := by rw [← F.r4]; exact hs4
  have light : ∀ z, Zo R B z → R.pos (B + 1 + 1 + 1 + 1) z = R.pos (B + 1 + 1 + 1 + 1) j' →
      z ≠ j' ∧ (rc R (B + 1 + 1 + 1 + 1 + 1) z).lvl < (rc R B j).gl := by
    intro z hz hzp
    have hne : z ≠ j' := by rintro rfl; unfold Zo at hz; omega
    refine ⟨hne, ?_⟩
    rw [hL]
    exact hlt z (by unfold Zo; rw [(N.oth z hzp hne).2]) (by rw [p0, p0, hzp])
  -- no carried token arrives at the node
  have noCy : ∀ c, Cy R (B + 1 + 1 + 1 + 1) c →
      R.pos (B + 1 + 1 + 1 + 1) c ≠ R.pos (B + 1 + 1 + 1 + 1) j' := by
    intro c hc hcp
    have hc0 : (rc R B c).role ≤ 1 := by rw [← F.r4]; exact hc.1
    obtain ⟨h, hd, ⟨h1, h2, h3, -⟩ | ⟨rfl, -⟩ | ⟨h1, -⟩⟩ := F.src4 (x := c) (Or.inr hc)
    · obtain ⟨hne, h4⟩ := light c h1 hcp
      have h5 := hv h hd fun hl => hl c h1 h2
      rcases N.dead hgl hcp hne hc with h | ⟨h, -⟩
      · omega
      · rw [hm] at h; simp at h
    · have := hd.1; unfold Se at this; omega
    · unfold Se at h1; omega
  have noHd : Hd R (B + 1 + 1 + 1 + 1) j →
      R.pos (B + 1 + 1 + 1 + 1) j ≠ R.pos (B + 1 + 1 + 1 + 1) j' := by
    intro h1 h2
    have := N.uq j h2 h1.1
    have h3 := h1.2
    rw [this, ← e, hm] at h3; simp at h3
  have hd : (rc R B j).head = false := by
    by_contra hd
    rcases F.withTok ⟨hj, by simpa using hd⟩ ha hjp.symm with ⟨-, h2, h3⟩ | ⟨c, -, -, h1, h2, -⟩
    · obtain ⟨h5, h6⟩ := F.stayHd ha h2 h3
      exact noHd h5 (h6.trans hjp'.symm)
    · obtain ⟨h5, h6, -⟩ := F.stayCy ha h1 h2
      exact noCy c h5 (h6.trans hjp'.symm)
  refine ⟨hd, ?_, fun b hb hbp => ?_⟩
  · by_contra hgr
    obtain ⟨h1, h2⟩ := F.idle hj hd
    obtain ⟨-, a2⟩ := h1 a ha hjp.symm
    have j2 := (F.mo j hj).2.1
    have hpj : R.pos (B + 1 + 1) j = R.pos (B + 1 + 1) a := by rw [j2, a2]
    rcases h2 with h2 | h2
    · have hho : Ho R (B + 1 + 1) j :=
        ⟨(F.mo j hj).1, by rw [h2]; exact (F.inv.rest.calm j).2.2.1⟩
      have hg2 : (rc R (B + 1 + 1) j).grave = (rc R B j).grave := by rw [h2]; rfl
      obtain ⟨y, hy, hyp, hyl⟩ := grave78 R F.m2 (by omega) hho (by rw [h2]; exact hd) (a := a)
        (by rw [F.r2]; exact le_of_eq ha) hpj.symm (fun z hz hzp => by
          obtain ⟨h5, h6, -⟩ := F.stayCy ha hz (hzp.trans hpj)
          exact noCy z h5 (h6.trans hjp'.symm))
      have hy0 : Zo R B y := by
        rw [F.r2] at hy
        rcases F.inv.rest.role y with h | h
        · unfold Se at h; omega
        · exact h
      have hyq := (F.tog hy0 ha (hyp.trans hpj)).trans hjp'.symm
      obtain ⟨hne, h4⟩ := light y hy0 hyq
      have h5 := N.lvl_ge hgl hyq hne (by rw [F.r4]; exact hy0)
      have h6 := lvl78_mono R F.m3 (by omega) (a := y) (by rw [F.r3]; exact le_of_eq hy0)
      omega
    · obtain ⟨h5, h6⟩ := F.stayHd ha h2 hpj
      exact noHd h5 (h6.trans hjp'.symm)
  · obtain ⟨h1, h2⟩ := F.idle4 hj hd ha hb hjp.symm hbp
    have hbq := h1.trans hjp'.symm
    obtain ⟨hne, h4⟩ := light b hb hbq
    have h3 := N.lvl_ge hgl hbq hne (by rw [F.r4]; exact hb)
    omega

/-! ## The rest rounds -/

/-- **The frame of unit `U`**: slot 5 starts in round `rest U + 4`; the probe changed nothing that the
statements read. -/
theorem fr_unit (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) :
    Fr R (rest U + 4) ∧ R.pos (rest U + 4) = R.pos (rest U) ∧
      ∀ i, fr (rc R (rest U + 4) i) = fr (rc R (rest U) i) := by
  have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
  have hI := inv_rest R h0 hU'
  have hm : rest U % 9 = 1 := by unfold rest; omega
  obtain ⟨i5, p5⟩ := run_probe R hI hm
  obtain ⟨r, hr, hc⟩ := chain_rest R h0 hU'
  have hc5 := chain_probe R hI hm hc
  have hpass : ∀ i, Hd R (rest U + 4) i → (rc R (rest U + 4) i).pass ≤ 2 := by
    intro i hi
    have hd : Hd R (rest U) i :=
      ⟨(fr_get (p5 i).2 St.role fun _ => rfl).symm.trans hi.1,
        (fr_get (p5 i).2 St.head fun _ => rfl).symm.trans hi.2⟩
    have h1 := hI.pass i hd
    have h2 : (rc R (rest U) i).pass ≠ 3 := fun h => hU U (Nat.lt_succ_self U) ⟨i, hd, h⟩
    rw [fr_get (p5 i).2 St.pass fun _ => rfl]
    omega
  have g6 := run_slot5 R i5 (by omega) hpass
  obtain ⟨m7, p7⟩ := run_slot6 R g6 (by omega) i5.rest.role
  obtain ⟨m8, -⟩ := run_slot78 R m7 (Or.inl (by omega))
  obtain ⟨m9, -⟩ := run_slot78 R m8 (Or.inr (by omega))
  have c7 := chain_slot56 R i5 (by omega) hpass hr hc5
  have c8 := chain_slot78 R m7 (Or.inl (by omega)) c7
  have c9 := chain_slot78 R m8 (Or.inr (by omega)) c8
  have e : rest (U + 1) = rest U + 4 + 1 + 1 + 1 + 1 + 1 := by unfold rest; omega
  refine ⟨⟨by omega, i5, hpass, g6, m7, m8, m9, p7, ⟨_, c7⟩, ⟨_, c8⟩, ⟨_, c9⟩, ?_⟩,
    funext fun i => (p5 i).1, fun i => (p5 i).2⟩
  rw [← e]
  exact fun a j ha hj hp => lvl_le R h0 hU ha hj hp

/-- What the statements read is the same at the rest round `T` and before slot 5. -/
structure Eqs (R : PhaseRun tkRule w k) (T B : ℕ) : Prop where
  pos : R.pos T = R.pos B
  se : Se R T = Se R B
  zo : Zo R T = Zo R B
  hd : Hd R T = Hd R B
  gp : gp R T = gp R B
  lone : Lone R T = Lone R B
  light : Light R T = Light R B
  weak : Weak R T = Weak R B
  heavy : Heavy R T = Heavy R B
  nb : Nb R T = Nb R B
  gl : ∀ i, (rc R T i).gl = (rc R B i).gl
  gb : ∀ i, (rc R T i).gb = (rc R B i).gb
  head : ∀ i, (rc R T i).head = (rc R B i).head
  pass : ∀ i, (rc R T i).pass = (rc R B i).pass

/-- The probe frame gives these equations. -/
theorem eqs_of {R : PhaseRun tkRule w k} {T B : ℕ} (hp : R.pos B = R.pos T)
    (hf : ∀ i, fr (rc R B i) = fr (rc R T i)) : Eqs R T B := by
  have hrole : ∀ i, (rc R T i).role = (rc R B i).role := fun i =>
    (fr_get (hf i) St.role fun _ => rfl).symm
  have hgl : ∀ i, (rc R T i).gl = (rc R B i).gl := fun i =>
    (fr_get (hf i) St.gl fun _ => rfl).symm
  have hgb : ∀ i, (rc R T i).gb = (rc R B i).gb := fun i =>
    (fr_get (hf i) St.gb fun _ => rfl).symm
  have hhead : ∀ i, (rc R T i).head = (rc R B i).head := fun i =>
    (fr_get (hf i) St.head fun _ => rfl).symm
  have hlvl : ∀ i, (rc R T i).lvl = (rc R B i).lvl := fun i =>
    (fr_get (hf i) St.lvl fun _ => rfl).symm
  have hgr : ∀ i, (rc R T i).grave = (rc R B i).grave := fun i =>
    (fr_get (hf i) St.grave fun _ => rfl).symm
  have hse : Se R T = Se R B := funext fun i => by unfold Se; rw [hrole]
  have hzo : Zo R T = Zo R B := funext fun i => by unfold Zo; rw [hrole]
  have hhd : Hd R T = Hd R B := funext fun i => by unfold Hd; rw [hse, hhead]
  have hlo : Lone R T = Lone R B := funext fun i => by unfold Lone; rw [hzo, hp]
  refine ⟨hp.symm, hse, hzo, hhd, funext fun i => ?_, hlo, funext fun i => ?_, funext fun i => ?_,
    funext fun l => ?_, funext fun i => funext fun p => funext fun j => ?_, hgl, hgb, hhead,
    fun i => (fr_get (hf i) St.pass fun _ => rfl).symm⟩
  · unfold TriangleKKMSInv.gp; rw [hgl, hgb]
  · unfold Light; simp only [hzo, hp, hgl, hlvl]
  · unfold Weak; simp only [hzo, hp, hgl, hlvl, hgr]
  · unfold Heavy; simp only [hhd, hlo, hgl]
  · unfold Nb; rw [hp, hse]

/-- The next rest round, counted from slot 5. -/
theorem rest_succ (U : ℕ) : rest (U + 1) = rest U + 4 + 1 + 1 + 1 + 1 + 1 := by unfold rest; omega

/-! ## P4: tokens, zombies and empty nodes -/

/-- A token comes from a token of its label; it rises only with a zombie of a location level that
is not larger, or by capturing a live head of its own level. -/
theorem token_step (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {h' : Fin k}
    (hh : Hd R (rest (U + 1)) h') : ∃ h, Hd R (rest U) h ∧
      (rc R (rest U) h).gb = (rc R (rest (U + 1)) h').gb ∧
      (rc R (rest U) h).gl ≤ (rc R (rest (U + 1)) h').gl ∧
      ((rc R (rest U) h).gl < (rc R (rest (U + 1)) h').gl →
        (∃ a j, Zo R (rest U) a ∧ Se R (rest U) j ∧ R.pos (rest U) j = R.pos (rest U) a ∧
          (rc R (rest U) j).gl ≤ (rc R (rest U) h).gl) ∨
        ∃ p fw j, tgt (rc R (9 * U + 5) h) = some (p, fw) ∧ Nb R (rest U) h p j ∧
          Hd R (rest U) j ∧ (rc R (rest U) j).gl = (rc R (rest U) h).gl ∧
          gp R (rest U) j < gp R (rest U) h) := by
  obtain ⟨F, hp, hf⟩ := fr_unit R h0 hU
  have E := eqs_of hp hf
  have hB : 9 * U + 5 = rest U + 4 := rfl
  rw [rest_succ] at hh ⊢
  simp only [hB, E.pos, E.se, E.zo, E.hd, E.gp, E.nb, E.gl, E.gb]
  exact F.token_step hh

/-- A token that keeps its group waits (alone), or goes through its port. -/
theorem token_move (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {h h' : Fin k} (hh : Hd R (rest U) h) (hh' : Hd R (rest (U + 1)) h')
    (hg : gp R (rest (U + 1)) h' = gp R (rest U) h) :
    (tgt (rc R (9 * U + 5) h) = none → h' = h) ∧
    (∀ fw, tgt (rc R (9 * U + 5) h) = some (0, fw) →
      h' = h ∧ (rc R (rest (U + 1)) h).pass = (rc R (rest U) h).pass + 1) ∧
    ∀ p fw, p ≠ 0 → tgt (rc R (9 * U + 5) h) = some (p, fw) →
      (h' = h ∧ Lone R (rest U) h ∧ tgt (rc R (rest (U + 1)) h) = some (p, fw) ∧
        (rc R (rest (U + 1)) h).pass = (rc R (rest U) h).pass) ∨
      (h' ≠ h ∧ p ≤ w.G.degree (R.pos (rest U) h) ∧
        (∃ q : Fin w.D, q.val + 1 = p ∧ R.pos (rest (U + 1)) h' = w.G.nbr (R.pos (rest U) h) q) ∧
        (Se R (rest U) h' → gp R (rest U) h' ≤ gp R (rest U) h)) := by
  obtain ⟨F, hp, hf⟩ := fr_unit R h0 hU
  have E := eqs_of hp hf
  have hB : 9 * U + 5 = rest U + 4 := rfl
  have mono := fun hs => home_mono R h0 hU (i := h') hs
  rw [rest_succ] at hh' hg mono ⊢
  simp only [hB, E.pos, E.se, E.hd, E.gp, E.lone, E.pass] at hh hg mono ⊢
  obtain ⟨h1, h2, h3⟩ := F.token_move hh hh' hg
  refine ⟨h1, h2, fun p fw hp0 ht => ?_⟩
  rcases h3 p fw hp0 ht with h4 | ⟨h4, -, h5, q, h6, h7⟩
  · exact Or.inl h4
  · exact Or.inr ⟨h4, h5, ⟨q, h6, h7.symm⟩, fun hs => hg ▸ (mono hs).2.2⟩

/-- A lone token that keeps its group gets zombies only from a node of a lower level, or from a node
of its own level without a token whose zombies are all light (that node may have a strong grave). -/
theorem lone_stay (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {h h' : Fin k} (hh : Hd R (rest U) h) (hl : Lone R (rest U) h) (hh' : Hd R (rest (U + 1)) h')
    (hg : gp R (rest (U + 1)) h' = gp R (rest U) h) (hl' : ¬ Lone R (rest (U + 1)) h') :
    ∃ a j, Zo R (rest U) a ∧ Se R (rest U) j ∧ R.pos (rest U) j = R.pos (rest U) a ∧
      (rc R (rest U) j).gl ≤ (rc R (rest U) h).gl ∧
      ((rc R (rest U) j).gl = (rc R (rest U) h).gl →
        (rc R (rest U) j).head = false ∧ Light R (rest U) j) := by
  obtain ⟨F, hp, hf⟩ := fr_unit R h0 hU
  have E := eqs_of hp hf
  have hB : 9 * U + 5 = rest U + 4 := rfl
  rw [rest_succ] at hh' hg hl'
  simp only [E.pos, E.se, E.zo, E.hd, E.gp, E.lone, E.light, E.gl, E.head] at hh hl hg ⊢
  exact F.lone_stay hh hl hh' hg hl'

/-- An empty node is filled only by a token with zombies. -/
theorem fill (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1)) {i : Fin k}
    (hi : Zo R (rest U) i) (hi' : Se R (rest (U + 1)) i) : ∃ h, Hd R (rest U) h ∧
      ¬ Lone R (rest U) h ∧ gp R (rest U) h ≤ gp R (rest (U + 1)) i ∧
      (rc R (rest U) h).gb = (rc R (rest (U + 1)) i).gb := by
  obtain ⟨F, hp, hf⟩ := fr_unit R h0 hU
  have E := eqs_of hp hf
  have hB : 9 * U + 5 = rest U + 4 := rfl
  rw [rest_succ] at hi' ⊢
  simp only [E.zo, E.hd, E.gp, E.lone, E.gb] at hi ⊢
  exact F.fill hi hi'

/-- The location level of a zombie never decreases.  When every token with zombies has at least that
level, a zombie is in light company at a node of that level without a token only if it was so one unit
before, at a node without a strong grave. -/
theorem zombie_step (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R (U + 1))
    {a : Fin k} (ha : Zo R (rest (U + 1)) a) : Zo R (rest U) a ∧ ∀ j j', Se R (rest U) j →
      R.pos (rest U) j = R.pos (rest U) a → Se R (rest (U + 1)) j' →
      R.pos (rest (U + 1)) j' = R.pos (rest (U + 1)) a →
      (rc R (rest U) j).gl ≤ (rc R (rest (U + 1)) j').gl ∧
      ((rc R (rest U) j).gl = (rc R (rest (U + 1)) j').gl →
        Heavy R (rest U) (rc R (rest U) j).gl →
        (rc R (rest (U + 1)) j').head = false → Light R (rest (U + 1)) j' →
        (rc R (rest U) j).head = false ∧ Weak R (rest U) j) := by
  obtain ⟨F, hp, hf⟩ := fr_unit R h0 hU
  have E := eqs_of hp hf
  have hB : 9 * U + 5 = rest U + 4 := rfl
  rw [rest_succ] at ha ⊢
  simp only [E.pos, E.se, E.zo, E.weak, E.heavy, E.gl, E.head]
  exact F.zombie_step ha

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit
