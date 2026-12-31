module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchPeriod
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetual

@[expose] public section

/-!
# [Rauch2021Chirality] `V^one_33` never forms a tower (hub task #154, subtask)

On every grid with at least three rows and three columns, every run of the witness
`GridRauch.alg` that the generated model `grid-fsync-perpetual` admits (designated start, any of
the eight frames per robot and round, FSYNC, no fault) is **node-exclusive**: no two robots stand
on the same node at any round.  This is the tower-freeness the exclusive goal of task #154
(`ExclusiveGoal.exclusivePerpetual := Perpetual ∧ runExclusive`) needs for the upper row.

**The proof.**  The periodic journey of `GridRauchSweep` / `GridRauchPeriod` is traced again,
this time recording every configuration (not only the corner ones): along a line the landmark
stands on the previous line and the pair on two consecutive nodes of the line; at the turn, the
landmark step, the corner turn and the first line every configuration is a literal triple of
three distinct nodes (`DistOn`, `sweep_dist`).  The three later sweeps of a period are the first
on the turned grid, and an isometry does not merge nodes (`nodesDistinct_of_map`).  So every
configuration from the corner configuration `Kc` on has three distinct nodes (`forever_dist`), as
does the designated start `L(0,0) L(0,1) F(1,1)`, which reaches `Kc` in one round (`start0`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchExclusive

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo



open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
/-- The three robots of an abstract configuration stand on pairwise distinct nodes. -/
def NodesDistinct (S : Multiset Ent) : Prop := (S.map Prod.fst).Nodup

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem nd3 {e1 e2 e3 : Ent} (h12 : e1.1 ≠ e2.1) (h13 : e1.1 ≠ e3.1) (h23 : e2.1 ≠ e3.1) :
    NodesDistinct {e1, e2, e3} := by
  simp only [NodesDistinct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.nodup_singleton]
  tauto

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem nodesDistinct_of_map {a b a' b' : ℕ} (T : Iso a b a' b') {S : Multiset Ent}
    (h : NodesDistinct (S.map T.ent)) : NodesDistinct S := by
  unfold NodesDistinct at h ⊢
  rw [Multiset.map_map, show (Prod.fst ∘ T.ent) = T.τ ∘ Prod.fst from rfl,
    ← Multiset.map_map] at h
  exact Multiset.Nodup.of_map T.τ h

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
/-- Every configuration of the rounds `t, …, t + n` has three distinct nodes. -/
def DistOn (π : ℕ → Multiset Ent) (t n : ℕ) : Prop := ∀ k ≤ n, NodesDistinct (π (t + k))

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem distOn_append {π : ℕ → Multiset Ent} {t m n t' : ℕ} (h1 : DistOn π t m)
    (ht : t' = t + m) (h2 : DistOn π t' n) : DistOn π t (m + n) := by
  subst ht
  intro k hk
  by_cases h : k ≤ m
  · exact h1 k h
  · have := h2 (k - m) (by omega)
    rwa [show t + m + (k - m) = t + k by omega] at this

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem distOn_one {π : ℕ → Multiset Ent} {t : ℕ} (h0 : NodesDistinct (π t))
    (h1 : NodesDistinct (π (t + 1))) : DistOn π t 1 := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simpa using h0
  · exact h1


open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem travelR_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    {t : ℕ} (h0 : π t = A x l) : DistOn π t (b - 3) := by
  intro k hk
  rw [travelR_iter hπ hl hx hx' h0 k (by omega)]
  (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem travelL_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    {t : ℕ} (h0 : π t = {((x - 1, 0), l), ((x, (b : ℤ) - 3), cL), ((x, (b : ℤ) - 2), cF)}) :
    DistOn π t (b - 3) := by
  intro k hk
  rw [travelL_iter hπ hl hx hx' hb h0 k (by omega)]
  (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem turn_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    {t : ℕ} (h0 : π t = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cL)}) :
    DistOn π t 3 := by
  have h1 := hπ t
  rw [h0] at h1
  have h2 : π (t + 2) = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cX)} := by
    rcases turnT1 hl hx hx' hb h1 with h | h
    · exact run_next hπ h (fun S' h => turnUp hl hx hx' hb h)
    · exact run_next hπ h (fun S' h => turnDown hl hx hx' hb h)
  have h3 := turn hπ hl hx hx' hb h0
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [add_zero, h0]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · rcases turnT1 hl hx hx' hb h1 with h | h <;> rw [h] <;> (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · rw [h2]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · rw [h3]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem line_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) {x : ℤ} {l : Col} (hl : LM l) (hx : 1 ≤ x) (hx' : x + 2 ≤ a) (hb : 3 ≤ b)
    {t : ℕ} (h0 : π t = A x l) : DistOn π t (2 * b - 3) := by
  have hR := travelR_iter hπ hl hx hx' h0
  have hT : π (t + (b - 3)) = {((x - 1, 0), l), ((x, (b : ℤ) - 2), cF), ((x, (b : ℤ) - 1), cL)} :=
    (hR (b - 3) (by omega)).trans (by
      apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> (try dsimp only) <;>
        (try push_cast [Nat.cast_sub (show 3 ≤ b by omega)]) <;> ring)
  have hU := turn hπ hl hx hx' hb hT
  have g := distOn_append (distOn_append (travelR_dist hπ hl hx hx' hb h0) rfl
    (turn_dist hπ hl hx hx' hb hT)) rfl (travelL_dist hπ hl hx hx' hb hU)
  rwa [show b - 3 + 3 + (b - 3) = 2 * b - 3 by omega] at g

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem lines_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 4 ≤ a) (hb : 3 ≤ b) :
    ∀ n : ℕ, ∀ (s : ℕ) (x : ℤ), 2 ≤ x → x + 2 + n = a → π s = A x cL →
      DistOn π s (2 * b * n + (2 * b - 3))
  | 0, s, x, hx, hxa, h0 => by
    rw [Nat.mul_zero, Nat.zero_add]
    exact line_dist hπ (Or.inl rfl) (by omega) (by omega) hb h0
  | n + 1, s, x, hx, hxa, h0 => by
    push_cast at hxa
    obtain ⟨hB, -⟩ := line hπ (Or.inl rfl) (by omega) (by omega) hb h0
    have gL := line_dist hπ (Or.inl rfl) (by omega) (by omega) hb h0
    have h1 := run_next hπ (by rw [hB, B]) (fun S' h => stepU5 (by omega) (by omega) hb h)
    have h2 := run_next hπ h1 (fun S' h => stepU7 (by omega) (by omega) hb h)
    have h3 := run_next hπ h2 (fun S' h => stepU2 (by omega) (by omega) hb h)
    have hA : π (s + 2 * b) = A (x + 1) cL := by
      rw [show s + 2 * b = s + (2 * b - 3) + 1 + 1 + 1 by omega, h3, A]
    have gR := lines_dist hπ ha hb n (s + 2 * b) (x + 1) (by omega) (by omega) hA
    have g3 : DistOn π (s + (2 * b - 3)) 3 := by
      intro k hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [add_zero, hB, B]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
      · rw [h1]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
      · show NodesDistinct (π (s + (2 * b - 3) + 1 + 1)); rw [h2]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
      · show NodesDistinct (π (s + (2 * b - 3) + 1 + 1 + 1)); rw [h3]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
    have g := distOn_append (distOn_append gL rfl g3) (by omega) gR
    have e : 2 * b * (n + 1) = 2 * b * n + 2 * b := by ring
    rw [e]
    rwa [show 2 * b - 3 + 3 + (2 * b * n + (2 * b - 3)) = 2 * b * n + 2 * b + (2 * b - 3) by
      generalize 2 * b * n = m; omega] at g

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem corner_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) {s : ℕ} {x : ℤ} (hx : 1 ≤ x) (hxa : x + 2 = a) (hb : 3 ≤ b)
    (h0 : π s = C x) : DistOn π s 3 := by
  have h1 := run_next hπ (by rw [h0, C]) (fun S' h => cornerC1 hx hxa hb h)
  have h2 := run_next hπ h1 (fun S' h => cornerC2 hx hxa hb h)
  have h3 := run_next hπ h2 (fun S' h => cornerC4 hx hxa hb h)
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [add_zero, h0, C]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · rw [h1]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · show NodesDistinct (π (s + 1 + 1)); rw [h2]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · show NodesDistinct (π (s + 1 + 1 + 1)); rw [h3]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem firstLine_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = Kc) :
    DistOn π t (T1 b) := by
  rcases (show b = 3 ∨ 4 ≤ b by omega) with hb3 | hb4
  · have h1 := run_next hπ (by rw [h0, Kc]) (fun S' h => enter3a ha hb3 h)
    have h2 := run_next hπ h1 (fun S' h => enter3b ha hb3 h)
    have h3 := run_next hπ h2 (fun S' h => enter3c ha hb3 h)
    have hT : T1 b = 3 := by simp [T1, hb3]
    rw [hT]
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [add_zero, h0, Kc]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
    · rw [h1]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
    · show NodesDistinct (π (t + 1 + 1)); rw [h2]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
    · show NodesDistinct (π (t + 1 + 1 + 1)); rw [h3]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
  · have h1 := run_next hπ (by rw [h0, Kc]) (fun S' h => enter4 ha hb4 h)
    have gL := line_dist hπ (Or.inr rfl) le_rfl (by omega) hb (by rw [h1, A])
    have g0 : DistOn π t 1 :=
      distOn_one (by rw [h0, Kc]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)) (by rw [h1]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega))
    have hT : T1 b = 1 + (2 * b - 3) := by simp only [T1, show b ≠ 3 by omega, ↓reduceIte]; omega
    rw [hT]
    exact distOn_append g0 rfl gL

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
/-- **Every configuration of a sweep** has three distinct nodes. -/
theorem sweep_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = Kc) : DistOn π t (G a b) := by
  obtain ⟨hB1, -⟩ := firstLine hπ ha hb h0
  have g1 := firstLine_dist hπ ha hb h0
  have hc1 := run_next hπ (by rw [hB1, B]) (fun S' h => stepU9 rfl ha hb h)
  rcases (show a = 3 ∨ 4 ≤ a by omega) with ha3 | ha4
  · have hK := corner_dist hπ le_rfl (by push_cast; omega) hb (by rw [hc1, C])
    have g01 : DistOn π (t + T1 b) 1 :=
      distOn_one (by rw [hB1, B]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)) (by rw [hc1]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega))
    have hG : G a b = T1 b + (1 + 3) := by simp [G, ha3]
    rw [hG]
    exact distOn_append g1 rfl (distOn_append g01 rfl hK)
  · have hd := run_next hπ hc1 (fun S' h => stepU7 le_rfl (by push_cast; omega) hb h)
    have hA2 := run_next hπ hd (fun S' h => stepU2 le_rfl (by push_cast; omega) hb h)
    have hA2' : π (t + T1 b + 3) = A 2 cL := by
      rw [show t + T1 b + 3 = t + T1 b + 1 + 1 + 1 by ring, hA2, A]; ms_eq
    obtain ⟨hBl, -⟩ := lines hπ ha4 hb (a - 4) (t + T1 b + 3) 2 le_rfl
      (by push_cast [Nat.cast_sub ha4]; ring) hA2'
    have gl := lines_dist hπ ha4 hb (a - 4) (t + T1 b + 3) 2 le_rfl
      (by push_cast [Nat.cast_sub ha4]; ring) hA2'
    have hc := run_next hπ (by rw [hBl, B]) (fun S' h => stepU5 (by omega) (by omega) hb h)
    have hK := corner_dist hπ (x := (a : ℤ) - 2) (by omega) (by ring) hb (by rw [hc, C])
    have g3 : DistOn π (t + T1 b) 3 := by
      intro k hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [add_zero, hB1, B]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
      · rw [hc1]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
      · show NodesDistinct (π (t + T1 b + 1 + 1)); rw [hd]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
      · rw [hA2', A]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
    have g4 : DistOn π (t + T1 b + 3 + (2 * b * (a - 4) + (2 * b - 3))) 1 :=
      distOn_one (by rw [hBl, B]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)) (by rw [hc]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega))
    have hG : G a b = T1 b + 3 + (2 * b * (a - 4) + (2 * b - 3)) + 1 + 3 := by
      simp only [G]
      have : a - 3 = (a - 4) + 1 := by omega
      rw [this]; ring_nf; omega
    rw [hG]
    exact distOn_append (distOn_append (distOn_append (distOn_append g1 rfl g3) (by ring) gl)
      (by ring) g4) (by ring) hK



open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem sweep2_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = Kend a) : DistOn π t (G b a) := by
  have hr := isRun_map (iso1 a b) hπ
  have h0' : (π t).map (iso1 a b).ent = Kc := by
    rw [h0, Kend, map3, ms_rev, Kc]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso1, Iso.ent]
  have g := sweep_dist hr hb ha h0'
  exact fun k hk => nodesDistinct_of_map (iso1 a b) (g k hk)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem sweep3_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = K2 a b) : DistOn π t (G a b) := by
  have hr := isRun_map (iso2 a b) hπ
  have h0' : (π t).map (iso2 a b).ent = Kc := by
    rw [h0, K2, map3, ms_rev, Kc]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso2, Iso.ent]
  have g := sweep_dist hr ha hb h0'
  exact fun k hk => nodesDistinct_of_map (iso2 a b) (g k hk)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
theorem sweep4_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = K3 b) : DistOn π t (G b a) := by
  have hr := isRun_map (iso3 a b) hπ
  have h0' : (π t).map (iso3 a b).ent = Kc := by
    rw [h0, K3, map3, ms_rev, Kc]
    apply ms3_congr <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [iso3, Iso.ent]
  have g := sweep_dist hr hb ha h0'
  exact fun k hk => nodesDistinct_of_map (iso3 a b) (g k hk)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
/-- **Every configuration of a period** has three distinct nodes. -/
theorem period_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) {t : ℕ} (h0 : π t = Kc) : DistOn π t (P a b) := by
  obtain ⟨h1, -⟩ := sweep hπ ha hb h0
  obtain ⟨h2, -⟩ := sweep2 hπ ha hb h1
  obtain ⟨h3, -⟩ := sweep3 hπ ha hb h2
  have hP : P a b = G a b + G b a + G a b + G b a := by unfold P; ring
  rw [hP]
  exact distOn_append (distOn_append (distOn_append (sweep_dist hπ ha hb h0) rfl
    (sweep2_dist hπ ha hb h1)) (by ring) (sweep3_dist hπ ha hb h2)) (by ring)
    (sweep4_dist hπ ha hb h3)

open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
/-- **From the corner configuration on, the robots never share a node.** -/
theorem forever_dist {a b : ℕ} {π : ℕ → Multiset Ent} (hπ : IsRun V a b π) (ha : 3 ≤ a) (hb : 3 ≤ b) : ∀ m s, π s = Kc → NodesDistinct (π (s + m)) := by
  have hP1 : 1 ≤ P a b := by unfold P G; omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs
    by_cases hm : m ≤ P a b
    · exact period_dist hπ ha hb hs m hm
    · have h := ih (m - P a b) (by omega) (s + P a b) (period hπ ha hb hs).1
      rwa [show s + P a b + (m - P a b) = s + m by omega] at h


open MobilityMatters.Graphs MobilityMatters.Common MobilityMatters.Survey.ExplorationLuminous.GridRauch MobilityMatters.Survey.ExplorationLuminous.GridRauch.Cell in
/-- The core of `rauch_exclusive`, in the namespaces of `GridRauch`. -/
theorem exclusive_core (w : GridRobotInstance) (ha : 3 ≤ w.a) (hb : 3 ≤ w.b)
    (e : EgoProgram.Run GridRauch.alg.program w.a w.b
      Models.parts_grid_fsync_perpetual.visibility.range)
    (h0 : e.conf 0 = startConfig Models.parts_grid_fsync_perpetual.start GridRauch.alg.program w
      Models.parts_grid_fsync_perpetual.visibility.range)
    (henv : env Models.parts_grid_fsync_perpetual e)
    (hrun : Models.parts_grid_fsync_perpetual.scheduler.run e) :
    runExclusive e := by
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hstep : ∀ t, e.conf (t + 1) =
      step (RSys w.a w.b) (RAlg w.a w.b) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  set π : ℕ → Multiset Ent := fun t => msOf (fun j => (e.conf t j).1) with hπdef
  have hπ : IsRun V w.a w.b π := by
    intro t
    simp only [hπdef]
    rw [hstep t]
    exact round_astep (e.adv t) (e.conf t)
  let natPt : ℕ × ℕ → ℤ × ℤ := fun p => ((p.1 : ℤ), (p.2 : ℤ))
  have hπ0 : π 0 = {(natPt (initNat w.a w.b 0), cL), (natPt (initNat w.a w.b 1), cL),
      (natPt (initNat w.a w.b 2), cF)} := by
    simp only [hπdef]
    rw [h0]
    rfl
  have hbig : 3 ≤ w.a ∧ 3 ≤ w.b := ⟨ha, hb⟩
  have hS : π 0 = {((0, 0), cL), ((0, 1), cL), ((1, 1), cF)} := by
    rw [hπ0]; simp [initNat, natPt, hbig]
  have h1 := run_next hπ hS (fun S' h => start0 ha hb h)
  have hall : ∀ t, NodesDistinct (π t) := by
    intro t
    rcases t with _ | t
    · rw [hS]; (apply nd3 <;> simp only [ne_eq, Prod.mk.injEq] <;> omega)
    · have := forever_dist hπ ha hb t 1 h1
      rwa [add_comm] at this
  intro t i j hij hEq
  have hnd : NodesDistinct (msOf (fun j => (e.conf t j).1)) := hall t
  unfold NodesDistinct msOf at hnd
  rw [Multiset.map_map] at hnd
  exact hij (Multiset.inj_on_of_nodup_map hnd i (Finset.mem_univ_val _) j (Finset.mem_univ_val _)
    (congrArg gAx hEq))


/-- **`V^one_33` is node-exclusive** on the grids with `3 ≤ a, b`: every admitted run of
`GridRauch.alg` from the designated start never puts two robots on one node. -/
theorem rauch_exclusive (w : GridRobotInstance) (ha : 3 ≤ w.a) (hb : 3 ≤ w.b)
    (e : EgoProgram.Run GridRauch.alg.program w.a w.b
      Models.parts_grid_fsync_perpetual.visibility.range)
    (h0 : e.conf 0 = startConfig Models.parts_grid_fsync_perpetual.start GridRauch.alg.program w
      Models.parts_grid_fsync_perpetual.visibility.range)
    (henv : env Models.parts_grid_fsync_perpetual e)
    (hrun : Models.parts_grid_fsync_perpetual.scheduler.run e) :
    runExclusive e := by
  exact exclusive_core w ha hb e h0 henv hrun

end MobilityMatters.Survey.ExplorationLuminous.GridRauchExclusive
