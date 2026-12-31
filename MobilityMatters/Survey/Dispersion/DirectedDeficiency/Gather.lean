module

public import MobilityMatters.Survey.Dispersion.DirectedDeficiency.Explore
public import MobilityMatters.Survey.Dispersion.DirectedTime.Gather

@[expose] public section

/-!
# Gathering along the frozen pointers, and one whole stage (hub task #7365)

The last `3 N` rounds of a stage of `Program.lean` (OURS, not the algorithm of [Italiano2022Directed] §4).
The pointers of the settled robots do not change now.  If `N ≥ k`, all robots whose pointer paths meet
come to one node.  Two different searches, or one that ran out of time, lie behind every such node.  The
facts on walks of a map and the count are those of `DirectedTime/Gather.lean` (hub task #7297).  New here is
the count of the searches that ran out of time: their claimed sets are disjoint, so their steps add up to at
most the arcs, plus `k²` times the deficiency, plus `3 k²`.

| statement | Lean name | status |
|---|---|---|
| walkers whose paths meet end on one node | `walk_meet` | PROVED |
| all nodes of one search lead to the node of its group | `search_conn` | PROVED |
| `u` searches out of time: `u N ≤ m + φ k² + 3 k²`, and `u N ≤ k Δ + k Δ k² + 3 k²` | `late_card` | PROVED |
| one stage: `2 a' ≤ a + u` | `stage` | PROVED |
| the lists carried by the robots stay short | `walk_short`, `stage` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedDeficiency

open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedTime (hd pick pick_eq pick_none Conn Per)

section
variable {k n : ℕ} {G : DiGraph n} {lab : Fin k → ℕ} {j : ℕ}

/-! ## The frozen pointers -/

variable (G) in
/-- The pointer map of a configuration: from a node claimed in stage `j` along its pointer. -/
noncomputable def ptr (j : ℕ) (x : Cf k n) (v : Fin n) : Fin n :=
  match pick (fun g : NR => ∃ i r, (x i).1 = v ∧ (x i).2 = .S (j + 1) r g) with
  | none => v
  | some g => moveBy G v (some g.nxt)

theorem ptr_claimed {x : Cf k n} {τ : ℕ} (hx : RF x j τ) {i : Fin k} {r : ℕ} {g : NR}
    (hi : (x i).2 = .S (j + 1) r g) : ptr G j x (x i).1 = moveBy G (x i).1 (some g.nxt) := by
  have h : pick (fun g : NR => ∃ i' r, (x i').1 = (x i).1 ∧ (x i').2 = .S (j + 1) r g) = some g := by
    refine pick_eq ⟨i, r, rfl, hi⟩ ?_
    rintro g' ⟨i', r', h1, h2⟩
    have := hx.uniq _ _ ⟨_, _, _, h2⟩ ⟨_, _, _, hi⟩ h1
    subst this
    rw [hi] at h2
    injection h2 with _ _ e
    exact e.symm
  unfold ptr
  rw [h]

theorem ptr_free {x : Cf k n} {v : Fin n}
    (h : ∀ i r g, (x i).1 = v → (x i).2 ≠ .S (j + 1) r g) : ptr G j x v = v := by
  have h1 : pick (fun g : NR => ∃ i r, (x i).1 = v ∧ (x i).2 = .S (j + 1) r g) = none :=
    pick_none fun g ⟨i, r, h2, h3⟩ => h i r g h2 h3
  unfold ptr
  rw [h1]

/-- **The nodes of one search** lead to the node of its group. -/
theorem search_conn {x : Cf k n} {τ a : ℕ} (hx : RF x j τ) {Q : Finset ℕ} {S : ℕ → SS n}
    (h : EX G j Q S a x) {q : ℕ} (hq : q ∈ Q) {v : Fin n} (hv : v ∈ (S q).V) :
    Conn (ptr G j x) v (S q).y := by
  have hp : ∀ v ∈ (S q).V, ptr G j x v = hd G v ((S q).reg v).nxt := by
    intro v hv
    obtain ⟨i, h1, h2⟩ := h.own q hq v hv
    have := ptr_claimed (G := G) hx h2
    rw [h1] at this
    exact this
  have hl := (h.inv q hq).lead v hv
  clear hv
  induction hl using Relation.ReflTransGen.head_induction_on with
  | refl => exact DirectedTime.Conn.refl _
  | @head a b h1 _ ih =>
    obtain ⟨h1, -, h3⟩ := h1
    have h4 : Conn (ptr G j x) a b := by
      rw [h3, ← hp a h1]; exact DirectedTime.Conn.step a
    exact h4.trans ih

/-! ## The walking rounds -/

/-- What the walking rounds keep of the configuration `x` at their start. -/
structure WK (j : ℕ) (x z : Cf k n) : Prop where
  keep : ∀ i, (x i).2.IsS → z i = x i
  cl : ∀ i r g, (z i).2 = .S (j + 1) r g → (x i).2 = .S (j + 1) r g
  le : ∀ i mk r g, (z i).2 = .S mk r g → mk ≤ j + 1

/-- `l` is the label of the settled robot of `v`. -/
def Rs (lab : Fin k → ℕ) (z : Cf k n) (v : Fin n) (l : ℕ) : Prop :=
  ∃ i, (z i).1 = v ∧ (z i).2.IsS ∧ lab i = l

/-- The greatest label met. -/
def mxOf : St → ℕ
  | .S _ _ _ => 0
  | .U _ _ _ _ mx _ => mx

theorem walk_settled {y : Cf k n} {τ : ℕ} (hy : NF y j τ) (hτ : NN j < τ) {i : Fin k}
    (hi : (y i).2.IsS) : mvR G lab y i = y i := by
  by_cases h1 : ∀ i₁, (y i₁).1 = (y i).1 → (y i₁).2.IsS
  · exact mvR_S' hi h1
  · push Not at h1
    obtain ⟨i₁, h1, h2⟩ := h1
    obtain ⟨mk, r, g, hs⟩ := hi
    rw [mvR_S hy hs h1 h2]
    simp only [actS, ite_eq_right (show ¬ τ = 0 by omega), ite_eq_right (show ¬ τ ≤ NN j by omega)]
    exact Prod.ext rfl hs.symm

theorem WK_nz {x z : Cf k n} (h : WK j x z) : WK j x (nz lab z) := by
  refine ⟨fun i hi => ?_, fun i r g hi => ?_, fun i mk r g hi => ?_⟩
  · have h1 := h.keep i hi
    rw [nz_S (by rw [h1]; exact hi)]; exact h1
  · rcases nz_cases (lab := lab) z i with h1 | ⟨h1, -⟩
    · rw [h1] at hi; exact h.cl i r g hi
    · rw [h1] at hi; injection hi with e; omega
  · rcases nz_cases (lab := lab) z i with h1 | ⟨h1, -⟩
    · rw [h1] at hi; exact h.le i mk r g hi
    · rw [h1] at hi; injection hi with e; omega

theorem WK_mvR {x y : Cf k n} {τ : ℕ} (hy : NF y j τ) (hτ : NN j < τ) (h : WK j x y) :
    WK j x (mvR G lab y) := by
  refine ⟨fun i hi => ?_, fun i r g hi => ?_, fun i mk r g hi => ?_⟩
  · have h1 := h.keep i hi
    rw [walk_settled hy hτ (by rw [h1]; exact hi)]; exact h1
  · rw [walk_settled hy hτ (mvR_isS hy ⟨_, _, _, hi⟩)] at hi
    exact h.cl i r g hi
  · rw [walk_settled hy hτ (mvR_isS hy ⟨_, _, _, hi⟩)] at hi
    exact h.le i mk r g hi

/-- One walking round of an unsettled robot. -/
theorem walk_rob {x y : Cf k n} {τ τ₀ : ℕ} (hx : RF x j τ₀) (hy : NF y j τ) (hτ : NN j < τ)
    (h : WK j x y) {i : Fin k} (hi : ¬ (y i).2.IsS) :
    ∃ l, Rs lab (mvR G lab y) (y i).1 l ∧
      ((3 * NN j < τ ∧ l = mxOf (y i).2) → (mvR G lab y i).1 = (y i).1) ∧
      (¬ (3 * NN j < τ ∧ l = mxOf (y i).2) → (mvR G lab y i).1 = ptr G j x (y i).1) ∧
      mxOf (mvR G lab y i).2 =
        if τ ≤ 2 * NN j then 0 else if τ ≤ 3 * NN j then max (mxOf (y i).2) l else mxOf (y i).2 := by
  obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := hy.res i
  rcases (y i).2.isS_or with hs | ⟨a, b, r, σ, mx, al, hs⟩
  · exact absurd hs hi
  obtain ⟨rfl, rfl⟩ := hy.clk _ _ _ _ _ _ _ hs
  have hptr : ptr G a x (y i).1 = moveBy G (y i).1 (if mk = a + 1 then some g.nxt else none) := by
    by_cases hm : mk = a + 1
    · subst hm
      have h2 := h.cl _ _ _ h0
      have h3 := h.keep _ ⟨_, _, _, h2⟩
      have h4 := ptr_claimed (G := G) hx h2
      rw [← h3, h1] at h4
      rw [ite_eq_left rfl]; exact h4
    · rw [ite_eq_right hm]
      refine ptr_free fun i' r' g' h2 h3 => ?_
      have h4 := h.keep _ ⟨_, _, _, h3⟩
      exact hm (res_eq hy h0 (by rw [h4]; exact h3) (by rw [h4, h2]; exact h1)).2.1
  have hmv := mvR_U (G := G) (lab := lab) hy hs h1 h0
  simp only [actU, ite_eq_right (show ¬ b = 0 by omega), ite_eq_right (show ¬ b ≤ NN a by omega)]
    at hmv
  refine ⟨lab i₀, ⟨i₀, ?_, ?_, rfl⟩, ?_⟩
  · rw [walk_settled hy hτ ⟨_, _, _, h0⟩]; exact h1
  · rw [walk_settled hy hτ ⟨_, _, _, h0⟩]; exact ⟨_, _, _, h0⟩
  · rw [hmv, hptr, hs]
    refine ⟨fun h2 => ?_, fun h2 => ?_, rfl⟩
    · have h2' : 3 * NN a < b ∧ lab i₀ = mx := h2
      show moveBy G _ (if mk = a + 1 ∧ ¬ (3 * NN a < b ∧ lab i₀ = mx) then some g.nxt else none) = _
      rw [ite_eq_right fun h3 => h3.2 h2']
      rfl
    · have h2' : ¬ (3 * NN a < b ∧ lab i₀ = mx) := h2
      show moveBy G _ (if mk = a + 1 ∧ ¬ (3 * NN a < b ∧ lab i₀ = mx) then some g.nxt else none) = _
      by_cases hm : mk = a + 1
      · rw [ite_eq_left ⟨hm, h2'⟩, ite_eq_left hm]
      · rw [ite_eq_right fun h3 => hm h3.1, ite_eq_right hm]

/-- A walking round leaves no list in the memory of an unsettled robot. -/
theorem walk_short {y : Cf k n} {τ : ℕ} (hy : NF y j τ) (hτ : NN j < τ) (i : Fin k) :
    Sh k (mvR G lab y i).2 := by
  have hk := i.pos
  rcases (y i).2.isS_or with hs | ⟨a, b, r, σ, mx, al, hs⟩
  · obtain ⟨mk, r, g, h⟩ := (mvR_settled (G := G) (lab := lab) hy hs).2
    rw [h]; trivial
  · obtain ⟨rfl, rfl⟩ := hy.clk _ _ _ _ _ _ _ hs
    obtain ⟨i₀, mk, r₀, g, h1, h0⟩ := hy.res i
    have hmv := mvR_U (G := G) (lab := lab) hy hs h1 h0
    simp only [actU, ite_eq_right (show ¬ b = 0 by omega), ite_eq_right (show ¬ b ≤ NN a by omega)]
      at hmv
    rw [hmv]
    exact ⟨Nat.zero_le _, hk⟩

/-- The configurations of the walking rounds. -/
theorem walk_inv (hl : Function.Injective lab) {x : Cf k n} (hx : RF x j (NN j + 1))
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j + 1) :
    ∀ s ≤ 3 * NN j, WK j x ((nx G lab)^[s] x) ∧
      (s < 3 * NN j → RF ((nx G lab)^[s] x) j (NN j + 1 + s)) ∧
      (s = 3 * NN j → RF ((nx G lab)^[s] x) (j + 1) 0)
  | 0, _ => ⟨⟨fun _ _ => rfl, fun _ _ _ h => h, hle⟩, fun _ => hx, fun h => by
      have := NN_pos j; omega⟩
  | s + 1, hs => by
    obtain ⟨h1, h2, -⟩ := walk_inv hl hx hle s (by omega)
    have h3 := nz_NF (lab := lab) hl (h2 (by omega))
    have h4 := mvR_RF (G := G) (lab := lab) h3
    rw [Function.iterate_succ_apply']
    refine ⟨WK_mvR h3 (by omega) (WK_nz h1), fun h => ?_, fun h => ?_⟩
    · rw [tick_lt (by omega)] at h4; exact h4
    · have h5 : tick j (NN j + 1 + s) = (j + 1, 0) := by
        unfold tick; rw [ite_eq_right (by omega)]
      rw [h5] at h4; exact h4

theorem walk_pers (hl : Function.Injective lab) {x : Cf k n} (hx : RF x j (NN j + 1))
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j + 1) {i : Fin k} {s : ℕ}
    (hi : ((nx G lab)^[s] x i).2.IsS) : ∀ d, s + d ≤ 3 * NN j →
      (nx G lab)^[s + d] x i = (nx G lab)^[s] x i
  | 0, _ => rfl
  | d + 1, hd => by
    have ih := walk_pers hl hx hle hi d (by omega)
    obtain ⟨-, h2, -⟩ := walk_inv (G := G) hl hx hle (s + d) (by omega)
    have h3 := nz_NF (lab := lab) hl (h2 (by omega))
    have h4 : ((nx G lab)^[s + d] x i).2.IsS := by rw [ih]; exact hi
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]
    show mvR G lab (nz lab _) i = _
    rw [walk_settled h3 (by omega) (by rw [nz_S h4]; exact h4), nz_S h4]

/-- **The walk of a robot that is unsettled at the end of the stage.** -/
theorem walk_end (hl : Function.Injective lab) {x : Cf k n} (hx : RF x j (NN j + 1))
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j + 1) (hk : k ≤ NN j) {i : Fin k}
    (hi : ¬ ((nx G lab)^[3 * NN j] x i).2.IsS) :
    Per (ptr G j x) (NN j) (x i).1 ∧ ∃ a M, NN j ≤ a ∧
      ((nx G lab)^[3 * NN j] x i).1 = (ptr G j x)^[a] (x i).1 ∧
      Rs lab ((nx G lab)^[3 * NN j] x) ((nx G lab)^[3 * NN j] x i).1 M ∧
      ∀ b, NN j ≤ b → ∀ l, Rs lab ((nx G lab)^[3 * NN j] x) ((ptr G j x)^[b] (x i).1) l → l ≤ M := by
  classical
  have hN := NN_pos j
  have hper : Per (ptr G j x) (NN j) (x i).1 := by
    refine DirectedTime.per_of_card hN (Finset.univ.image fun i => (x i).1) ?_ ?_ _
    · exact Finset.card_image_le.trans (by simpa using hk)
    · intro v hv
      refine ptr_free fun i' r g h1 _ => hv ?_
      exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, h1⟩
  refine ⟨hper, ?_⟩
  have hend := (walk_inv (G := G) hl hx hle (3 * NN j) le_rfl).2.2 rfl
  have hU : ∀ s ≤ 3 * NN j, ¬ ((nx G lab)^[s] x i).2.IsS := by
    intro s hs h
    have := walk_pers (G := G) hl hx hle h (3 * NN j - s) (by omega)
    rw [show s + (3 * NN j - s) = 3 * NN j by omega] at this
    rw [this] at hi
    exact hi h
  refine DirectedTime.walk_abs (f := ptr G j x) hN (R := Rs lab ((nx G lab)^[3 * NN j] x)) ?_
    (p := fun s => ((nx G lab)^[s] x i).1) (μ := fun s => mxOf ((nx G lab)^[s] x i).2) ?_ hper
  · rintro v l l' ⟨a, a1, a2, rfl⟩ ⟨b, b1, b2, rfl⟩
    rw [hend.uniq a b a2 b2 (a1.trans b1.symm)]
  · intro s hs
    obtain ⟨h1, h2, -⟩ := walk_inv (G := G) hl hx hle s (by omega)
    have h3 := nz_NF (lab := lab) hl (h2 hs)
    have h4 : ¬ (nz lab ((nx G lab)^[s] x) i).2.IsS := fun h => by
      have h5 := (mvR_settled (G := G) (lab := lab) h3 h).2
      refine hU (s + 1) (by omega) ?_
      rw [Function.iterate_succ_apply']; exact h5
    have h5 : nz lab ((nx G lab)^[s] x) i = (nx G lab)^[s] x i := by
      rcases nz_cases (lab := lab) ((nx G lab)^[s] x) i with h | ⟨h, -⟩
      · exact Prod.ext rfl h
      · exact absurd (by rw [h]; exact ⟨_, _, _, rfl⟩) h4
    obtain ⟨l, r1, r2, r3, r4⟩ := walk_rob (G := G) (lab := lab) hx h3 (by omega) (WK_nz h1) h4
    have h6 : mvR G lab (nz lab ((nx G lab)^[s] x)) = (nx G lab)^[s + 1] x := by
      rw [Function.iterate_succ_apply']; rfl
    rw [h5, h6] at r1 r2 r3 r4
    refine ⟨l, ?_, fun h => r2 ⟨by omega, h.2⟩, fun h => r3 fun h' => h ⟨by omega, h'.2⟩, ?_, ?_, ?_⟩
    · obtain ⟨i', e1, e2, e3⟩ := r1
      have h7 := walk_pers (G := G) hl hx hle e2 (3 * NN j - (s + 1)) (by omega)
      rw [show s + 1 + (3 * NN j - (s + 1)) = 3 * NN j by omega] at h7
      exact ⟨i', by rw [h7]; exact e1, by rw [h7]; exact e2, e3⟩
    · intro h
      show mxOf _ = 0
      rw [r4, ite_eq_left (by omega)]
    · intro h h'
      show mxOf _ = _
      rw [r4, ite_eq_right (by omega), ite_eq_left (by omega)]
    · intro h
      show mxOf _ = _
      rw [r4, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Walkers whose paths meet end on one node.** -/
theorem walk_meet (hl : Function.Injective lab) {x : Cf k n} (hx : RF x j (NN j + 1))
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j + 1) (hk : k ≤ NN j) {i i' : Fin k}
    (hi : ¬ ((nx G lab)^[3 * NN j] x i).2.IsS) (hi' : ¬ ((nx G lab)^[3 * NN j] x i').2.IsS)
    (hc : Conn (ptr G j x) (x i).1 (x i').1) :
    ((nx G lab)^[3 * NN j] x i).1 = ((nx G lab)^[3 * NN j] x i').1 := by
  obtain ⟨p1, a, M, a1, a2, a3, a4⟩ := walk_end hl hx hle hk hi
  obtain ⟨p2, b, M', b1, b2, b3, b4⟩ := walk_end hl hx hle hk hi'
  have h1 : M' ≤ M := DirectedTime.walk_le p2 hc a4 b1 (by rw [← b2]; exact b3)
  have h2 : M ≤ M' := DirectedTime.walk_le p1 hc.symm b4 a1 (by rw [← a2]; exact a3)
  have h3 : M = M' := le_antisymm h2 h1
  subst h3
  obtain ⟨c, c1, -, c3⟩ := a3
  obtain ⟨d, d1, -, d3⟩ := b3
  have h4 : c = d := hl (c3.trans d3.symm)
  subst h4
  exact c1.symm.trans d1

/-! ## The searches that ran out of time -/

theorem phiS_le_def {S : SS n} (h : Inv G S) : phiS G S ≤ ∑ v ∈ S.V, (indeg G v - G.deg v) := by
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : uin G (cu S) v ≤ uin G G.deg v := uin_mono h.cdeg v
  rw [uin_deg] at h1
  omega

theorem phiS_le_deg {S : SS n} (h : Inv G S) : phiS G S ≤ ∑ v ∈ S.V, G.deg v := by
  have h1 : phiS G S ≤ ∑ v ∈ S.V, uin G (cu S) v := Finset.sum_le_sum fun v _ => Nat.sub_le _ _
  have h2 : ∑ v ∈ S.V, uin G (cu S) v ≤ ∑ v, uin G (cu S) v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_uin, ← Finset.sum_subset (f := cu S) (Finset.subset_univ S.V) fun v _ hv => h.cz v hv] at h2
  exact h1.trans (h2.trans (Finset.sum_le_sum fun v _ => h.cdeg v))

/-- **The searches that ran out of time** have disjoint sets of nodes, so their steps add up. -/
theorem late_card {x : Cf k n} {τ : ℕ} (hx : RF x j τ) {Q : Finset ℕ} {S : ℕ → SS n}
    {D N : ℕ} (h : EX G j Q S N x) (hD : ∀ v, G.deg v ≤ D) (T : Finset ℕ)
    (hT : ∀ q ∈ T, ∃ i j' τ' σ mx, (x i).2 = .U j' τ' q σ mx true) :
    T.card * N ≤ G.arcs + deficiency G * k ^ 2 + 3 * k ^ 2 ∧
      T.card * N ≤ k * D + k * D * k ^ 2 + 3 * k ^ 2 := by
  classical
  have hTQ : ∀ q ∈ T, q ∈ Q ∧ Good G (S q) N := fun q hq => by
    obtain ⟨i, j', τ', σ, mx, h1⟩ := hT q hq
    obtain ⟨h2, -, -, h3⟩ := h.al _ _ _ _ _ _ h1
    exact ⟨h2, h3⟩
  have hocc : ∀ q ∈ T, ∀ v ∈ (S q).V, ∃ i, (x i).1 = v := fun q hq v hv => by
    obtain ⟨i, h3, -⟩ := h.own q (hTQ q hq).1 v hv
    exact ⟨i, h3⟩
  have hdis : Set.PairwiseDisjoint (↑T : Set ℕ) fun q => (S q).V := by
    intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h2 h3
    obtain ⟨i, e1, e2⟩ := h.own q (hTQ q hq).1 v h2
    obtain ⟨i', e3, e4⟩ := h.own q' (hTQ q' hq').1 v h3
    have := hx.uniq i i' ⟨_, _, _, e2⟩ ⟨_, _, _, e4⟩ (e1.trans e3.symm)
    subst this
    rw [e2] at e4
    injection e4 with _ e
    exact hne e
  set U := T.biUnion fun q => (S q).V with hU
  have hUk : U.card ≤ k := card_le_of_occ x U fun v hv => by
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.1 hv
    exact hocc q hq v hv
  have hsum : ∀ f : Fin n → ℕ, ∑ q ∈ T, ∑ v ∈ (S q).V, f v = ∑ v ∈ U, f v := fun f =>
    (Finset.sum_biUnion hdis).symm
  have hone : ∀ q ∈ T, N ≤ ∑ v ∈ (S q).V, G.deg v + phiS G (S q) * k ^ 2 +
      3 * k * ∑ _v ∈ (S q).V, 1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hTQ q hq
    have h3 := steps_le (h.inv q h1) h2
    have h4 : (S q).V.card ≤ k := card_le_of_occ x _ (hocc q hq)
    rw [← Finset.card_eq_sum_ones]
    set c := (S q).V.card
    set P := phiS G (S q)
    have e1 : (P + 2) * c * c = P * (c * c) + 2 * (c * c) := by ring
    have e2 : P * (c * c) ≤ P * k ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h4)
    have e3 : c * c ≤ k * c := Nat.mul_le_mul_right _ h4
    have e4 : c ≤ k * c := by
      rcases Nat.eq_zero_or_pos c with h5 | h5
      · rw [h5]; exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (by omega)
    have e5 : 3 * k * c = 3 * (k * c) := by ring
    rw [e1] at h3
    rw [e5]
    omega
  have hall := Finset.sum_le_sum hone
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum, hsum, ← Finset.card_eq_sum_ones] at hall
  have h1 : 3 * k * U.card ≤ 3 * k ^ 2 := by
    calc 3 * k * U.card ≤ 3 * k * k := Nat.mul_le_mul_left _ hUk
      _ = 3 * k ^ 2 := by ring
  have hdeg1 : ∑ v ∈ U, G.deg v ≤ G.arcs := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdeg2 : ∑ v ∈ U, G.deg v ≤ k * D := by
    have h2 := Finset.sum_le_card_nsmul U G.deg D fun v _ => hD v
    rw [smul_eq_mul] at h2
    exact h2.trans (Nat.mul_le_mul_right _ hUk)
  have hphi1 : ∑ q ∈ T, phiS G (S q) ≤ deficiency G := by
    refine (Finset.sum_le_sum fun q hq => phiS_le_def (h.inv q (hTQ q hq).1)).trans ?_
    rw [hsum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hphi2 : ∑ q ∈ T, phiS G (S q) ≤ k * D := by
    refine (Finset.sum_le_sum fun q hq => phiS_le_deg (h.inv q (hTQ q hq).1)).trans ?_
    rw [hsum]
    exact hdeg2
  have h2 := Nat.mul_le_mul_right (k ^ 2) hphi1
  have h3 := Nat.mul_le_mul_right (k ^ 2) hphi2
  exact ⟨by omega, by omega⟩

/-! ## One stage -/

theorem multi_card_le (x : Cf k n) : (multi x).card ≤ k := by
  refine card_le_of_occ x _ fun v hv => ?_
  simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨i, i', -, h1, -⟩ := hv
  exact ⟨i, h1⟩

/-- **One stage.**  From the start of stage `j` to the start of stage `j + 1`; if `N ≥ k`, the nodes with two
robots halve, up to the number `u` of searches that ran out of time. -/
theorem stage (hl : Function.Injective lab) (hsc : G.StronglyConnected) (hdeg : ∀ v, 0 < G.deg v)
    (hkn : k ≤ n) (v₀ : Fin n)
    (i₀ : Fin k) {D : ℕ} (hD : ∀ v, G.deg v ≤ D) {x : Cf k n} (hx : RF x j 0)
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j) (hsh : ∀ i, Sh k (x i).2) :
    RF ((nx G lab)^[4 * NN j + 1] x) (j + 1) 0 ∧
    (∀ i mk r g, ((nx G lab)^[4 * NN j + 1] x i).2 = .S mk r g → mk ≤ j + 1) ∧
    (∀ s ≤ 4 * NN j + 1, ∀ i, Sh k ((nx G lab)^[s] x i).2) ∧
    (k ≤ NN j → ∃ u, 2 * (multi ((nx G lab)^[4 * NN j + 1] x)).card ≤ (multi x).card + u ∧
      u * NN j ≤ G.arcs + deficiency G * k ^ 2 + 3 * k ^ 2 ∧
      u * NN j ≤ k * D + k * D * k ^ 2 + 3 * k ^ 2) := by
  classical
  have hN := NN_pos j
  have h1 := nz_NF (lab := lab) hl hx
  obtain ⟨Q, S₀, h2, h3⟩ := root_round (G := G) hl hdeg h1 v₀ fun i mk r g hi => by
    rcases nz_cases (lab := lab) x i with h | ⟨h, -⟩
    · rw [h] at hi; exact hle i mk r g hi
    · rw [h] at hi; injection hi with e; omega
  have h3' : Q.card ≤ (multi x).card := h3
  have h4 := mvR_RF (G := G) (lab := lab) h1
  rw [tick_lt (by omega)] at h4
  have hexp := explore hl hsc hdeg hkn h4 h2
  obtain ⟨S, h5, h6⟩ := hexp (NN j) le_rfl
  set z := (nx G lab)^[NN j] (mvR G lab (nz lab x)) with hz
  have h6 : RF z j (NN j + 1) := by rw [Nat.add_comm (NN j) 1]; exact h6
  have hZ' : ∀ s, (nx G lab)^[s + (NN j + 1)] x = (nx G lab)^[s] z := by
    intro s
    rw [hz, ← Function.iterate_add_apply, ← Nat.add_assoc, Function.iterate_succ_apply]
    rfl
  have hZ : (nx G lab)^[4 * NN j + 1] x = (nx G lab)^[3 * NN j] z := by
    rw [← hZ']; congr 1; omega
  have hW := walk_inv (G := G) hl h6 h5.le
  obtain ⟨h7, -, h8⟩ := hW (3 * NN j) le_rfl
  have h8 := h8 rfl
  have hshort : ∀ s ≤ 4 * NN j + 1, ∀ i, Sh k ((nx G lab)^[s] x i).2 := by
    intro s hs i
    rcases s with _ | s
    · exact hsh i
    · by_cases hsN : s ≤ NN j
      · obtain ⟨S', h9, -⟩ := hexp s hsN
        rw [Function.iterate_succ_apply]
        exact EX_short h9 i
      · obtain ⟨d, rfl⟩ : ∃ d, s = d + (NN j + 1) := ⟨s - (NN j + 1), by omega⟩
        obtain ⟨-, h9, -⟩ := hW d (by omega)
        rw [Function.iterate_succ_apply', hZ']
        exact walk_short (nz_NF (lab := lab) hl (h9 (by omega))) (by omega) i
  refine ⟨by rw [hZ]; exact h8, by rw [hZ]; exact h7.le, hshort, fun hk => ?_⟩
  rw [hZ]
  let T : Finset ℕ := Q.filter fun q => ∃ i j' τ' σ mx, (z i).2 = .U j' τ' q σ mx true
  obtain ⟨hB1, hB2⟩ := late_card h6 h5 hD T fun q hq => (Finset.mem_filter.1 hq).2
  refine ⟨T.card, ?_, hB1, hB2⟩
  -- an unsettled robot on every node with two robots
  have hex : ∀ v, ∃ i, v ∈ multi ((nx G lab)^[3 * NN j] z) →
      ((nx G lab)^[3 * NN j] z i).1 = v ∧ ¬ ((nx G lab)^[3 * NN j] z i).2.IsS := by
    intro v
    by_cases hv : v ∈ multi ((nx G lab)^[3 * NN j] z)
    · have hv' := hv
      simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      obtain ⟨i, i', hne, e1, e2⟩ := hv'
      by_cases hs : ((nx G lab)^[3 * NN j] z i).2.IsS
      · by_cases hs' : ((nx G lab)^[3 * NN j] z i').2.IsS
        · exact absurd (h8.uniq i i' hs hs' (e1.trans e2.symm)) hne
        · exact ⟨i', fun _ => ⟨e2, hs'⟩⟩
      · exact ⟨i, fun _ => ⟨e1, hs⟩⟩
    · exact ⟨i₀, fun h => absurd h hv⟩
  choose c hc using hex
  have hrob : ∀ v ∈ multi ((nx G lab)^[3 * NN j] z), ¬ (z (c v)).2.IsS := fun v hv hs => by
    have := h7.keep _ hs
    exact (hc v hv).2 (by rw [this]; exact hs)
  refine le_trans (DirectedTime.count_two (multi ((nx G lab)^[3 * NN j] z)) Q T (Finset.filter_subset _ _)
    (fun v q => Conn (ptr G j z) (S q).y (z (c v)).1) ?_ ?_) (Nat.add_le_add_right h3' _)
  · intro v hv v' hv' q _ r1 r2
    have := walk_meet hl h6 h5.le hk (hc v hv).2 (hc v' hv').2 (r1.symm.trans r2)
    rw [(hc v hv).1, (hc v' hv').1] at this
    exact this
  · intro v hv
    rcases (z (c v)).2.isS_or with hs | ⟨a, b, r, σ, mx, al, hs⟩
    · exact absurd hs (hrob v hv)
    cases al with
    | true =>
      obtain ⟨g1, g2, -⟩ := h5.al _ _ _ _ _ _ hs
      refine Or.inl ⟨r, Finset.mem_filter.2 ⟨g1, _, _, _, _, _, hs⟩, ?_⟩
      rw [g2]; exact DirectedTime.Conn.refl _
    | false =>
      obtain ⟨g1, g2, -, i', r', g, g3, g4, g5⟩ := h5.dd _ _ _ _ _ _ hs
      obtain ⟨m1, m2, -⟩ := h5.mark _ _ _ g4
      refine Or.inr ⟨r, g1, r', m1, g5.symm, ?_, ?_⟩
      · rw [g2]; exact DirectedTime.Conn.refl _
      · rw [g3] at m2
        exact (search_conn h6 h5 m1 m2).symm

end

end MobilityMatters.Survey.Dispersion.DirectedDeficiency

#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.stage
