module

public import MobilityMatters.Survey.Dispersion.DirectedTime.Explore
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Gathering along the frozen pointers, and one whole stage (hub task #7297)

The last `3 N` rounds of a stage of `Program.lean` (OURS, not the algorithm of [Italiano2022Directed] §5).
The pointers of the settled robots do not change now.  If `N ≥ k`, all robots whose pointer paths meet
come to one node.  Two different searches, or one that ran out of time, lie behind every such node.

| statement | Lean name | status |
|---|---|---|
| a walker ends at the greatest settled label of its cycle | `walk_abs` | PROVED |
| walkers whose paths meet end on one node | `walk_meet` | PROVED |
| all nodes of one search lead to the node of its group | `search_conn` | PROVED |
| one stage: `2 a' ≤ a + u`, `u` searches out of time, each with many nodes | `stage` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedTime

open MobilityMatters.Assemble.DirectedAgents

/-! ## Walks of a map -/

section maps
variable {V : Type*} {f : V → V}

/-- The paths of `u` and `v` meet. -/
def Conn (f : V → V) (u v : V) : Prop := ∃ b c, f^[b] u = f^[c] v

theorem Conn.refl (u : V) : Conn f u u := ⟨0, 0, rfl⟩

theorem Conn.symm {u v : V} (h : Conn f u v) : Conn f v u := by
  obtain ⟨b, c, h⟩ := h; exact ⟨c, b, h.symm⟩

theorem Conn.trans {u v w : V} (h : Conn f u v) (h' : Conn f v w) : Conn f u w := by
  obtain ⟨b, c, h⟩ := h
  obtain ⟨d, e, h'⟩ := h'
  refine ⟨d + b, c + e, ?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.add_comm d c,
    Function.iterate_add_apply, h', ← Function.iterate_add_apply]

theorem Conn.step (u : V) : Conn f u (f u) := ⟨1, 0, rfl⟩

/-- From step `N` on the path of `u` has the period `P ≤ N`. -/
def Per (f : V → V) (N : ℕ) (u : V) : Prop :=
  ∃ P, 1 ≤ P ∧ P ≤ N ∧ ∀ b, N ≤ b → f^[b + P] u = f^[b] u

theorem per_shift {N P : ℕ} {u : V} (h1 : 1 ≤ P) (h : ∀ b, N ≤ b → f^[b + P] u = f^[b] u) {b : ℕ}
    (hb : N ≤ b) : ∀ X, b ≤ X → ∃ a, X ≤ a ∧ a < X + P ∧ f^[a] u = f^[b] u := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base => exact ⟨b, le_rfl, by omega, rfl⟩
  | succ X hX ih =>
    obtain ⟨a, h2, h3, h4⟩ := ih
    by_cases ha : a = X
    · exact ⟨a + P, by omega, by omega, by rw [h a (by omega)]; exact h4⟩
    · exact ⟨a, by omega, by omega, h4⟩

theorem per_down {N P : ℕ} {u : V} (h1 : 1 ≤ P) (h : ∀ b, N ≤ b → f^[b + P] u = f^[b] u) :
    ∀ b, N ≤ b → ∃ a, N ≤ a ∧ a < N + P ∧ f^[a] u = f^[b] u := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact ⟨N, le_rfl, by omega, rfl⟩
  | succ b hb ih =>
    obtain ⟨a, h2, h3, h4⟩ := ih
    have h5 : f^[a + 1] u = f^[b + 1] u := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h4]
    by_cases ha : a + 1 = N + P
    · exact ⟨N, le_rfl, by omega, by rw [← h N le_rfl, ← ha]; exact h5⟩
    · exact ⟨a + 1, by omega, by omega, h5⟩

/-- A map that fixes all but at most `N` points has periods `≤ N` after `N` steps. -/
theorem per_of_card [DecidableEq V] {N : ℕ} (hN : 1 ≤ N) (C : Finset V) (hC : C.card ≤ N)
    (hf : ∀ v, v ∉ C → f v = v) (u : V) : Per f N u := by
  by_cases hex : ∃ b, b ≤ N ∧ f^[b] u ∉ C
  · obtain ⟨b, hb, h1⟩ := hex
    have h2 : ∀ d, f^[b + d] u = f^[b] u := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hf _ h1]
    refine ⟨1, le_rfl, hN, fun c hc => ?_⟩
    have h3 := h2 (c - b)
    have h4 := h2 (c + 1 - b)
    rw [show b + (c - b) = c by omega] at h3
    rw [show b + (c + 1 - b) = c + 1 by omega] at h4
    rw [h3, h4]
  · push Not at hex
    obtain ⟨b₁, h1, b₂, h2, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := C) (f := fun b => f^[b] u)
      (by rw [Finset.card_range]; omega)
      (fun b hb => hex b (by have := Finset.mem_range.1 hb; omega))
    have key : ∀ b₁ b₂, b₁ < b₂ → b₂ ≤ N → f^[b₁] u = f^[b₂] u → Per f N u := by
      intro b₁ b₂ hlt hle he
      refine ⟨b₂ - b₁, by omega, by omega, fun b hb => ?_⟩
      rw [show b + (b₂ - b₁) = (b - b₁) + b₂ by omega, Function.iterate_add_apply, ← he,
        ← Function.iterate_add_apply, show b - b₁ + b₁ = b by omega]
    have h1' := Finset.mem_range.1 h1
    have h2' := Finset.mem_range.1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key _ _ hlt (by omega) he
    · exact key _ _ hlt (by omega) he.symm

/-- **The walk of one robot**: `p s`, `μ s` its node and the label it holds after `s` rounds, `R v l` the
label `l` of the settled robot of `v`. -/
theorem walk_abs {N : ℕ} (hN : 1 ≤ N) {R : V → ℕ → Prop} (hR : ∀ v l l', R v l → R v l' → l = l')
    {p : ℕ → V} {μ : ℕ → ℕ}
    (hs : ∀ s < 3 * N, ∃ l, R (p s) l ∧
      ((2 * N ≤ s ∧ l = μ s) → p (s + 1) = p s) ∧ (¬ (2 * N ≤ s ∧ l = μ s) → p (s + 1) = f (p s)) ∧
      (s < N → μ (s + 1) = 0) ∧ (N ≤ s → s < 2 * N → μ (s + 1) = max (μ s) l) ∧
      (2 * N ≤ s → μ (s + 1) = μ s))
    (hP : Per f N (p 0)) :
    ∃ a M, N ≤ a ∧ p (3 * N) = f^[a] (p 0) ∧ R (p (3 * N)) M ∧
      ∀ b, N ≤ b → ∀ l, R (f^[b] (p 0)) l → l ≤ M := by
  obtain ⟨P, hP1, hP2, hP3⟩ := hP
  have hA : ∀ s, s ≤ 2 * N → p s = f^[s] (p 0) := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro h
      obtain ⟨l, -, -, h2, -⟩ := hs s (by omega)
      rw [h2 (fun h' => by omega), ih (by omega), Function.iterate_succ_apply']
  have hB : ∀ s, N ≤ s → s ≤ 2 * N →
      (∀ b, N ≤ b → b < s → ∀ l, R (f^[b] (p 0)) l → l ≤ μ s) ∧ (s = N → μ s = 0) ∧
      (N < s → ∃ b, N ≤ b ∧ b < s ∧ R (f^[b] (p 0)) (μ s)) := by
    intro s hNs
    induction s, hNs using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨l, -, -, -, h3, -⟩ := hs (N - 1) (by omega)
      have h4 := h3 (by omega)
      rw [show N - 1 + 1 = N by omega] at h4
      exact ⟨fun b h1 h2 => by omega, fun _ => h4, fun h => by omega⟩
    | succ s hNs ih =>
      intro h
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      obtain ⟨l, h1, -, -, -, h3, -⟩ := hs s (by omega)
      have h4 := h3 hNs (by omega)
      rw [hA s (by omega)] at h1
      refine ⟨fun b hb hb' l' hl' => ?_, fun h => by omega, fun _ => ?_⟩
      · rw [h4]
        by_cases hbs : b = s
        · subst hbs
          rw [hR _ _ _ hl' h1]; exact le_max_right _ _
        · exact (i1 b hb (by omega) l' hl').trans (le_max_left _ _)
      · rw [h4]
        by_cases hsN : s = N
        · rw [i2 hsN, Nat.zero_max]
          exact ⟨s, hNs, by omega, h1⟩
        · rcases le_total (μ s) l with hle | hle
          · rw [max_eq_right hle]; exact ⟨s, hNs, by omega, h1⟩
          · rw [max_eq_left hle]
            obtain ⟨b, b1, b2, b3⟩ := i3 (by omega)
            exact ⟨b, b1, by omega, b3⟩
  obtain ⟨m1, -, m3⟩ := hB (2 * N) (by omega) le_rfl
  obtain ⟨b, b1, b2, b3⟩ := m3 (by omega)
  have hC : ∀ s, 2 * N ≤ s → s ≤ 3 * N → μ s = μ (2 * N) ∧
      ((∃ a, 2 * N ≤ a ∧ p s = f^[a] (p 0) ∧ R (p s) (μ (2 * N))) ∨
        (p s = f^[s] (p 0) ∧ ∀ a, 2 * N ≤ a → a < s → ¬ R (f^[a] (p 0)) (μ (2 * N)))) := by
    intro s hNs
    induction s, hNs using Nat.le_induction with
    | base => intro _; exact ⟨rfl, Or.inr ⟨hA _ le_rfl, fun a h1 h2 => by omega⟩⟩
    | succ s hNs ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨l, h1, h2, h3, -, -, h4⟩ := hs s (by omega)
      refine ⟨(h4 hNs).trans i1, ?_⟩
      rcases i2 with ⟨a, a1, a2, a3⟩ | ⟨a1, a2⟩
      · have hl := hR _ _ _ h1 a3
        rw [h2 ⟨hNs, hl.trans i1.symm⟩]
        exact Or.inl ⟨a, a1, a2, a3⟩
      · by_cases hl : l = μ s
        · rw [h2 ⟨hNs, hl⟩]
          exact Or.inl ⟨s, hNs, a1, by rw [← i1, ← hl]; exact h1⟩
        · refine Or.inr ⟨by rw [h3 fun h => hl h.2, a1, Function.iterate_succ_apply'], ?_⟩
          intro a c1 c2 c3
          by_cases has : a = s
          · subst has
            rw [← a1] at c3
            exact hl ((hR _ _ _ h1 c3).trans i1.symm)
          · exact a2 a c1 (by omega) c3
  have hmax : ∀ b, N ≤ b → ∀ l, R (f^[b] (p 0)) l → l ≤ μ (2 * N) := by
    intro b hb l hl
    obtain ⟨a, a1, a2, a3⟩ := per_down hP1 hP3 b hb
    rw [← a3] at hl
    exact m1 a a1 (by omega) l hl
  obtain ⟨-, ⟨a, a1, a2, a3⟩ | ⟨-, a2⟩⟩ := hC (3 * N) (by omega) le_rfl
  · exact ⟨a, _, by omega, a2, a3, hmax⟩
  · obtain ⟨a, c1, c2, c3⟩ := per_shift hP1 hP3 b1 (2 * N) (by omega)
    exact absurd (by rw [c3]; exact b3) (a2 a c1 (by omega))

/-- Walkers whose paths meet hold the same label at the end. -/
theorem walk_le {N : ℕ} {R : V → ℕ → Prop} {u u' : V} (hP : Per f N u') (hc : Conn f u u')
    {M M' a' : ℕ} (h : ∀ b, N ≤ b → ∀ l, R (f^[b] u) l → l ≤ M) (ha : N ≤ a')
    (h' : R (f^[a'] u') M') : M' ≤ M := by
  obtain ⟨P, hP1, -, hP3⟩ := hP
  obtain ⟨b, c, hbc⟩ := hc
  obtain ⟨d, d1, -, d3⟩ := per_shift hP1 hP3 ha (a' + N + c) (by omega)
  refine h ((d - c) + b) (by omega) M' ?_
  rw [Function.iterate_add_apply, hbc, ← Function.iterate_add_apply,
    show d - c + c = d by omega, d3]
  exact h'

end maps

/-! ## Counting -/

/-- Every `h ∈ H` has two searches, or one of `T`; no search belongs to two members of `H`. -/
theorem count_two {α : Type*} [DecidableEq α] (H : Finset α) (Q T : Finset ℕ) (hT : T ⊆ Q)
    (R : α → ℕ → Prop) (hR : ∀ h ∈ H, ∀ h' ∈ H, ∀ q ∈ Q, R h q → R h' q → h = h')
    (h2 : ∀ h ∈ H, (∃ q ∈ T, R h q) ∨ ∃ q ∈ Q, ∃ q' ∈ Q, q ≠ q' ∧ R h q ∧ R h q') :
    2 * H.card ≤ Q.card + T.card := by
  classical
  have key : ∀ A : Finset ℕ, A ⊆ Q → ∑ h ∈ H, (A.filter (R h)).card ≤ A.card := by
    intro A hA
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun q hq => ?_
      obtain ⟨h, -, hq⟩ := Finset.mem_biUnion.1 hq
      exact (Finset.mem_filter.1 hq).1
    · intro h hh h' hh' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h3
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h1
      exact hne (hR h hh h' hh' q (hA h4) h5 (Finset.mem_filter.1 h3).2)
  have h3 : ∑ _h ∈ H, 2 ≤ ∑ h ∈ H, ((Q.filter (R h)).card + (T.filter (R h)).card) := by
    refine Finset.sum_le_sum fun h hh => ?_
    rcases h2 h hh with ⟨q, h4, h5⟩ | ⟨q, h4, q', h5, h6, h7, h8⟩
    · have h6 : 0 < (Q.filter (R h)).card :=
        Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hT h4, h5⟩⟩
      have h7 : 0 < (T.filter (R h)).card :=
        Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨h4, h5⟩⟩
      omega
    · have : 1 < (Q.filter (R h)).card := Finset.one_lt_card.2
        ⟨q, Finset.mem_filter.2 ⟨h4, h7⟩, q', Finset.mem_filter.2 ⟨h5, h8⟩, h6⟩
      omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h3
  have := key Q (Finset.Subset.refl _)
  have := key T hT
  omega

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

/-! ## The nodes of one search -/

theorem search_conn {x : Cf k n} {τ a : ℕ} (hx : RF x j τ) {Q : Finset ℕ} {S : ℕ → SS n}
    (h : EX G j Q S a x) {q : ℕ} (hq : q ∈ Q) {v : Fin n} (hv : v ∈ (S q).V) :
    Conn (ptr G j x) v (S q).y := by
  obtain ⟨s, e, pi, hI⟩ := h.inv q hq
  have hp : ∀ v ∈ (S q).V, ptr G j x v = hd G v ((S q).reg v).nxt := by
    intro v hv
    obtain ⟨i, h1, h2⟩ := h.own q hq v hv
    have := ptr_claimed (G := G) hx h2
    rw [h1] at this
    exact this
  have hstep : ∀ v ∈ (S q).V, Conn (ptr G j x) v (hd G v ((S q).reg v).nxt) := fun v hv => by
    rw [← hp v hv]; exact Conn.step v
  have hstack : ∀ d i, i + d = (S q).t → Conn (ptr G j x) (s i) (s (S q).t) := by
    intro d
    induction d with
    | zero => intro i hi; rw [show i = (S q).t by omega]; exact Conn.refl _
    | succ d ih =>
      intro i hi
      have h1 := hstep (s i) (hI.sV i (by omega))
      rw [hI.snx i (by omega)] at h1
      exact h1.trans (ih (i + 1) (by omega))
  have htop : ∀ m, ∀ v ∈ (S q).V, pi v ≤ m → Conn (ptr G j x) v (s (S q).t) := by
    have hunp : ∀ v ∈ (S q).V, ((S q).reg v).pop = false → Conn (ptr G j x) v (s (S q).t) := by
      intro v hv hpv
      obtain ⟨h1, h2⟩ := hI.uniq v hv hpv
      have := hstack ((S q).t - ((S q).reg v).rk) ((S q).reg v).rk (by omega)
      rwa [h2] at this
    intro m
    induction m with
    | zero =>
      intro v hv hm
      cases hpv : ((S q).reg v).pop with
      | false => exact hunp v hv hpv
      | true => have := hI.ppos v hv hpv; omega
    | succ m ih =>
      intro v hv hm
      cases hpv : ((S q).reg v).pop with
      | false => exact hunp v hv hpv
      | true =>
        obtain ⟨h1, -, h3⟩ := hI.pnx v hv hpv
        refine (hstep v hv).trans ?_
        cases hpw : ((S q).reg (hd G v ((S q).reg v).nxt)).pop with
        | false => exact hunp _ h1 hpw
        | true => exact ih _ h1 (by have := h3 hpw; omega)
  refine (htop _ v hv le_rfl).trans ?_
  by_cases hy : (S q).y ∈ (S q).V
  · exact (htop _ _ hy le_rfl).symm
  · have h1 := hstep (s (S q).t) (hI.sV _ le_rfl)
    rwa [(hI.wy hy).1] at h1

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
  | .U _ _ _ _ _ mx _ => mx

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
  rcases (y i).2.isS_or with hs | ⟨a, b, r, t, m, mx, al, hs⟩
  · exact absurd hs hi
  obtain ⟨rfl, rfl⟩ := hy.clk _ _ _ _ _ _ _ _ hs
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
    refine per_of_card hN (Finset.univ.image fun i => (x i).1) ?_ ?_ _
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
  refine walk_abs (f := ptr G j x) hN (R := Rs lab ((nx G lab)^[3 * NN j] x)) ?_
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
  have h1 : M' ≤ M := walk_le p2 hc a4 b1 (by rw [← b2]; exact b3)
  have h2 : M ≤ M' := walk_le p1 hc.symm b4 a1 (by rw [← a2]; exact a3)
  have h3 : M = M' := le_antisymm h2 h1
  subst h3
  obtain ⟨c, c1, -, c3⟩ := a3
  obtain ⟨d, d1, -, d3⟩ := b3
  have h4 : c = d := hl (c3.trans d3.symm)
  subst h4
  exact c1.symm.trans d1

/-! ## One stage -/

theorem multi_card_le (x : Cf k n) : (multi x).card ≤ k := by
  classical
  have h : multi x ⊆ Finset.univ.image fun i => (x i).1 := by
    intro v hv
    simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, i', -, h1, -⟩ := hv
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, h1⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

/-- The searches that ran out of time have many nodes, all different. -/
theorem late_card {x : Cf k n} {τ : ℕ} (hx : RF x j τ) {Q : Finset ℕ} {S : ℕ → SS n}
    {D N : ℕ} (h : EX G j Q S N x) (hD : ∀ v, G.deg v ≤ D) (T : Finset ℕ)
    (hT : ∀ q ∈ T, ∃ i j' τ' t m mx, (x i).2 = .U j' τ' q t m mx true) {w : ℕ}
    (hw : w * (D + 2) * w < N) : T.card * w ≤ k := by
  classical
  have hTQ : ∀ q ∈ T, q ∈ Q ∧ w ≤ (S q).V.card := by
    intro q hq
    obtain ⟨i, j', τ', t, m, mx, h1⟩ := hT q hq
    obtain ⟨h2, -, -, -, h3⟩ := h.al _ _ _ _ _ _ _ h1
    refine ⟨h2, ?_⟩
    by_contra hlt
    have h4 := steps_le h3 hD (by omega)
    have h5 : (S q).V.card + 1 ≤ w := by omega
    have h6 : ((S q).V.card + 1) * (D + 2) * ((S q).V.card + 1) ≤ w * (D + 2) * w :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h5) h5
    omega
  have h1 : (T.biUnion fun q => (S q).V).card ≤ k := by
    have h2 : (T.biUnion fun q => (S q).V) ⊆ Finset.univ.image fun i => (x i).1 := by
      intro v hv
      obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨i, h3, -⟩ := h.own q (hTQ q hq).1 v hv
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, h3⟩
    exact (Finset.card_le_card h2).trans (Finset.card_image_le.trans (by simp))
  rw [Finset.card_biUnion] at h1
  · refine le_trans ?_ h1
    have := Finset.card_nsmul_le_sum T (fun q => (S q).V.card) w fun q hq => (hTQ q hq).2
    simpa using this
  · intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h2 h3
    obtain ⟨i, e1, e2⟩ := h.own q (hTQ q hq).1 v h2
    obtain ⟨i', e3, e4⟩ := h.own q' (hTQ q' hq').1 v h3
    have := hx.uniq i i' ⟨_, _, _, e2⟩ ⟨_, _, _, e4⟩ (e1.trans e3.symm)
    subst this
    rw [e2] at e4
    injection e4 with _ e
    exact hne e

/-- **One stage.**  From the start of stage `j` to the start of stage `j + 1`; if `N ≥ k`, the nodes with two
robots halve, up to the number `u` of searches that ran out of time. -/
theorem stage (hl : Function.Injective lab) (hsc : G.StronglyConnected) (hkn : k ≤ n) (v₀ : Fin n)
    (i₀ : Fin k) {D : ℕ} (hD : ∀ v, G.deg v ≤ D) {x : Cf k n} (hx : RF x j 0)
    (hle : ∀ i mk r g, (x i).2 = .S mk r g → mk ≤ j) :
    RF ((nx G lab)^[4 * NN j + 1] x) (j + 1) 0 ∧
    (∀ i mk r g, ((nx G lab)^[4 * NN j + 1] x i).2 = .S mk r g → mk ≤ j + 1) ∧
    (k ≤ NN j → ∃ u, 2 * (multi ((nx G lab)^[4 * NN j + 1] x)).card ≤ (multi x).card + u ∧
      ∀ w, w * (D + 2) * w < NN j → u * w ≤ k) := by
  classical
  have hN := NN_pos j
  have h1 := nz_NF (lab := lab) hl hx
  obtain ⟨Q, S₀, h2, h3⟩ := root_round (G := G) hl h1 v₀ fun i mk r g hi => by
    rcases nz_cases (lab := lab) x i with h | ⟨h, -⟩
    · rw [h] at hi; exact hle i mk r g hi
    · rw [h] at hi; injection hi with e; omega
  have h3' : Q.card ≤ (multi x).card := h3
  have h4 := mvR_RF (G := G) (lab := lab) h1
  rw [tick_lt (by omega)] at h4
  obtain ⟨S, h5, h6⟩ := explore hl hsc hkn h4 h2 (NN j) le_rfl
  set z := (nx G lab)^[NN j] (mvR G lab (nz lab x)) with hz
  have h6 : RF z j (NN j + 1) := by rw [Nat.add_comm (NN j) 1]; exact h6
  have hZ : (nx G lab)^[4 * NN j + 1] x = (nx G lab)^[3 * NN j] z := by
    rw [hz, ← Function.iterate_add_apply, show 3 * NN j + NN j = 4 * NN j by omega,
      Function.iterate_succ_apply]
    rfl
  obtain ⟨h7, -, h8⟩ := walk_inv (G := G) hl h6 h5.le (3 * NN j) le_rfl
  have h8 := h8 rfl
  rw [hZ]
  refine ⟨h8, h7.le, fun hk => ?_⟩
  let T : Finset ℕ := Q.filter fun q => ∃ i j' τ' t m mx, (z i).2 = .U j' τ' q t m mx true
  refine ⟨T.card, ?_, fun w hw => late_card h6 h5 hD T (fun q hq => (Finset.mem_filter.1 hq).2) hw⟩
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
  refine le_trans (count_two (multi ((nx G lab)^[3 * NN j] z)) Q T (Finset.filter_subset _ _)
    (fun v q => Conn (ptr G j z) (S q).y (z (c v)).1) ?_ ?_) (Nat.add_le_add_right h3' _)
  · intro v hv v' hv' q _ r1 r2
    have := walk_meet hl h6 h5.le hk (hc v hv).2 (hc v' hv').2 (r1.symm.trans r2)
    rw [(hc v hv).1, (hc v' hv').1] at this
    exact this
  · intro v hv
    rcases (z (c v)).2.isS_or with hs | ⟨a, b, r, t, m, mx, al, hs⟩
    · exact absurd hs (hrob v hv)
    cases al with
    | true =>
      obtain ⟨g1, g2, -⟩ := h5.al _ _ _ _ _ _ _ hs
      refine Or.inl ⟨r, Finset.mem_filter.2 ⟨g1, _, _, _, _, _, _, hs⟩, ?_⟩
      rw [g2]; exact Conn.refl _
    | false =>
      obtain ⟨g1, g2, i', r', g, g3, g4, g5⟩ := h5.dd _ _ _ _ _ _ _ hs
      obtain ⟨m1, m2, -⟩ := h5.mark _ _ _ g4
      refine Or.inr ⟨r, g1, r', m1, g5.symm, ?_, ?_⟩
      · rw [g2]; exact Conn.refl _
      · rw [g3] at m2
        exact (search_conn h6 h5 m1 m2).symm

end

end MobilityMatters.Survey.Dispersion.DirectedTime

#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.stage
