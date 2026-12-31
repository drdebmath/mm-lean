module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Pot
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Delta
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53DeltaMono

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: inequality (9) for a batch one-level fork

Hub task #3000 piece (Cos25 v2 §5.2 p.13, "Proof of (9) in leaf forks", here for a set `F` of forked
leaves, `L \ L' = F`). Compare `z(t)` with `z' ∈ X(L')` that keeps `z(t-1)` on `T(L)` and moves the
mass of each `ℓ ∈ F` to one chosen child `ℓ ++ [c ℓ] ∈ L'` (`OT↑(z(t-1), z') = 0`; the paper splits
it evenly among the children, any split works): (12) by optimality,
(13) `D(δ(t), x(t), z') - D(δ(t), x(t-1), z') ≤ 2 OT(x(t-1), x(t))`, and (14) from `delta_fork`
(`δ` unchanged on `T(L)`) and `x_u(t-1) = 0` at the new children.

| Lean | content | status |
|---|---|---|
| `step_fork` | (9) for a fork of `F` | PROVED |
| `sfDist`, `sf_isDistOn` | the comparison point `z' ∈ X(L')` | PROVED |
| `sf_cfg`, `sf_cfg_active`, `sf_cfg_new`, `sf_child_not_active` | its configuration: `= z(t-1)` on `T(L)`, at most the forked mass on the new children | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The comparison point `z' ∈ X(L')`: `z(t-1)` on `L \ F`, and the mass of each forked leaf `ℓ ∈ F`
moved to its chosen child `ℓ ++ [c ℓ] ∈ L'`. -/
noncomputable def sfDist (L F : Finset Node) (p0 : Node → ℝ) (c : Node → ℕ) : Node → ℝ :=
  fun v => (if v ∈ L \ F then p0 v else 0) + ∑ ℓ ∈ F, if v = ℓ ++ [c ℓ] then p0 ℓ else 0

/-- A child of a leaf of a layer is not in its active subtree. -/
theorem sf_child_not_active {L : Finset Node} (hL : IsLayer L) {ℓ : Node} (hℓ : ℓ ∈ L) (i : ℕ) :
    ℓ ++ [i] ∉ active L := by
  intro h
  obtain ⟨m, hm, hp⟩ := pot_mem_active.1 h
  have he : ℓ = m := hL ℓ hℓ m hm ((List.prefix_append ℓ [i]).trans hp)
  subst he
  have := hp.length_le
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- The configuration of the comparison point `z' = sfDist L F p0 c` at a node `u`, written as a sum
over the old layer: `p0 v` over the surviving leaves `v ∈ L \ F` below `u`, plus `p0 ℓ` for every forked
leaf `ℓ ∈ F` whose chosen child `ℓ ++ [c ℓ]` is below `u`. -/
theorem sf_cfg {L L' F : Finset Node} (hF : IsFork L L' F) {c : Node → ℕ}
    (hc : ∀ ℓ ∈ F, ℓ ++ [c ℓ] ∈ L') (p0 : Node → ℝ) (u : Node) :
    cfg L' (sfDist L F p0 c) u = ∑ v ∈ (L \ F).filter (fun v => u <+: v), p0 v +
      ∑ ℓ ∈ F, if u <+: ℓ ++ [c ℓ] then p0 ℓ else 0 := by
  unfold cfg sfDist
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_comm]
  congr 1
  · congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, h⟩, h2⟩
      exact ⟨h2, h⟩
    · rintro ⟨h2, h⟩
      exact ⟨⟨hF.2.2.1 h2, h⟩, h2⟩
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, hc ℓ hℓ, true_and]

/-- On the old active subtree `T(L)` the comparison point `z'` has the configuration of `z(t-1)`: for
`u ∈ active L`, `cfg L' z' u = cfg L p0 u`. A forked leaf's chosen child lies off `T(L)`, so it adds no
mass there. This is what makes `OT↑(z(t-1), z') = 0` and keeps the potential unchanged on `T(L)`. -/
theorem sf_cfg_active {L L' F : Finset Node} (hL : IsLayer L) (hF : IsFork L L' F)
    {c : Node → ℕ} (hc : ∀ ℓ ∈ F, ℓ ++ [c ℓ] ∈ L') (p0 : Node → ℝ) {u : Node}
    (hu : u ∈ active L) : cfg L' (sfDist L F p0 c) u = cfg L p0 u := by
  rw [sf_cfg hF hc, Finset.sum_filter]
  unfold cfg
  rw [Finset.sum_filter, ← Finset.sum_sdiff hF.1]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hiff : (u <+: ℓ ++ [c ℓ]) ↔ u <+: ℓ := by
    constructor
    · intro h
      rcases List.prefix_concat_iff.1 h with h2 | h2
      · exact absurd (h2 ▸ hu) (sf_child_not_active hL (hF.1 hℓ) (c ℓ))
      · exact h2
    · intro h
      exact h.trans (List.prefix_append ℓ [c ℓ])
  simp only [hiff]

/-- Off the old active subtree (`u ∉ active L`) the comparison point `z'` carries no more than the mass
moved into it from the forked leaves: `cfg L' z' u ≤ ∑ ℓ ∈ F, if u = ℓ ++ [c ℓ] then p0 ℓ else 0`. No
leaf of `L \ F` is below such a `u`, and a forked leaf's mass reaches `u` only at its chosen child. This
is the estimate (14) used at the new children, where `x_u(t-1) = 0`. -/
theorem sf_cfg_new {L L' F : Finset Node} (hF : IsFork L L' F)
    {c : Node → ℕ} (hc : ∀ ℓ ∈ F, ℓ ++ [c ℓ] ∈ L') {p0 : Node → ℝ} (hp0 : IsDistOn L p0)
    {u : Node} (hu : u ∉ active L) :
    cfg L' (sfDist L F p0 c) u ≤ ∑ ℓ ∈ F, if u = ℓ ++ [c ℓ] then p0 ℓ else 0 := by
  rw [sf_cfg hF hc]
  have h0 : ∑ v ∈ (L \ F).filter (fun v => u <+: v), p0 v = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rcases Finset.mem_filter.1 hv with ⟨hv1, hv2⟩
    exact absurd (pot_mem_active.2 ⟨v, (Finset.mem_sdiff.1 hv1).1, hv2⟩) hu
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  by_cases h1 : u <+: ℓ ++ [c ℓ]
  · rcases List.prefix_concat_iff.1 h1 with h2 | h2
    · simp [h2]
    · exact absurd (pot_mem_active.2 ⟨ℓ, hF.1 hℓ, h2⟩) hu
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact hp0.1.1 ℓ (hF.1 hℓ)
    · exact le_refl _

/-- The comparison point `z'` is a distribution on the new layer `L'`, i.e. a point of `X(L')`: it is
nonnegative on `L'`, its total mass is `1` (read at the root, which every fork keeps), and it vanishes
off `L'`. This is the admissibility side condition that lets `z'` be tested against the optimality of
`z(t)` in (12). -/
theorem sf_isDistOn {L L' F : Finset Node} (hL : IsLayer L) (hF : IsFork L L' F)
    {c : Node → ℕ} (hc : ∀ ℓ ∈ F, ℓ ++ [c ℓ] ∈ L') {p0 : Node → ℝ} (hp0 : IsDistOn L p0) :
    IsDistOn L' (sfDist L F p0 c) := by
  refine ⟨⟨fun v _ => ?_, ?_⟩, fun v hv => ?_⟩
  · unfold sfDist
    refine add_nonneg ?_ (Finset.sum_nonneg fun ℓ hℓ => ?_)
    · split_ifs with h
      · exact hp0.1.1 v (Finset.mem_sdiff.1 h).1
      · exact le_refl _
    · split_ifs
      · exact hp0.1.1 ℓ (hF.1 hℓ)
      · exact le_refl _
  · obtain ⟨ℓ, hℓ⟩ := hF.2.1
    have h0 : ([] : Node) ∈ active L := pot_mem_active.2 ⟨ℓ, hF.1 hℓ, List.nil_prefix⟩
    rw [← cfg_root, sf_cfg_active hL hF hc p0 h0, cfg_root]
    exact hp0.1.2
  · unfold sfDist
    have h1 : v ∉ L \ F := fun h => hv (hF.2.2.1 h)
    simp only [h1, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    have hne : v ≠ ℓ ++ [c ℓ] := by
      rintro rfl
      exact hv (hc ℓ hℓ)
    simp only [hne, ↓reduceIte]

/-- Inequality (9) of [Cosson2025Asynchronous] Prop. 5.3 for a batch one-level fork. If `L'` is the
layer `L` with the leaves `F` forked (`IsFork L L' F`, so `L \ L' = F`), `z(t-1)` is the distribution
`p0` on `L`, `x(t-1)` and `x(t)` are the configurations of `q0` on `L` and `q` on `L'`, and `z(t)` (the
argmin `p`) is taken over `X(L')`, then
`OT↑(z(t-1), z(t)) + D(δ(L'), x(t), z(t)) ≤ D(δ(L), x(t-1), z(t-1)) + 2 OT(x(t-1), x(t)) + Σ_{ℓ ∈ F} p0 ℓ + (dsum L' - dsum L)`.
The proof compares `z(t)` with the point `z'` that keeps `z(t-1)` on `T(L)` and sends each forked leaf's
mass to one child: optimality of `z(t)` gives (12), and (13)/(14) are summed on the old subtree
(`sf_cfg_active`, `delta_fork`) and at the new children (`sf_cfg_new`). -/
theorem step_fork {L L' F : Finset Node} (hL : IsLayer L) (hL' : IsLayer L') (hF : IsFork L L' F)
    {p0 q0 q p : Node → ℝ} (hp0 : IsDistOn L p0) (hq0 : IsDist L q0) (hq : IsDist L' q)
    (hp : IsArgmin L p0 L' L' q p) :
    OTup L p0 L' p + Pot L' p L' q ≤
      Pot L p0 L q0 + 2 * OT L q0 L' q + ∑ ℓ ∈ L \ L', p0 ℓ + (dsum L' - dsum L) := by
  classical
  have _hq0 := hq0
  let c : Node → ℕ := fun ℓ => if h : ℓ ∈ F then Classical.choose (hF.2.2.2.1 ℓ h) else 0
  have hc : ∀ ℓ ∈ F, ℓ ++ [c ℓ] ∈ L' := by
    intro ℓ hℓ
    simp only [c, hℓ, ↓reduceDIte]
    exact Classical.choose_spec (hF.2.2.2.1 ℓ hℓ)
  set z' := sfDist L F p0 c with hz'def
  have hz' : IsDistOn L' z' := sf_isDistOn hL hF hc hp0
  have h12 := hp.2 z' hz'
  unfold Obj at h12
  -- (12): the comparison point moves no mass up
  have hOT0 : OTup L p0 L' z' = 0 := by
    unfold OTup
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ active L
    · rw [sf_cfg_active hL hF hc p0 hu, sub_self, max_self]
    · rw [cfg_eq_zero_of_not_mem_active L p0 u hu]
      exact max_eq_right (by linarith [cfg_nonneg L' z' hz'.1 u])
  have hA : active L ⊆ active L' := dm_fork_active hF
  -- L \ L' = F
  have hLF : L \ L' = F := by
    ext ℓ
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hℓ, hℓ'⟩
      by_contra hℓF
      exact hℓ' (hF.2.2.1 (Finset.mem_sdiff.2 ⟨hℓ, hℓF⟩))
    · intro hℓF
      refine ⟨hF.1 hℓF, fun hℓ' => ?_⟩
      have he := hL' ℓ hℓ' (ℓ ++ [c ℓ]) (hc ℓ hℓF) (List.prefix_append ℓ [c ℓ])
      have := congrArg List.length he
      simp only [List.length_append, List.length_singleton] at this
      omega
  set S := active L' \ active L with hS
  let f : Node → ℝ := fun u => max (cfg L' z' u + delta L' u - 2 * cfg L' q u) 0
  let g : Node → ℝ := fun u => |cfg L q0 u - cfg L' q u|
  have hPot : Pot L' z' L' q = ∑ u ∈ S, f u + ∑ u ∈ active L, f u := by
    unfold Pot
    rw [Finset.union_self, Finset.sum_sdiff hA]
  have hOT : OT L q0 L' q = ∑ u ∈ S, g u + ∑ u ∈ active L, g u := by
    unfold OT
    rw [Finset.union_eq_right.2 hA, Finset.sum_sdiff hA]
  have hP0 : Pot L p0 L q0 =
      ∑ u ∈ active L, max (cfg L p0 u + delta L u - 2 * cfg L q0 u) 0 := by
    unfold Pot
    rw [Finset.union_self]
  have hD : dsum L' - dsum L = ∑ u ∈ S, delta L' u := by
    unfold dsum
    rw [← Finset.sum_sdiff hA]
    have : ∑ u ∈ active L, delta L' u = ∑ u ∈ active L, delta L u :=
      Finset.sum_congr rfl fun u hu => delta_fork hL hL' hF u hu
    rw [this]
    ring
  -- (13)/(14) on the old subtree
  have hold : ∑ u ∈ active L, f u ≤
      Pot L p0 L q0 + 2 * ∑ u ∈ active L, g u := by
    rw [hP0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    simp only [f, g]
    rw [sf_cfg_active hL hF hc p0 hu, delta_fork hL hL' hF u hu]
    have h1 := le_abs_self (cfg L q0 u - cfg L' q u)
    have h2 := abs_nonneg (cfg L q0 u - cfg L' q u)
    refine max_le ?_ ?_
    · linarith [le_max_left (cfg L p0 u + delta L u - 2 * cfg L q0 u) 0]
    · linarith [le_max_right (cfg L p0 u + delta L u - 2 * cfg L q0 u) 0]
  -- the new children
  have hnew : ∑ u ∈ S, f u ≤ ∑ ℓ ∈ F, p0 ℓ + ∑ u ∈ S, delta L' u + 2 * ∑ u ∈ S, g u := by
    have hterm : ∀ u ∈ S, f u ≤
        (∑ ℓ ∈ F, if u = ℓ ++ [c ℓ] then p0 ℓ else 0) + delta L' u + 2 * g u := by
      intro u hu
      have hu' : u ∉ active L := (Finset.mem_sdiff.1 hu).2
      have h1 := sf_cfg_new hF hc hp0 hu'
      have h2 := cfg_nonneg L' z' hz'.1 u
      have h3 := cfg_nonneg L' q hq u
      have h4 := delta_nonneg L' u
      have h5 := abs_nonneg (cfg L q0 u - cfg L' q u)
      simp only [f, g]
      exact max_le (by linarith) (by linarith)
    have hcount : ∑ u ∈ S, (∑ ℓ ∈ F, if u = ℓ ++ [c ℓ] then p0 ℓ else 0) ≤ ∑ ℓ ∈ F, p0 ℓ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_refl _
      · exact hp0.1.1 ℓ (hF.1 hℓ)
    calc ∑ u ∈ S, f u
        ≤ ∑ u ∈ S, ((∑ ℓ ∈ F, if u = ℓ ++ [c ℓ] then p0 ℓ else 0) + delta L' u + 2 * g u) :=
          Finset.sum_le_sum hterm
      _ = ∑ u ∈ S, (∑ ℓ ∈ F, if u = ℓ ++ [c ℓ] then p0 ℓ else 0) + ∑ u ∈ S, delta L' u +
            2 * ∑ u ∈ S, g u := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  rw [hLF, hD, hOT]
  linarith [hPot, hold, hnew, hOT0, h12]

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
