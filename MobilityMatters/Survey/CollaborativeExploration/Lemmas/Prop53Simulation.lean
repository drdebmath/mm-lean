module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.Prop53Defs

@[expose] public section

/-!
# [Cosson2025Asynchronous] Prop. 5.3: the pruning of footnote 10, done honestly

Hub task #2996 piece. Cos25 v2 p.11 assumes without loss of generality that the instance never
expands a leaf of zero `z`-mass (footnote 10) and refines general updates into elementary ones (p.10).
Here both are a construction: `y` runs `z` on an adaptive elementary instance `J` built from `I`, in
which a zero-mass leaf stays as a leaf (a proxy for its descendants) until `z` puts mass on it.

| Lean | content | status |
|---|---|---|
| `prop53_simulation` | `y` valid on width-`w` instances, `Cost y I ≤ Cost z J`, `J` elementary, forks positive | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- The layer cut out of the target `T` by the depth map `δ`: each `v ∈ T` is replaced by its prefix
of length `δ v` (its covering leaf, possibly a proxy). -/
def Prop53Sim.cut (T : Finset Node) (δ : Node → ℕ) : Finset Node := T.image fun v => v.take (δ v)

/-- The depth map is consistent on `T`: it never exceeds the length, and two nodes of `T` under the
same covering leaf get the same leaf. -/
def Prop53Sim.Cons (T : Finset Node) (δ : Node → ℕ) : Prop :=
  (∀ v ∈ T, δ v ≤ v.length) ∧ ∀ v ∈ T, ∀ u ∈ T, v.take (δ v) <+: u → u.take (δ u) = v.take (δ v)

/-- Positive forking for one step. -/
def Prop53Sim.FP (p : Node → ℝ) (L L' : Finset Node) : Prop :=
  ∀ ℓ ∈ L, ℓ ∉ L' → (∃ v ∈ L', ℓ <+: v) → 0 < p ℓ

/-- A layer of width at most `w` and depth at most `D`. -/
def Prop53Sim.OK (w D : ℕ) (X : Finset Node) : Prop :=
  IsLayer X ∧ X.Nonempty ∧ X.card ≤ w ∧ ∀ c ∈ X, c.length ≤ D

/-- A good list of layers, ending in `X`. -/
inductive Prop53Sim.Good (z : FracAlg) (w D : ℕ) : List (Finset Node) → Finset Node → Prop
  | single (X : Finset Node) : OK w D X → Good z w D [X] X
  | snoc (H : List (Finset Node)) (X Y : Finset Node) : Good z w D H X → OK w D Y → ElemStep X Y →
      FP (z.dist H) X Y → Good z w D (H ++ [Y]) Y

open Classical in
/-- The leaves of `cut T δ` that still need forking: those not already in `T` and on which `z` puts positive mass after the history `H`. `forkLoop` uses exactly this set to decide whether to advance `δ` by `bump`. -/
noncomputable def Prop53Sim.forkSet (z : FracAlg) (T : Finset Node) (H : List (Finset Node)) (δ : Node → ℕ) :
    Finset Node :=
  (cut T δ).filter fun ℓ => ℓ ∉ T ∧ 0 < z.dist H ℓ

open Classical in
/-- Increments `δ v` by one exactly when the covering leaf `v.take (δ v)` lies in `F`, and leaves `δ v` unchanged otherwise. Applied to `forkSet z T H δ`, it deepens the cut at precisely the leaves `z` still charges positively but which are not yet in `T`. -/
noncomputable def Prop53Sim.bump (F : Finset Node) (δ : Node → ℕ) : Node → ℕ :=
  fun v => if v.take (δ v) ∈ F then δ v + 1 else δ v

open Classical in
/-- Starting from history `H` and depth map `δ`, repeatedly appends `cut T (bump (forkSet z T H δ) δ)` to `H` and replaces `δ` by that `bump`, as long as `forkSet z T H δ` is nonempty, for at most the first argument many steps. At `0`, or when no such fork leaf remains, it returns `(H, δ)` unchanged. -/
noncomputable def Prop53Sim.forkLoop (z : FracAlg) (T : Finset Node) :
    ℕ → List (Finset Node) → (Node → ℕ) → List (Finset Node) × (Node → ℕ)
  | 0, H, δ => (H, δ)
  | n + 1, H, δ =>
    if (forkSet z T H δ).Nonempty then
      forkLoop z T n (H ++ [cut T (bump (forkSet z T H δ) δ)]) (bump (forkSet z T H δ) δ)
    else (H, δ)

open Classical in
/-- Transfers the depth map `δ` from a layer `L` to a node `u`: if some `a ∈ L` is a prefix of `u`, it returns `δ a` for a classically chosen such `a`; otherwise it returns `u.length`. This is the depth map used when passing from one layer of an instance to the next. -/
noncomputable def Prop53Sim.lift (L : Finset Node) (δ : Node → ℕ) : Node → ℕ := fun u =>
  if h : ∃ a ∈ L, a <+: u then δ (Classical.choose h) else u.length

/-- A simulation state: the history `H` of layers fed to `z` so far, the current depth map `δ` on nodes, and the current target layer `T`. The components are accessed as `st.1`, `st.2.1` and `st.2.2` respectively. -/
abbrev Prop53Sim.St := List (Finset Node) × (Node → ℕ) × Finset Node

/-- Advances a state `st` to the next target layer `T`: first lifts `st`'s depth map from its current layer `st.2.2` to `T` with `lift`, appends the resulting cut of `T` to the history, and then runs `forkLoop z T` for `∑ v ∈ T, v.length` steps from there. The returned state has the resulting history and depth map and third component `T`. -/
noncomputable def Prop53Sim.block (z : FracAlg) (st : St) (T : Finset Node) : St :=
  ((forkLoop z T (∑ v ∈ T, v.length) (st.1 ++ [cut T (lift st.2.2 st.2.1)])
      (lift st.2.2 st.2.1)).1,
    (forkLoop z T (∑ v ∈ T, v.length) (st.1 ++ [cut T (lift st.2.2 st.2.1)])
      (lift st.2.2 st.2.1)).2, T)

/-- The initial simulation state for a starting layer `L`: history `[L]`, the full-length depth map `fun v => v.length`, and current layer `L`. -/
def Prop53Sim.init (L : Finset Node) : St := ([L], fun v => v.length, L)

/-- The simulation state obtained from a history list `h` by starting from `init (h.headD ∅)` and folding `block z` over `h.tail`, so each successive element of `h` becomes the next target layer. This is the state `yAlg` reads when simulating `z`. -/
noncomputable def Prop53Sim.run (z : FracAlg) (h : List (Finset Node)) : St :=
  h.tail.foldl (block z) (init (h.headD ∅))

/-- The simulation state at time `t` along an instance `I`: `init (I.layer 0)` at `t = 0`, and `block z (stI z I t) (I.layer (t + 1))` at `t + 1`. Thus `stI z I t` tracks the state after processing layers `0` through `t`. -/
noncomputable def Prop53Sim.stI (z : FracAlg) (I : Instance) : ℕ → St
  | 0 => init (I.layer 0)
  | t + 1 => block z (stI z I t) (I.layer (t + 1))

open Classical in
/-- The simulating algorithm. -/
noncomputable def Prop53Sim.yAlg (z : FracAlg) : FracAlg :=
  ⟨fun h ℓ => if ℓ ∈ (run z h).2.2 ∧ ℓ ∈ cut (run z h).2.2 (run z h).2.1 then
    z.dist (run z h).1 ℓ else 0⟩

/-- The total remaining depth of `T` under `δ`: `∑ v ∈ T, (v.length - δ v)`. It bounds the number of useful `bump` steps, since each such step strictly decreases it, as shown by `meas_lt`. -/
def Prop53Sim.meas (T : Finset Node) (δ : Node → ℕ) : ℕ := ∑ v ∈ T, (v.length - δ v)

/-! ### List facts -/

/-- If `a` is a prefix of `u` and `n ≤ a.length`, then the first `n` entries of `u` and of `a` agree: `u.take n = a.take n`. -/
theorem Prop53Sim.take_eq_of_prefix {a u : Node} (h : a <+: u) {n : ℕ} (hn : n ≤ a.length) :
    u.take n = a.take n := by
  rw [List.prefix_iff_eq_take.1 h, List.take_take, Nat.min_eq_left hn]

/-- If `m ≤ n`, then `v.take m` is a prefix of `v.take n`: taking a shorter prefix first gives a prefix of taking the longer one. -/
theorem Prop53Sim.take_prefix_take {v : Node} {m n : ℕ} (h : m ≤ n) : v.take m <+: v.take n := by
  have : (v.take n).take m = v.take m := by rw [List.take_take, Nat.min_eq_left h]
  rw [← this]; exact List.take_prefix _ _

/-! ### Cuts -/

/-- Cutting `L` by the full-length map `fun v => v.length` returns `L` itself: each `v ∈ L` is replaced by `v.take v.length = v`. -/
theorem Prop53Sim.cut_length (L : Finset Node) : cut L (fun v => v.length) = L := by
  simp [cut]

/-- If `δ` is consistent on `T`, then the cut `cut T δ` is a layer. Distinct covering leaves cannot be prefix-related: such a relation between two `v.take (δ v)` and `u.take (δ u)` is transported by `Cons.2` to an equality of the two leaves. -/
theorem Prop53Sim.Cons.isLayer {T : Finset Node} {δ : Node → ℕ} (h : Cons T δ) : IsLayer (cut T δ) := by
  intro a ha b hb hab
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hb
  exact (h.2 v hv u hu (hab.trans (List.take_prefix _ _))).symm

/-- A consistent cut of a nonempty `T` with `card T ≤ w` and every member of length at most `D` is `OK w D`: it is a layer by `Cons.isLayer`, nonempty as the image of `T`, has cardinality at most `card T`, and each covering leaf is a prefix of a member of `T`, hence has length at most `D`. -/
theorem Prop53Sim.cut_ok {T : Finset Node} {δ : Node → ℕ} {w D : ℕ} (h : Cons T δ) (hT : T.Nonempty)
    (hw : T.card ≤ w) (hD : ∀ v ∈ T, v.length ≤ D) : OK w D (cut T δ) := by
  refine ⟨h.isLayer, hT.image _, Finset.card_image_le.trans hw, ?_⟩
  intro c hc
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
  exact (List.IsPrefix.length_le (List.take_prefix _ _)).trans (hD v hv)

/-! ### Fork steps -/

/-- If every member of `F` lies outside `T`, and the covering leaf `v.take (δ v)` of `v ∈ T` lies in `F`, then `δ v < v.length`. Otherwise `δ v ≥ v.length` would make `v.take (δ v) = v`, putting `v` itself in `F`. (The consistency hypothesis `_h` is not needed for the argument.) -/
theorem Prop53Sim.lt_of_mem_F {T F : Finset Node} {δ : Node → ℕ} (_h : Cons T δ) (hFT : ∀ ℓ ∈ F, ℓ ∉ T)
    {v : Node} (hv : v ∈ T) (hvF : v.take (δ v) ∈ F) : δ v < v.length := by
  by_contra hc
  rw [List.take_of_length_le (by omega)] at hvF
  exact hFT v hvF hv

/-- Bumping a consistent depth map at a set `F` disjoint from `T` preserves consistency. A bumped `v` has `δ v < v.length` by `lt_of_mem_F`, so `δ v + 1 ≤ v.length`; and two members of `T` under a common covering leaf are bumped alike, since their covering leaves coincide by `Cons.2`. -/
theorem Prop53Sim.bump_cons {T F : Finset Node} {δ : Node → ℕ} (h : Cons T δ) (hFT : ∀ ℓ ∈ F, ℓ ∉ T) :
    Cons T (bump F δ) := by
  refine ⟨fun v hv => ?_, fun v hv u hu hvu => ?_⟩
  · unfold bump; split_ifs with hF
    · exact lt_of_mem_F h hFT hv hF
    · exact h.1 v hv
  · unfold bump at hvu ⊢
    by_cases hvF : v.take (δ v) ∈ F
    · rw [ite_eq_left hvF] at hvu ⊢
      have hlt := lt_of_mem_F h hFT hv hvF
      have h1 : v.take (δ v) <+: u := (take_prefix_take (Nat.le_succ _)).trans hvu
      have h2 := h.2 v hv u hu h1
      rw [ite_eq_left (h2 ▸ hvF)]
      have hlen : δ u = δ v := by
        have := congrArg List.length h2
        rw [List.length_take, List.length_take, Nat.min_eq_left hlt.le,
          Nat.min_eq_left (h.1 u hu)] at this
        exact this
      rw [hlen]
      have := List.prefix_iff_eq_take.1 hvu
      rw [List.length_take, Nat.min_eq_left hlt] at this
      exact this.symm
    · rw [ite_eq_right hvF] at hvu ⊢
      have h2 := h.2 v hv u hu hvu
      rw [ite_eq_right (h2 ▸ hvF), h2]

/-- A leaf `ℓ` of `cut T δ` that is not in `F` survives bumping: for a witness `v` with `v.take (δ v) = ℓ`, `bump F δ v = δ v`, so the same `v` witnesses `ℓ ∈ cut T (bump F δ)`. -/
theorem Prop53Sim.mem_cut_bump_of_not_mem {T F : Finset Node} {δ : Node → ℕ} {ℓ : Node}
    (hℓ : ℓ ∈ cut T δ) (hF : ℓ ∉ F) : ℓ ∈ cut T (bump F δ) := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hℓ
  refine Finset.mem_image.2 ⟨v, hv, ?_⟩
  unfold bump; rw [ite_eq_right hF]

/-- Bumping at a nonempty `F ⊆ cut T δ` disjoint from `T` is an elementary fork step from `cut T δ` to `cut T (bump F δ)`: leaves outside `F` stay, each `ℓ ∈ F` gains the child `v[δ v]` for a witness `v` of `ℓ` (available since `δ v < v.length`), and every new leaf is either an old leaf outside `F` or such a child. -/
theorem Prop53Sim.bump_step {T F : Finset Node} {δ : Node → ℕ} (h : Cons T δ) (hFs : F ⊆ cut T δ)
    (hne : F.Nonempty) (hFT : ∀ ℓ ∈ F, ℓ ∉ T) : ElemStep (cut T δ) (cut T (bump F δ)) := by
  refine Or.inr ⟨F, hFs, hne, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun x hx => ?_⟩
  · rw [Finset.mem_sdiff] at hℓ; exact mem_cut_bump_of_not_mem hℓ.1 hℓ.2
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hFs hℓ)
    have hlt := lt_of_mem_F h hFT hv hℓ
    refine ⟨v[δ v], Finset.mem_image.2 ⟨v, hv, ?_⟩⟩
    unfold bump; rw [ite_eq_left hℓ, List.take_succ_eq_append_getElem hlt]
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    by_cases hvF : v.take (δ v) ∈ F
    · have hlt := lt_of_mem_F h hFT hv hvF
      refine Or.inr ⟨v.take (δ v), hvF, v[δ v], ?_⟩
      unfold bump; rw [ite_eq_left hvF, List.take_succ_eq_append_getElem hlt]
    · left
      unfold bump; rw [ite_eq_right hvF]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hv, hvF⟩

/-- Under the hypotheses of `bump_step`, bumping strictly decreases `meas T δ = ∑ v ∈ T, (v.length - δ v)`: the summand never increases, and for a witness `v` of some `ℓ ∈ F` it drops by one since `δ v < v.length`. This bounds the number of useful `bump` steps by `meas T δ`. -/
theorem Prop53Sim.meas_lt {T F : Finset Node} {δ : Node → ℕ} (h : Cons T δ) (hFs : F ⊆ cut T δ)
    (hne : F.Nonempty) (hFT : ∀ ℓ ∈ F, ℓ ∉ T) : meas T (bump F δ) < meas T δ := by
  unfold meas
  apply Finset.sum_lt_sum
  · intro v _; unfold bump; split_ifs <;> omega
  · obtain ⟨ℓ, hℓ⟩ := hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hFs hℓ)
    have hlt := lt_of_mem_F h hFT hv hℓ
    refine ⟨v, hv, ?_⟩
    unfold bump; rw [ite_eq_left hℓ]; omega

/-- Specification of `forkLoop z T n H δ` from a `Good` history `H` ending in `cut T δ` and a consistent `δ`, with `T` nonempty, of cardinality at most `w`, and of depth at most `D`. The resulting history is `Good` ending in the cut by the final depth map, that depth map is consistent, and `H` is a prefix of the result. Moreover, if `n ≥ meas T δ`, every leaf of the final cut outside `T` has non-positive `z`-mass after the final history: `meas_lt` makes the loop exhaust the measure before it can stop on a positive-mass leaf. -/
theorem Prop53Sim.forkLoop_spec (z : FracAlg) {T : Finset Node} {w D : ℕ} (hT : T.Nonempty)
    (hw : T.card ≤ w) (hD : ∀ v ∈ T, v.length ≤ D) :
    ∀ (n : ℕ) (H : List (Finset Node)) (δ : Node → ℕ), Good z w D H (cut T δ) → Cons T δ →
      Good z w D (forkLoop z T n H δ).1 (cut T (forkLoop z T n H δ).2) ∧
      Cons T (forkLoop z T n H δ).2 ∧ H <+: (forkLoop z T n H δ).1 ∧
      (meas T δ ≤ n → ∀ c ∈ cut T (forkLoop z T n H δ).2, c ∉ T →
        ¬ 0 < z.dist (forkLoop z T n H δ).1 c) := by
  intro n
  induction n with
  | zero =>
    intro H δ hG hC
    refine ⟨hG, hC, List.prefix_refl _, fun hm c hc hcT => ?_⟩
    simp only [forkLoop] at hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    have h0 := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hm)) v hv
    rw [List.take_of_length_le (by omega)] at hcT
    exact absurd hv hcT
  | succ n ih =>
    intro H δ hG hC
    by_cases hF : (forkSet z T H δ).Nonempty
    · have hFs : forkSet z T H δ ⊆ cut T δ := Finset.filter_subset _ _
      have hFT : ∀ ℓ ∈ forkSet z T H δ, ℓ ∉ T := fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2.1
      have hC' := bump_cons hC hFT
      have hG' : Good z w D (H ++ [cut T (bump (forkSet z T H δ) δ)])
          (cut T (bump (forkSet z T H δ) δ)) := by
        refine Good.snoc _ _ _ hG (cut_ok hC' hT hw hD) (bump_step hC hFs hF hFT) ?_
        intro ℓ hℓ hℓ' _
        by_contra hpos
        exact hℓ' (mem_cut_bump_of_not_mem hℓ fun hm => hpos (Finset.mem_filter.1 hm).2.2)
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ hG' hC'
      have hml := meas_lt hC hFs hF hFT
      simp only [forkLoop, ite_eq_left hF]
      exact ⟨h1, h2, (List.prefix_append _ _).trans h3, fun hm => h4 (by omega)⟩
    · simp only [forkLoop, ite_eq_right hF]
      refine ⟨hG, hC, List.prefix_refl _, fun _ c hc hcT hpos => hF ⟨c, ?_⟩⟩
      exact Finset.mem_filter.2 ⟨hc, hcT, hpos⟩

/-! ### Deletion steps -/

/-- `lift L δ u` picks the depth of an ancestor of `u` in `L`: given some `a ∈ L` with `a <+: u`, the value `lift L δ u` equals `δ a` for (a classically chosen) such an `a`. -/
theorem Prop53Sim.lift_spec {L : Finset Node} {δ : Node → ℕ} {u : Node} (h : ∃ a ∈ L, a <+: u) :
    ∃ a ∈ L, a <+: u ∧ lift L δ u = δ a := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  unfold lift; rw [dite_eq_left h]

/-- For `u ∈ T` when every member of `T` has an ancestor in `L` (`LayerGe L T`), `lift L δ u` is the depth `δ a` of some ancestor `a ∈ L` of `u`, and the lifted cut of `u` agrees with the cut of `a`: `u.take (lift L δ u) = a.take (δ a)`. The equality uses `Cons.1` for `a` via `take_eq_of_prefix`. -/
theorem Prop53Sim.lift_take {L T : Finset Node} {δ : Node → ℕ} (hC : Cons L δ) (hLT : LayerGe L T)
    {u : Node} (hu : u ∈ T) :
    ∃ a ∈ L, a <+: u ∧ lift L δ u = δ a ∧ u.take (lift L δ u) = a.take (δ a) := by
  obtain ⟨a, ha, hau, he⟩ := lift_spec (δ := δ) (hLT u hu)
  exact ⟨a, ha, hau, he, by rw [he]; exact take_eq_of_prefix hau (hC.1 a ha)⟩

/-- Lifting a consistent depth map from a layer `L` to a layer `T` every member of which has an ancestor in `L` (`LayerGe L T`) gives a consistent depth map on `T`: the lifted depth at `u` is an ancestor's depth, hence at most `u.length`, and two members of `T` under a common lifted covering leaf are under a common ancestor in `L`, so `Cons.2` for `L` applies. -/
theorem Prop53Sim.lift_cons {L T : Finset Node} {δ : Node → ℕ} (hC : Cons L δ) (hLT : LayerGe L T) :
    Cons T (lift L δ) := by
  refine ⟨fun u hu => ?_, fun v hv u hu hvu => ?_⟩
  · obtain ⟨a, ha, hau, he, _⟩ := lift_take hC hLT hu
    rw [he]; exact (hC.1 a ha).trans hau.length_le
  · obtain ⟨a, ha, _, _, hta⟩ := lift_take hC hLT hv
    obtain ⟨b, hb, _, _, htb⟩ := lift_take hC hLT hu
    rw [hta] at hvu ⊢; rw [htb]
    have hb' : u.take (lift L δ u) <+: u := List.take_prefix _ _
    rw [htb] at hb'
    rcases List.prefix_or_prefix_of_prefix hvu hb' with h | h
    · exact hC.2 a ha b hb (h.trans (List.take_prefix _ _))
    · exact (hC.2 b hb a ha (h.trans (List.take_prefix _ _))).symm

theorem Prop53Sim.lift_sub {L T : Finset Node} {δ : Node → ℕ} (hC : Cons L δ) (hLT : LayerGe L T) :
    cut T (lift L δ) ⊆ cut L δ := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨a, ha, _, _, hta⟩ := lift_take hC hLT hu
  rw [hta]; exact Finset.mem_image_of_mem _ ha

theorem Prop53Sim.block_spec (z : FracAlg) {w D : ℕ} {H : List (Finset Node)} {δ : Node → ℕ}
    {L T : Finset Node} (hG : Good z w D H (cut L δ)) (hC : Cons L δ) (hT : T.Nonempty)
    (hw : T.card ≤ w) (hD : ∀ v ∈ T, v.length ≤ D) (hLT : LayerGe L T) :
    Good z w D (block z (H, δ, L) T).1 (cut T (block z (H, δ, L) T).2.1) ∧
      Cons T (block z (H, δ, L) T).2.1 ∧ (block z (H, δ, L) T).2.2 = T ∧
      H <+: (block z (H, δ, L) T).1 ∧
      ∀ c ∈ cut T (block z (H, δ, L) T).2.1, c ∉ T →
        ¬ 0 < z.dist (block z (H, δ, L) T).1 c := by
  have hC0 := lift_cons hC hLT
  have hsub := lift_sub hC hLT
  have hG1 : Good z w D (H ++ [cut T (lift L δ)]) (cut T (lift L δ)) := by
    refine Good.snoc _ _ _ hG (cut_ok hC0 hT hw hD) (Or.inl hsub) ?_
    intro ℓ hℓ hℓ' ⟨v, hv, hlv⟩
    exact absurd ((hC.isLayer ℓ hℓ v (hsub hv) hlv) ▸ hv) hℓ'
  obtain ⟨h1, h2, h3, h4⟩ := forkLoop_spec z hT hw hD (∑ v ∈ T, v.length) _ _ hG1 hC0
  refine ⟨h1, h2, rfl, (List.prefix_append _ _).trans h3, h4 ?_⟩
  exact Finset.sum_le_sum fun v _ => Nat.sub_le _ _

/-! ### Good lists, index by index -/

theorem Prop53Sim.Good.facts {z : FracAlg} {w D : ℕ} {H : List (Finset Node)} {X : Finset Node}
    (h : Good z w D H X) :
    H ≠ [] ∧ H.getLast? = some X ∧ (∀ s (hs : s < H.length), OK w D H[s]) ∧
      ∀ s (hs : s + 1 < H.length), ElemStep H[s] H[s + 1] ∧
        FP (z.dist (H.take (s + 1))) H[s] H[s + 1] := by
  induction h with
  | single X hX =>
    refine ⟨by simp, by simp, fun s hs => ?_, fun s hs => by simp at hs⟩
    simp at hs; subst hs; simpa using hX
  | snoc H X Y _ hY hst hfp ih =>
    obtain ⟨hne, hlast, hok, hstep⟩ := ih
    have hXl : ∀ hs : H.length - 1 < H.length, H[H.length - 1] = X := by
      intro hs
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hs] at hlast
      exact Option.some.inj hlast
    have hlen : 0 < H.length := List.length_pos_iff.2 hne
    refine ⟨by simp, by simp, fun s hs => ?_, fun s hs => ?_⟩
    · rw [List.length_append, List.length_singleton] at hs
      by_cases hsl : s < H.length
      · rw [List.getElem_append_left hsl]; exact hok s hsl
      · have : s = H.length := by omega
        subst this; simpa using hY
    · rw [List.length_append, List.length_singleton] at hs
      by_cases hsl : s + 1 < H.length
      · rw [List.getElem_append_left hsl, List.getElem_append_left (by omega),
          List.take_append_of_le_length (by omega)]
        exact hstep s hsl
      · have : s = H.length - 1 := by omega
        subst this
        rw [List.getElem_append_left (by omega), hXl (by omega)]
        have e1 : H.length - 1 + 1 = H.length := by omega
        simp only [e1, List.take_left' rfl]
        simpa using And.intro hst hfp

/-! ### Building an instance from a good list -/

theorem Prop53Sim.getD_eq {H : List (Finset Node)} {s : ℕ} (hs : s < H.length) : H.getD s ∅ = H[s] := by
  simp [List.getD_eq_getElem?_getD, hs]

theorem Prop53Sim.lt_of_le_pred {H : List (Finset Node)} (hne : H ≠ []) {s : ℕ} (hs : s ≤ H.length - 1) :
    s < H.length := by
  have := List.length_pos_iff.2 hne; omega

theorem Prop53Sim.elem_layerGe {L L' : Finset Node} (h : ElemStep L L') : LayerGe L L' := by
  rcases h with h | ⟨F, hF, _, _, _, hv⟩
  · exact fun v hv => ⟨v, h hv, List.prefix_refl v⟩
  · intro v hvL
    rcases hv v hvL with h1 | ⟨ℓ, hℓ, i, rfl⟩
    · exact ⟨v, (Finset.mem_sdiff.1 h1).1, List.prefix_refl v⟩
    · exact ⟨ℓ, hF hℓ, List.prefix_append _ _⟩

def Prop53Sim.mkInst (w D : ℕ) (H : List (Finset Node)) (hne : H ≠ []) (h0 : H.getD 0 ∅ = {[]})
    (hok : ∀ s (hs : s < H.length), OK w D H[s])
    (hstep : ∀ s (hs : s + 1 < H.length), ElemStep H[s] H[s + 1]) : Instance where
  len := H.length - 1
  layer s := H.getD s ∅
  layer_zero := h0
  isLayer t ht := by
    rw [getD_eq (lt_of_le_pred hne ht)]; exact (hok t _).1
  nonempty t ht := by
    rw [getD_eq (lt_of_le_pred hne ht)]; exact (hok t _).2.1
  mono t ht := by
    have h1 : t + 1 < H.length := by have := List.length_pos_iff.2 hne; omega
    rw [getD_eq (by omega), getD_eq h1]; exact elem_layerGe (hstep t h1)

theorem Prop53Sim.mkInst_hist {w D : ℕ} {H : List (Finset Node)} {hne : H ≠ []} {h0 : H.getD 0 ∅ = {[]}}
    {hok : ∀ s (hs : s < H.length), OK w D H[s]}
    {hstep : ∀ s (hs : s + 1 < H.length), ElemStep H[s] H[s + 1]} {s : ℕ} (hs : s < H.length) :
    (mkInst w D H hne h0 hok hstep).hist s = H.take (s + 1) := by
  apply List.ext_getElem
  · show ((List.range (s + 1)).map _).length = _
    rw [List.length_map, List.length_range, List.length_take]; omega
  · intro i h1 h2
    rw [List.length_take] at h2
    simp only [Instance.hist, List.getElem_map, List.getElem_range, List.getElem_take]
    exact getD_eq (by omega)

/-! ### Cost transfer -/

theorem Prop53Sim.restrict_cfg (L S : Finset Node) (p : Node → ℝ) (hp : ∀ c ∈ S, 0 ≤ p c)
    (hz : ∀ c ∈ S, c ∉ L → ¬ 0 < p c) (u : Node) :
    cfg L (fun ℓ => if ℓ ∈ L ∧ ℓ ∈ S then p ℓ else 0) u = cfg S p u := by
  classical
  unfold cfg
  rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun ℓ => u <+: ℓ) (· ∈ L)]
  have h0 : ∑ x ∈ (S.filter fun ℓ => u <+: ℓ).filter (fun x => ¬ x ∈ L), p x = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    simp only [Finset.mem_filter] at hc
    exact le_antisymm (not_lt.1 (hz c hc.1.1 hc.2)) (hp c hc.1.1)
  rw [h0, add_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl

theorem Prop53Sim.OT_le_of_cfg_eq (A A' B B' : Finset Node) (p p' q q' : Node → ℝ)
    (hA : ∀ u, cfg A p u = cfg A' p' u) (hB : ∀ u, cfg B q u = cfg B' q' u) :
    OT A p B q ≤ OT A' p' B' q' := by
  refine (OT_le_of_cfg_diff A B p q (active A' ∪ active B') ?_).trans (le_of_eq ?_)
  · intro u _ hu
    rw [hA, hB, cfg_eq_zero_of_not_mem_active A' p' u (fun h => hu (Finset.mem_union_left _ h)),
      cfg_eq_zero_of_not_mem_active B' q' u (fun h => hu (Finset.mem_union_right _ h))]
  · unfold OT; exact Finset.sum_congr rfl fun u _ => by rw [hA, hB]

theorem Prop53Sim.tele (G : ℕ → Finset Node) (P : ℕ → Node → ℝ) (a k : ℕ) :
    ∑ s ∈ Finset.range a, OT (G s) (P s) (G (s + 1)) (P (s + 1)) +
        OT (G a) (P a) (G (a + k)) (P (a + k)) ≤
      ∑ s ∈ Finset.range (a + k), OT (G s) (P s) (G (s + 1)) (P (s + 1)) := by
  induction k with
  | zero => simp [OT]
  | succ k ih =>
    rw [← add_assoc, Finset.sum_range_succ]
    have := OT_triangle (G a) (G (a + k)) (G (a + k + 1)) (P a) (P (a + k)) (P (a + k + 1))
    calc _ ≤ ∑ s ∈ Finset.range a, OT (G s) (P s) (G (s + 1)) (P (s + 1)) +
          (OT (G a) (P a) (G (a + k)) (P (a + k)) +
            OT (G (a + k)) (P (a + k)) (G (a + k + 1)) (P (a + k + 1))) := add_le_add le_rfl this
      _ = _ := (add_assoc _ _ _).symm
      _ ≤ _ := add_le_add ih le_rfl

/-! ### Runs along an instance -/

theorem Prop53Sim.run_snoc (z : FracAlg) (a : Finset Node) (rest : List (Finset Node)) (x : Finset Node) :
    run z ((a :: rest) ++ [x]) = block z (run z (a :: rest)) x := by
  simp [run, List.foldl_append]

theorem Prop53Sim.run_hist (z : FracAlg) (I : Instance) (t : ℕ) : run z (I.hist t) = stI z I t := by
  induction t with
  | zero => simp [Instance.hist, run, stI]
  | succ t ih =>
    have e : I.hist (t + 1) = I.hist t ++ [I.layer (t + 1)] := by
      simp [Instance.hist, List.range_succ]
    rw [e, stI, ← ih]
    cases h : I.hist t with
    | nil => simp [Instance.hist] at h
    | cons a rest => exact run_snoc z a rest _

theorem Prop53Sim.main (w : ℕ) (z : FracAlg) (hz : z.ValidElem w) : ∀ I : Instance, I.WidthLe w →
    ∃ J : Instance, (J.Elementary ∧ J.WidthLe w ∧ J.depth ≤ I.depth ∧ z.ForksPositive J ∧
      (yAlg z).Cost I ≤ z.Cost J) ∧
      ∀ t ≤ I.len, IsDist (I.layer t) ((yAlg z).dist (I.hist t)) := by
  classical
  intro I hI
  set D := I.depth
  have hLD : ∀ t ≤ I.len, ∀ v ∈ I.layer t, v.length ≤ D := fun t ht v hv =>
    (Finset.le_sup (f := List.length) hv).trans
      (Finset.le_sup (f := fun t => (I.layer t).sup List.length)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ht)))
  have hst : ∀ t ≤ I.len, Good z w D (stI z I t).1 (cut (I.layer t) (stI z I t).2.1) ∧
      Cons (I.layer t) (stI z I t).2.1 ∧ (stI z I t).2.2 = I.layer t ∧
      (∀ c ∈ cut (I.layer t) (stI z I t).2.1, c ∉ I.layer t →
        ¬ 0 < z.dist (stI z I t).1 c) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hC : Cons (I.layer 0) (fun v => v.length) :=
        ⟨fun _ _ => le_rfl, fun v hv u hu h => by
          simp only [List.take_length] at h ⊢
          exact (I.isLayer 0 (Nat.zero_le _) v hv u hu h).symm⟩
      refine ⟨?_, hC, rfl, ?_⟩
      · show Good z w D [I.layer 0] (cut (I.layer 0) fun v => v.length)
        rw [cut_length]
        exact Good.single _ ⟨I.isLayer 0 (Nat.zero_le _), I.nonempty 0 (Nat.zero_le _),
          hI 0 (Nat.zero_le _), hLD 0 (Nat.zero_le _)⟩
      · intro c hc hcL
        have hc' : c ∈ cut (I.layer 0) fun v => v.length := hc
        rw [cut_length] at hc'
        exact absurd hc' hcL
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2, h3, _⟩ := ih (by omega)
      have e : stI z I (t + 1) =
          block z ((stI z I t).1, (stI z I t).2.1, I.layer t) (I.layer (t + 1)) := by
        rw [← h3]; rfl
      obtain ⟨g1, g2, g3, _, g5⟩ := block_spec z h1 h2 (I.nonempty _ ht) (hI _ ht) (hLD _ ht)
        (I.mono t (by omega))
      rw [e]; exact ⟨g1, g2, g3, g5⟩
  have hpre1 : ∀ t < I.len, (stI z I t).1 <+: (stI z I (t + 1)).1 := by
    intro t ht
    obtain ⟨h1, h2, h3, _⟩ := hst t ht.le
    have e : stI z I (t + 1) =
        block z ((stI z I t).1, (stI z I t).2.1, I.layer t) (I.layer (t + 1)) := by
      rw [← h3]; rfl
    rw [e]
    exact (block_spec z h1 h2 (I.nonempty _ ht) (hI _ ht) (hLD _ ht) (I.mono t ht)).2.2.2.1
  have hpre : ∀ t k, t + k ≤ I.len → (stI z I t).1 <+: (stI z I (t + k)).1 := by
    intro t k
    induction k with
    | zero => intro _; exact List.prefix_refl _
    | succ k ih => intro h; exact (ih (by omega)).trans (hpre1 (t + k) (by omega))
  obtain ⟨H, hH⟩ : ∃ H, (stI z I I.len).1 = H := ⟨_, rfl⟩
  obtain ⟨hne, -, hok, hstep⟩ := (hH ▸ (hst I.len le_rfl).1 :
    Good z w D H (cut (I.layer I.len) (stI z I I.len).2.1)).facts
  have h0 : H.getD 0 ∅ = {[]} := by
    have hp := hpre 0 I.len (by omega)
    rw [Nat.zero_add] at hp
    obtain ⟨tl, htl⟩ := hp
    rw [← hH, ← htl]
    show ([I.layer 0] ++ tl).getD 0 ∅ = {[]}
    simp [I.layer_zero]
  let J := mkInst w D H hne h0 hok (fun s hs => (hstep s hs).1)
  have hJlayer : ∀ s (hs : s < H.length), J.layer s = H[s] := fun s hs => getD_eq hs
  have hJhist : ∀ s < H.length, J.hist s = H.take (s + 1) := fun s hs => mkInst_hist hs
  have hJel : J.Elementary := fun t ht => by
    change t < H.length - 1 at ht
    rw [hJlayer t (by omega), hJlayer (t + 1) (by omega)]
    exact (hstep t (by omega)).1
  have hJw : J.WidthLe w := fun t ht => by
    change t ≤ H.length - 1 at ht
    have := List.length_pos_iff.2 hne
    rw [hJlayer t (by omega)]
    exact (hok t _).2.2.1
  have hJd : J.depth ≤ D := by
    apply Finset.sup_le; intro t ht; apply Finset.sup_le; intro c hc
    have ht' : t < H.length := by
      have h1 := Finset.mem_range.1 ht
      change t < H.length - 1 + 1 at h1
      have := List.length_pos_iff.2 hne
      omega
    rw [hJlayer t ht'] at hc
    exact (hok t ht').2.2.2 c hc
  have hJfp : z.ForksPositive J := fun t ht ℓ hℓ hℓ' hex => by
    change t < H.length - 1 at ht
    rw [hJlayer t (by omega)] at hℓ
    rw [hJlayer (t + 1) (by omega)] at hℓ' hex
    rw [hJhist t (by omega)]
    exact (hstep t (by omega)).2 ℓ hℓ hℓ' hex
  have hb : ∀ t ≤ I.len, (stI z I t).1.length - 1 ≤ J.len ∧
      J.hist ((stI z I t).1.length - 1) = (stI z I t).1 ∧
      J.layer ((stI z I t).1.length - 1) = cut (I.layer t) (stI z I t).2.1 := by
    intro t ht
    have hp : (stI z I t).1 <+: H := by
      have := hpre t (I.len - t) (by omega)
      rwa [Nat.add_sub_cancel' ht, hH] at this
    obtain ⟨gne, glast, -, -⟩ := (hst t ht).1.facts
    have gpos : 0 < (stI z I t).1.length := List.length_pos_iff.2 gne
    have gle := hp.length_le
    refine ⟨by change _ ≤ H.length - 1; omega, ?_, ?_⟩
    · rw [hJhist _ (by omega), Nat.sub_add_cancel gpos]
      exact (List.prefix_iff_eq_take.1 hp).symm
    · rw [hJlayer _ (by omega), ← hp.getElem (by omega)]
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at glast
      exact Option.some.inj glast
  have hdist : ∀ t ≤ I.len,
      IsDist (cut (I.layer t) (stI z I t).2.1) (z.dist (stI z I t).1) := by
    intro t ht
    obtain ⟨b1, b2, b3⟩ := hb t ht
    have := hz J hJel hJw _ b1
    rwa [b2, b3] at this
  have hy : ∀ t, (yAlg z).dist (I.hist t) = fun ℓ =>
      if ℓ ∈ (stI z I t).2.2 ∧ ℓ ∈ cut (stI z I t).2.2 (stI z I t).2.1 then
        z.dist (stI z I t).1 ℓ else 0 := by
    intro t; simp only [yAlg, run_hist]
  have hcfg : ∀ t ≤ I.len, ∀ u, cfg (I.layer t) ((yAlg z).dist (I.hist t)) u =
      cfg (cut (I.layer t) (stI z I t).2.1) (z.dist (stI z I t).1) u := by
    intro t ht u
    rw [hy t, (hst t ht).2.2.1]
    exact restrict_cfg _ _ _ (hdist t ht).1 (hst t ht).2.2.2 u
  have hyd : ∀ t ≤ I.len, IsDist (I.layer t) ((yAlg z).dist (I.hist t)) := by
    intro t ht
    refine ⟨fun ℓ _ => ?_, ?_⟩
    · rw [hy t]
      dsimp only
      split_ifs with h
      · rw [(hst t ht).2.2.1] at h; exact (hdist t ht).1 ℓ h.2
      · exact le_rfl
    · rw [← cfg_root, hcfg t ht, cfg_root]; exact (hdist t ht).2
  have hcost : ∀ t ≤ I.len, ∑ s ∈ Finset.range t,
      OT (I.layer s) ((yAlg z).dist (I.hist s)) (I.layer (s + 1))
        ((yAlg z).dist (I.hist (s + 1))) ≤
      ∑ s ∈ Finset.range ((stI z I t).1.length - 1),
        OT (J.layer s) (z.dist (J.hist s)) (J.layer (s + 1)) (z.dist (J.hist (s + 1))) := by
    intro t
    induction t with
    | zero => intro _; simp [stI, init]
    | succ t ih =>
      intro ht
      rw [Finset.sum_range_succ]
      have hle : (stI z I t).1.length - 1 ≤ (stI z I (t + 1)).1.length - 1 := by
        have := (hpre1 t (by omega)).length_le; omega
      have key := tele J.layer (fun s => z.dist (J.hist s)) ((stI z I t).1.length - 1)
        ((stI z I (t + 1)).1.length - 1 - ((stI z I t).1.length - 1))
      rw [Nat.add_sub_cancel' hle] at key
      have hOT : OT (I.layer t) ((yAlg z).dist (I.hist t)) (I.layer (t + 1))
          ((yAlg z).dist (I.hist (t + 1))) ≤
          OT (J.layer ((stI z I t).1.length - 1)) (z.dist (J.hist ((stI z I t).1.length - 1)))
            (J.layer ((stI z I (t + 1)).1.length - 1))
            (z.dist (J.hist ((stI z I (t + 1)).1.length - 1))) := by
        rw [(hb t (by omega)).2.1, (hb t (by omega)).2.2, (hb (t + 1) ht).2.1,
          (hb (t + 1) ht).2.2]
        exact OT_le_of_cfg_eq _ _ _ _ _ _ _ _ (hcfg t (by omega)) (hcfg (t + 1) ht)
      exact (add_le_add (ih (by omega)) hOT).trans key
  refine ⟨J, ⟨hJel, hJw, hJd, hJfp, ?_⟩, hyd⟩
  unfold FracAlg.Cost
  have := hcost I.len le_rfl
  rw [hH] at this
  exact this

theorem prop53_simulation (w : ℕ) (z : FracAlg) (hz : z.ValidElem w) :
    ∃ y : FracAlg, y.ValidW w ∧ ∀ I : Instance, I.WidthLe w →
      ∃ J : Instance, J.Elementary ∧ J.WidthLe w ∧ J.depth ≤ I.depth ∧ z.ForksPositive J ∧
        y.Cost I ≤ z.Cost J := by
  refine ⟨Prop53Sim.yAlg z, fun I hI => (Prop53Sim.main w z hz I hI).choose_spec.2, fun I hI => ?_⟩
  obtain ⟨J, hJ, -⟩ := Prop53Sim.main w z hz I hI
  exact ⟨J, hJ⟩

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
