module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a P3, the centre leaves, a star leaf moves beside another leaf, w moves along a

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1306 (`path3_bad_starSide`, `HypercubeUPath3StarSide.lean`).  Path `x = flipR y a`, `y`,
`z = flipR y b`; the endpoint stays (`hE`), the centre moves along `e ∉ {a, b}` (`hC`), a leaf of the
nice star `x, z, w = flipR y e` moves along `b` or `e` (`hL`).  The leaf at `x` moving along `b` gives
`Q1 = {p = flipR (flipR y a) b, z, w}` (`p, z` adjacent, `z, w` at distance 2, `p, w` at distance 3).
`hW` is the rule's answer for the robot at `w` in `Q1` (frame `1`): the robot at `w` moves along `a` (to `flipR (flipR y e) a`, Q1-shaped again).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWA` | PROVED (conditional on the stated rule answers) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWA

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A vertex of the `d`-dimensional hypercube, as a word of length `d` over `Bool`.
Each coordinate `l : Fin d` gives the `l`th bit of the vertex. -/
abbrev waWord (d : ℕ) := Fin d → Bool
/-- An ordered triple of vertices of the `d`-dimensional hypercube.
The components are written `s.1`, `s.2.1` and `s.2.2`. -/
abbrev waTriple (d : ℕ) := waWord d × waWord d × waWord d

/-- Flipping the coordinate `i` of `x` twice returns `x`.
Flipping the same coordinate again undoes the first flip, at every coordinate `l`. -/
private theorem wa_flip_flip {d : ℕ} (x : waWord d) (i : Fin d) :
    flipR (flipR x i) i = x := by
  funext l
  by_cases h : l = i
  · subst l
    cases hx : x i <;> simp [flipR, hx]
  · cases hx : x l <;> simp [flipR, h, hx]

/-- Flipping coordinates `i` and `j` of `x` commutes.
The result does not depend on whether `i` or `j` is flipped first. -/
private theorem wa_flip_comm {d : ℕ} (x : waWord d) (i j : Fin d) :
    flipR (flipR x i) j = flipR (flipR x j) i := by
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    cases hx : x l <;> simp [flipR, hi, hj, hx]

/-- Flipping the coordinate `i` of `x` changes the word.
The flipped word differs from `x` at the coordinate `i` itself. -/
private theorem wa_flip_ne {d : ℕ} (x : waWord d) (i : Fin d) :
    flipR x i ≠ x := by
  intro h
  have h' := congrFun h i
  cases hx : x i <;> simp [flipR, hx] at h'

/-- Flipping `x` is injective in the flipped coordinate.
If flipping `i` and flipping `j` give the same word, then `i = j`. -/
private theorem wa_flip_injective {d : ℕ} (x : waWord d) :
    Function.Injective (flipR x) := by
  intro i j h
  by_contra hij
  have h' := congrFun h i
  cases hx : x i <;> simp [flipR, hx, hij] at h'

/-- `y` is near `x`: `y` is obtained from `x` by flipping exactly one coordinate.
The witness `i` is the coordinate flipped to go from `x` to `y`. -/
def waNear {d : ℕ} (x y : waWord d) : Prop :=
  ∃ i, y = flipR x i

/-- `y` is at two flips from `x`: `y` is obtained from `x` by flipping two distinct coordinates.
The witnesses `i` and `j` satisfy `i ≠ j`, and `y = flipR (flipR x i) j`. -/
def waTwo {d : ℕ} (x y : waWord d) : Prop :=
  ∃ i j, i ≠ j ∧ y = flipR (flipR x i) j

/-- Nearness is symmetric.
If `h : waNear x y`, witnessed by a flip of one coordinate, then `waNear y x` with the same coordinate. -/
private theorem wa_near_symm {d : ℕ} {x y : waWord d} (h : waNear x y) :
    waNear y x := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (wa_flip_flip x i).symm⟩

/-- Being at two flips is symmetric.
If `h : waTwo x y`, witnessed by flips of distinct coordinates `i` and `j`, then `waTwo y x` with the flips in the opposite order. -/
private theorem wa_two_symm {d : ℕ} {x y : waWord d} (h : waTwo x y) :
    waTwo y x := by
  obtain ⟨i, j, hij, rfl⟩ := h
  exact ⟨j, i, hij.symm, by rw [wa_flip_flip, wa_flip_flip]⟩

/-- A word at two distinct flips from `x` is different from `x`.
If `h : waTwo x y`, witnessed by distinct coordinates `i` and `j`, then `x ≠ y`. -/
private theorem wa_two_ne {d : ℕ} {x y : waWord d} (h : waTwo x y) :
    x ≠ y := by
  obtain ⟨i, j, hij, rfl⟩ := h
  intro he
  have h' := congrFun he i
  cases hx : x i <;> simp [flipR, hx, hij] at h'

/-- A word at two distinct flips from `x` is not near `x`.
If `h : waTwo x y`, witnessed by distinct coordinates `i` and `j`, then `y` is not a single flip of `x`. -/
private theorem wa_two_not_near {d : ℕ} {x y : waWord d} (h : waTwo x y) :
    ¬ waNear x y := by
  obtain ⟨i, j, hij, rfl⟩ := h
  rintro ⟨l, hl⟩
  by_cases hil : i = l
  · subst l
    exact wa_flip_ne (flipR x i) j hl
  · have h' := congrFun hl i
    cases hx : x i <;> simp [flipR, hx, hij, hil] at h'

/-- A word at three distinct flips from `x` is not near `x`.
If `hij`, `hik` and `hjk` say `i`, `j` and `k` are pairwise distinct, then `flipR (flipR (flipR x i) j) k` is not a single flip of `x`. -/
private theorem wa_three_not_near {d : ℕ} (x : waWord d) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ waNear x (flipR (flipR (flipR x i) j) k) := by
  rintro ⟨l, hl⟩
  by_cases hil : i = l
  · subst l
    have h' := congrFun hl j
    cases hx : x j <;> simp [flipR, hx, hij.symm, hjk] at h'
  · have h' := congrFun hl i
    cases hx : x i <;> simp [flipR, hx, hij, hik, hil] at h'

/-- Two distinct single flips of `x` are at two flips from each other.
If `h : i ≠ j`, then `flipR x j` is at two flips from `flipR x i`, witnessed by the coordinates `i` and `j`. -/
private theorem wa_two_leaves {d : ℕ} (x : waWord d) {i j : Fin d} (h : i ≠ j) :
    waTwo (flipR x i) (flipR x j) :=
  ⟨i, j, h, by rw [wa_flip_flip]⟩

/-- A permutation sending two distinct coordinates to two distinct coordinates.
If `hab : a ≠ b` and `hij : i ≠ j`, there is `π : Equiv.Perm (Fin d)` with `π a = i` and `π b = j`. -/
private theorem wa_perm_two {d : ℕ} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j := by
  let σ := Equiv.swap a i
  have ha : σ a = i := by simp [σ]
  have hb : i ≠ σ b := fun h => hab (σ.injective (ha.trans h))
  refine ⟨σ.trans (Equiv.swap (σ b) j), ?_, ?_⟩
  · change Equiv.swap (σ b) j (σ a) = i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb hij
  · change Equiv.swap (σ b) j (σ b) = j
    simp

/-- A permutation sending three distinct coordinates to three distinct coordinates.
If `a`, `b` and `e` are pairwise distinct (`hab`, `hae`, `hbe`) and `i`, `j` and `k` are pairwise distinct (`hij`, `hik`, `hjk`), there is `π : Equiv.Perm (Fin d)` with `π a = i`, `π b = j` and `π e = k`. -/
private theorem wa_perm_three {d : ℕ} {a b e i j k : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j ∧ π e = k := by
  obtain ⟨σ, ha, hb⟩ := wa_perm_two hab hij
  have hi : i ≠ σ e := fun h => hae (σ.injective (ha.trans h))
  have hj : j ≠ σ e := fun h => hbe (σ.injective (hb.trans h))
  refine ⟨σ.trans (Equiv.swap (σ e) k), ?_, ?_, ?_⟩
  · change Equiv.swap (σ e) k (σ a) = i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hi hik
  · change Equiv.swap (σ e) k (σ b) = j
    rw [hb]
    exact Equiv.swap_apply_of_ne_of_ne hj hjk
  · change Equiv.swap (σ e) k (σ e) = k
    simp

/-- The coordinatewise xor transport from the base `y` to the target `o`, under the permutation `π`.
At coordinate `l`, `waMap o y π x` xors `o l` with the xor of `y` and `x` read at `π.symm l`; it sends `y` to `o` and carries a flip of `x` at `i` to a flip at `π i` (see `wa_map_origin` and `wa_map_flip`). -/
def waMap {d : ℕ} (o y : waWord d) (π : Equiv.Perm (Fin d)) (x : waWord d) :
    waWord d :=
  fun l => xor (o l) (xor (y (π.symm l)) (x (π.symm l)))

/-- `waMap o y π` sends its base `y` to the target `o`.
The xor of `y` with itself cancels at every coordinate, leaving `o`. -/
private theorem wa_map_origin {d : ℕ} (o y : waWord d) (π : Equiv.Perm (Fin d)) :
    waMap o y π y = o := by
  funext l
  cases ho : o l <;> cases hy : y (π.symm l) <;> simp [waMap, ho, hy]

/-- `waMap` commutes with flipping, transporting the flipped coordinate by `π`.
Mapping `flipR x i` gives `flipR (waMap o y π x) (π i)`. -/
private theorem wa_map_flip {d : ℕ} (o y : waWord d) (π : Equiv.Perm (Fin d))
    (x : waWord d) (i : Fin d) :
    waMap o y π (flipR x i) = flipR (waMap o y π x) (π i) := by
  funext l
  have h : π.symm l = i ↔ l = π i := Equiv.symm_apply_eq π
  by_cases hl : l = π i
  · subst l
    cases ho : o (π i) <;> cases hy : y i <;> cases hx : x i <;>
      simp [waMap, flipR, ho, hy, hx]
  · simp [waMap, flipR, h, hl]

/-- `waMap` commutes with framing.
Framing the mapped word `waMap o y π p` under `π` against `z` gives `waMap o y π (hframe p 1 z)`, the image under `waMap` of framing `p` under the identity permutation `1` against `z`. -/
private theorem wa_map_frame {d : ℕ} (o y p z : waWord d) (π : Equiv.Perm (Fin d)) :
    hframe (waMap o y π p) π z = waMap o y π (hframe p 1 z) := by
  funext l
  change xor (xor (o l) (xor (y (π.symm l)) (p (π.symm l)))) (z (π.symm l)) =
    xor (o l) (xor (y (π.symm l)) (xor (p (π.symm l)) (z (π.symm l))))
  cases ho : o l <;> cases hy : y (π.symm l) <;> cases hp : p (π.symm l) <;>
    cases hz : z (π.symm l) <;> rfl

/-- For fixed `o`, `y` and `π`, `waMap o y π` is injective in its word argument.
If `waMap o y π x = waMap o y π z`, then `x = z`. -/
private theorem wa_map_injective {d : ℕ} (o y : waWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (waMap o y π) := by
  intro x z h
  funext l
  have hl := congrFun h (π l)
  simp only [waMap, Equiv.symm_apply_apply] at hl
  cases ho : o (π l) <;> cases hy : y l <;> cases hx : x l <;> cases hz : z l <;>
    simp_all

/-- Occupancy in a view is `1` exactly when some entry of `c` matches the frame.
`hview .none c p π z` is `1` if `∃ r, c r = hframe p π z`, and `0` otherwise. -/
private theorem wa_view_occ {d k : ℕ} (c : Fin k → waWord d) (p : waWord d)
    (π : Equiv.Perm (Fin d)) (z : waWord d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- Occurrence in the triple vector `![x, q, r]` is one of the three components.
Some `n : Fin 3` has `![x, q, r] n = v` if and only if `x = v ∨ q = v ∨ r = v`. -/
private theorem wa_vector_occ {d : ℕ} (x q r v : waWord d) :
    (∃ n : Fin 3, (![x, q, r] : Fin 3 → waWord d) n = v) ↔
      x = v ∨ q = v ∨ r = v := by
  constructor
  · rintro ⟨n, hn⟩
    fin_cases n
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)
    · exact Or.inr (Or.inr hn)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- The arrival from `x` under `π` for an answer `m : Option (Fin d)`.
`waArrival x π none = x` (stay), and `waArrival x π (some i) = flipR x (π i)` (flip the coordinate `π i`). -/
def waArrival {d : ℕ} (x : waWord d) (π : Equiv.Perm (Fin d)) :
    Option (Fin d) → waWord d
  | none => x
  | some i => flipR x (π i)

/-- The destination `hdest x π m` of `x` under the frame `π` for the rule answer `m` is `waArrival x π m`: `x` itself when `m` is `none`, and `flipR x (π i)` when `m` is `some i`. -/
private theorem wa_arrival {d : ℕ} (x : waWord d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) : hdest x π m = waArrival x π m := by
  cases m with
  | none => rfl
  | some i =>
    funext l
    simp [hdest, hframe, unitW, waArrival, flipR, Equiv.symm_apply_eq]

/-- The destination of the first component `s.1` of the triple `s` under the rule `u`, in the `.none` view of `![s.1, s.2.1, s.2.2]` framed by `π` at `s.1`, computed with `hdest`. -/
def waDest {d : ℕ} (u : HRule) (s : waTriple d) (π : Equiv.Perm (Fin d)) :
    waWord d :=
  hdest s.1 π (u.move d (hview .none ![s.1, s.2.1, s.2.2] s.1 π))

/-- Transport of a rule answer along `waMap o y π`. If `hv` sends the base word `p` to `x` and `hs` says that membership of a word `v` among `x`, `q` and `r` is equivalent to membership of `v` among the mapped words `waMap o y π c₀`, `waMap o y π c₁` and `waMap o y π c₂`, and `hm` gives the rule answer `m` for `u` at `p` in the identity-framed view of `![c₀, c₁, c₂]`, then the destination of `(x, q, r)` under `π` is `waArrival x π m`. -/
private theorem wa_read {d : ℕ} (u : HRule) (o y : waWord d) (π : Equiv.Perm (Fin d))
    (x q r p c₀ c₁ c₂ : waWord d) (hv : waMap o y π p = x)
    (hs : ∀ v, (x = v ∨ q = v ∨ r = v) ↔
      (waMap o y π c₀ = v ∨ waMap o y π c₁ = v ∨ waMap o y π c₂ = v))
    {m : Option (Fin d)} (hm : u.move d (hview .none ![c₀, c₁, c₂] p 1) = m) :
    waDest u (x, q, r) π = waArrival x π m := by
  have he : hview .none ![x, q, r] x π = hview .none ![c₀, c₁, c₂] p 1 := by
    funext ζ
    rw [wa_view_occ, wa_view_occ]
    apply if_congr _ rfl rfl
    have hf : hframe x π ζ = waMap o y π (hframe p 1 ζ) := by
      rw [← hv]
      exact wa_map_frame o y p ζ π
    rw [wa_vector_occ, wa_vector_occ, hf, hs]
    simp only [(wa_map_injective o y π).eq_iff]
  change hdest x π (u.move d (hview .none ![x, q, r] x π)) = _
  rw [he, hm, wa_arrival]

/-- Swapping the last two components of the triple does not change the destination of the first component: `waDest u (x, q, r) π = waDest u (x, r, q) π`, because the `.none` view records only which words occur, not their order. -/
private theorem wa_swap_tail {d : ℕ} (u : HRule) (x q r : waWord d)
    (π : Equiv.Perm (Fin d)) : waDest u (x, q, r) π = waDest u (x, r, q) π := by
  have he : hview .none ![x, q, r] x π = hview .none ![x, r, q] x π := by
    funext ζ
    rw [wa_view_occ, wa_view_occ]
    apply if_congr _ rfl rfl
    rw [wa_vector_occ, wa_vector_occ]
    tauto
  simp only [waDest, he]

/-- The destination of the first component of `s` under `u` and `π` is either `s.1` itself or near it (`waNear s.1 (waDest u s π)`), i.e. a single flip of `s.1`. -/
private theorem wa_stay_or_flip {d : ℕ} (u : HRule) (s : waTriple d)
    (π : Equiv.Perm (Fin d)) :
    waDest u s π = s.1 ∨ waNear s.1 (waDest u s π) := by
  unfold waDest
  rw [wa_arrival]
  cases u.move d (hview .none ![s.1, s.2.1, s.2.2] s.1 π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, rfl⟩

/-- A bundle of rule answers for `u` about a base word `y` and pairwise distinct coordinates `a`, `b` and `e` (with `ab`, `ea` and `eb`), where `j` is `b` or `e` (`hj`). The fields record, in identity frames: `endpoint` says the robot at `flipR y a` in `![flipR y a, y, flipR y b]` stays (`none`); `centre` says the robot at `y` in that triple moves along `e`; `leaf` says the robot at `flipR y a` in `![flipR y a, flipR y b, flipR y e]` moves along `j`; and `far` says the robot at `flipR y e` in `![flipR (flipR y a) b, flipR y b, flipR y e]` moves along `a`. -/
structure waRules {d : ℕ} (u : HRule) where
  y : waWord d
  a : Fin d
  b : Fin d
  e : Fin d
  j : Fin d
  ab : a ≠ b
  ea : e ≠ a
  eb : e ≠ b
  hj : j = b ∨ j = e
  endpoint : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none
  centre : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e
  leaf : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j
  far : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) =
    some a

/-- The rule answer of `u` for the robot at `flipR (flipR R.y R.a) R.b`, in the identity-framed `.none` view of `![flipR (flipR R.y R.a) R.b, flipR R.y R.b, flipR R.y R.e]` at that word. -/
def waP {d : ℕ} {u : HRule} (R : waRules (d := d) u) : Option (Fin d) :=
  u.move d (hview .none ![flipR (flipR R.y R.a) R.b, flipR R.y R.b, flipR R.y R.e]
    (flipR (flipR R.y R.a) R.b) 1)

/-- The rule answer of `u` for the robot at `R.y`, in the identity-framed `.none` view of `![R.y, flipR (flipR R.y R.a) R.b, R.y]` at `R.y`. -/
def waD {d : ℕ} {u : HRule} (R : waRules (d := d) u) : Option (Fin d) :=
  u.move d (hview .none ![R.y, flipR (flipR R.y R.a) R.b, R.y] R.y 1)

/-- The property that `waD R` is `some R.a` or `some R.b`: the answer recorded by `waD` is one of the two coordinates `R.a` and `R.b`. -/
def waMid {d : ℕ} {u : HRule} (R : waRules (d := d) u) : Prop :=
  waD R = some R.a ∨ waD R = some R.b

/-- Given `hij : i ≠ j`, there is a frame `π` under which the endpoint `flipR o i` stays put: `waDest u (flipR o i, o, flipR o j) π = flipR o i`. -/
private theorem wa_end {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (o : waWord d) {i j : Fin d} (hij : i ≠ j) :
    ∃ π, waDest u (flipR o i, o, flipR o j) π = flipR o i := by
  obtain ⟨π, ha, hb⟩ := wa_perm_two R.ab hij
  refine ⟨π, wa_read u o R.y π _ _ _ _ _ _ _ ?_ ?_ R.endpoint⟩
  · simp only [wa_map_flip, wa_map_origin, ha]
  · intro v
    simp only [wa_map_flip, wa_map_origin, ha, hb]

/-- Given `hij : i ≠ j`, there is a coordinate `k` distinct from both `i` and `j` and a frame `π` under which the centre `o` moves to `flipR o k` from the triple `(o, flipR o i, flipR o j)`. -/
private theorem wa_centre {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (o : waWord d) {i j : Fin d} (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∃ π, waDest u (o, flipR o i, flipR o j) π = flipR o k := by
  obtain ⟨π, ha, hb⟩ := wa_perm_two R.ab hij
  refine ⟨π R.e, ?_, ?_, π, wa_read u o R.y π _ _ _ _ _ _ _ ?_ ?_ R.centre⟩
  · intro h
    exact R.ea (π.injective (h.trans ha.symm))
  · intro h
    exact R.eb (π.injective (h.trans hb.symm))
  · exact wa_map_origin o R.y π
  · intro v
    simp only [wa_map_flip, wa_map_origin, ha, hb]
    tauto

/-- Given pairwise distinct `i`, `j` and `k` (`hij`, `hik` and `hjk`), there is a frame `π` with `π R.b = j` and `π R.e = k` under which the leaf `flipR o i` moves to `flipR (flipR o i) (π R.j)` from the triple `(flipR o i, flipR o j, flipR o k)`. -/
private theorem wa_leaf_ordered {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (o : waWord d) {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π, π R.b = j ∧ π R.e = k ∧
      waDest u (flipR o i, flipR o j, flipR o k) π = flipR (flipR o i) (π R.j) := by
  obtain ⟨π, ha, hb, he⟩ := wa_perm_three R.ab R.ea.symm R.eb.symm hij hik hjk
  refine ⟨π, hb, he, wa_read u o R.y π _ _ _ _ _ _ _ ?_ ?_ R.leaf⟩
  · simp only [wa_map_flip, wa_map_origin, ha]
  · intro v
    simp only [wa_map_flip, wa_map_origin, ha, hb, he]

/-- Given pairwise distinct coordinates `i`, `j` and `k` (`hij`, `hik` and `hjk`), there is a frame `π` under which the leaf `flipR o i` moves to `flipR (flipR o i) k` from the triple `(flipR o i, flipR o j, flipR o k)`. This is `wa_leaf_ordered` with the second and third components swapped when `R.j = R.b`, and with `R.j = R.e` directly. -/
private theorem wa_leaf_third {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (o : waWord d) {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π, waDest u (flipR o i, flipR o j, flipR o k) π = flipR (flipR o i) k := by
  rcases R.hj with h | h
  · obtain ⟨π, hb, _, hm⟩ := wa_leaf_ordered R o hik hij hjk.symm
    rw [h, hb] at hm
    exact ⟨π, (wa_swap_tail u _ _ _ π).trans hm⟩
  · obtain ⟨π, _, he, hm⟩ := wa_leaf_ordered R o hij hik hjk
    rw [h, he] at hm
    exact ⟨π, hm⟩

/-- Given pairwise distinct coordinates `i`, `j` and `k` (`hij`, `hik` and `hjk`), there is a frame `π` under which the first component `flipR o k` moves to `flipR (flipR o k) i` from the triple `(flipR o k, flipR o j, flipR (flipR o i) j)`. This transports `R.far`, the rule answer for the robot at `flipR R.y R.e` in the `Q1` triple. -/
private theorem wa_q_far {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (o : waWord d) {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π, waDest u (flipR o k, flipR o j, flipR (flipR o i) j) π = flipR (flipR o k) i := by
  obtain ⟨π, ha, hb, he⟩ := wa_perm_three R.ab R.ea.symm R.eb.symm hij hik hjk
  have hm := wa_read u o R.y π (flipR o k) (flipR o j) (flipR (flipR o i) j)
    (flipR R.y R.e) (flipR (flipR R.y R.a) R.b) (flipR R.y R.b) (flipR R.y R.e)
    (by simp only [wa_map_flip, wa_map_origin, he])
    (by
      intro v
      simp only [wa_map_flip, wa_map_origin, ha, hb, he]
      tauto) R.far
  exact ⟨π, by simpa only [waArrival, ha] using hm⟩

/-- Given pairwise distinct coordinates `i`, `j` and `k` (`hij`, `hik` and `hjk`), there is a frame `π` with `π R.a = i` under which the first component `flipR (flipR o i) j` of the triple `(flipR (flipR o i) j, flipR o j, flipR o k)` moves to `waArrival (flipR (flipR o i) j) π (waP R)`. The destination is the transport of `waP R`, the rule answer recorded at `flipR (flipR R.y R.a) R.b`. -/
private theorem wa_q_near {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (o : waWord d) {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π, π R.a = i ∧
      waDest u (flipR (flipR o i) j, flipR o j, flipR o k) π =
        waArrival (flipR (flipR o i) j) π (waP R) := by
  obtain ⟨π, ha, hb, he⟩ := wa_perm_three R.ab R.ea.symm R.eb.symm hij hik hjk
  refine ⟨π, ha, wa_read u o R.y π _ _ _ _ _ _ _ ?_ ?_ (rfl : _ = waP R)⟩
  · simp only [wa_map_flip, wa_map_origin, ha, hb]
  · intro v
    simp only [wa_map_flip, wa_map_origin, ha, hb, he]

/-- Given `hij : i ≠ j` and `hs`, saying membership of a word among `x`, `q` and `r` is equivalent to membership among `x` and `flipR (flipR x i) j`, there is a frame `π` with `π R.a = i` and `π R.b = j` under which `waDest u (x, q, r) π = waArrival x π (waD R)`. The destination is the transport of `waD R`, the rule answer recorded at `R.y` in the doubled triple. -/
private theorem wa_pair {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (x q r : waWord d) {i j : Fin d} (hij : i ≠ j)
    (hs : ∀ v, (x = v ∨ q = v ∨ r = v) ↔ (x = v ∨ flipR (flipR x i) j = v)) :
    ∃ π, π R.a = i ∧ π R.b = j ∧ waDest u (x, q, r) π = waArrival x π (waD R) := by
  obtain ⟨π, ha, hb⟩ := wa_perm_two R.ab hij
  refine ⟨π, ha, hb, wa_read u x R.y π _ _ _ _ _ _ _ ?_ ?_ (rfl : _ = waD R)⟩
  · exact wa_map_origin x R.y π
  · intro v
    simp only [wa_map_flip, wa_map_origin, ha, hb]
    rw [hs]
    tauto

/-- The next triple after one round from `s` under `u` and frame `π`: the components rotate to `(s.2.1, s.2.2, waDest u s π)`, so the first two old components shift forward and the new third component is the destination of `s.1`. -/
def waNext {d : ℕ} (u : HRule) (s : waTriple d) (π : Equiv.Perm (Fin d)) :
    waTriple d :=
  (s.2.1, s.2.2, waDest u s π)

/-- The triple `s` is apart when its first component differs from at least one of the other two: `s.1 ≠ s.2.1 ∨ s.1 ≠ s.2.2`. It is the invariant that the first component is not coincident with both other components. -/
def waApart {d : ℕ} (s : waTriple d) : Prop :=
  s.1 ≠ s.2.1 ∨ s.1 ≠ s.2.2

/-- If the last two components differ (`h : q ≠ r`), then `(x, q, r)` is `waApart`, whatever `x` is: if `x = q` the second disjunct holds by `h`, and otherwise the first disjunct holds. -/
private theorem wa_apart_tail {d : ℕ} {x q r : waWord d} (h : q ≠ r) :
    waApart (x, q, r) := by
  by_cases hx : x = q
  · exact Or.inr (fun hr => h (hx.symm.trans hr))
  · exact Or.inl hx

/-- The robot slot active at time `t`: the element `⟨t % 3, _⟩ : Fin 3`, cycling through `0`, `1` and `2` as `t` increases. -/
def waSlot (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

open MobilityMatters.Schedule in
/-- The round schedule on `Fin 3` in which exactly one robot is active at each time `t`, namely `waSlot t`: `waSchedule t = {waSlot t}`. -/
def waSchedule : RoundSchedule (Fin 3) := fun t => {waSlot t}

open MobilityMatters.Schedule in
/-- The schedule `waSchedule` is allowed by `Models.axes_hypercube_rr.scheduler` for `Models.axes_hypercube_rr.order`: it is sequential (one active robot per round, each robot occurring) and round-robin with step `1`. -/
private theorem wa_schedule_ok :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order waSchedule := by
  show IsSequential waSchedule ∧ RoundRobin waSchedule
  refine ⟨⟨fun t => ⟨waSlot t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    change a ∈ ({waSlot (t * 3 + a.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change a.val = (t * 3 + a.val) % 3
    have := a.isLt
    omega
  · show ({waSlot t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    congr 1
    apply Fin.ext
    simp [waSlot, hj]

/-- The row index at time `t` of the robot `r : Fin 3`: `⟨(r.val + (3 - t % 3)) % 3, _⟩ : Fin 3`, shifted by `t % 3` so that `waSlot t` maps to index `0`. -/
def waIndex (t : ℕ) (r : Fin 3) : Fin 3 :=
  ⟨(r.val + (3 - t % 3)) % 3, Nat.mod_lt _ (by decide)⟩

/-- The robot active `n` rounds after time `t` has, at time `t`, the row index of `waSlot n`: `waIndex t (waSlot (t + n)) = waSlot n`. In particular, `waSlot t` itself is at index `0` at time `t`. -/
private theorem wa_index_slot (t n : ℕ) :
    waIndex t (waSlot (t + n)) = waSlot n := by
  apply Fin.ext
  change ((t + n) % 3 + (3 - t % 3)) % 3 = n % 3
  rw [Nat.add_mod t n 3]
  omega

private theorem wa_slot_cycle (t : ℕ) : waSlot (t + 3) = waSlot t := by
  apply Fin.ext
  change (t + 3) % 3 = t % 3
  omega

def waOrbit {d : ℕ} (u : HRule) (F : waTriple d → Equiv.Perm (Fin d))
    (s₀ : waTriple d) : ℕ → waTriple d
  | 0 => s₀
  | t + 1 => waNext u (waOrbit u F s₀ t) (F (waOrbit u F s₀ t))

private theorem wa_run {d : ℕ} (u : HRule) (hd : 1 ≤ d) (I : waTriple d → Prop)
    (s₀ : waTriple d) (h₀ : I s₀) (ha : ∀ s, I s → waApart s)
    (hs : ∀ s, I s → ∃ π, I (waNext u s π)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![s₀.1, s₀.2.1, s₀.2.2]⟩ := by
  classical
  have hs' : ∀ s, ∃ π, I s → I (waNext u s π) := by
    intro s
    by_cases h : I s
    · obtain ⟨π, hπ⟩ := hs s h
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨1, fun hh => (h hh).elim⟩
  choose F hF using hs'
  let orbit := waOrbit u F s₀
  have horbit (t : ℕ) : I (orbit t) := by
    induction t with
    | zero => exact h₀
    | succ t ih => exact hF (orbit t) ih
  let row : ℕ → Fin 3 → waWord d := fun t => ![(orbit t).1, (orbit t).2.1, (orbit t).2.2]
  let pos : ℕ → Fin 3 → waWord d := fun t r => row t (waIndex t r)
  have at₀ (t : ℕ) : pos t (waSlot t) = (orbit t).1 := by
    have h := wa_index_slot t 0
    rw [Nat.add_zero] at h
    change row t (waIndex t (waSlot t)) = _
    rw [h]
    rfl
  have at₁ (t : ℕ) : pos t (waSlot (t + 1)) = (orbit t).2.1 := by
    change row t (waIndex t (waSlot (t + 1))) = _
    rw [wa_index_slot]
    rfl
  have at₂ (t : ℕ) : pos t (waSlot (t + 2)) = (orbit t).2.2 := by
    change row t (waIndex t (waSlot (t + 2))) = _
    rw [wa_index_slot]
    rfl
  have hv (t : ℕ) :
      hview .none (pos t) (pos t (waSlot t)) (F (orbit t)) =
        hview .none (row t) (orbit t).1 (F (orbit t)) := by
    rw [at₀]
    funext ζ
    rw [wa_view_occ, wa_view_occ]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨waIndex t r, hr⟩
    · rintro ⟨r, hr⟩
      have hi : waSlot r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      refine ⟨waSlot (t + r.val), ?_⟩
      change row t (waIndex t (waSlot (t + r.val))) = _
      rw [wa_index_slot, hi]
      exact hr
  let run : HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, ![s₀.1, s₀.2.1, s₀.2.2]⟩ u :=
    { pos := pos
      active := waSchedule
      frame := fun t _ => F (orbit t)
      start := by
        funext r
        fin_cases r <;> rfl
      sched := wa_schedule_ok
      step_active := by
        intro t r hr
        have he : r = waSlot t := hr
        subst r
        change pos (t + 1) (waSlot t) =
          hdest (pos t (waSlot t)) (F (orbit t))
            (u.move d (hview .none (pos t) (pos t (waSlot t)) (F (orbit t))))
        rw [hv, at₀]
        have hc : waSlot ((t + 1) + 2) = waSlot t := wa_slot_cycle t
        have h := at₂ (t + 1)
        rw [hc] at h
        exact h
      step_idle := by
        intro t r hr
        have hn : r ≠ waSlot t := hr
        have hh : r = waSlot (t + 1) ∨ r = waSlot (t + 2) := by
          by_contra h
          have h₀' : r.val ≠ t % 3 := fun he => hn (Fin.ext he)
          have h₁' : r.val ≠ (t + 1) % 3 := fun he => h (Or.inl (Fin.ext he))
          have h₂' : r.val ≠ (t + 2) % 3 := fun he => h (Or.inr (Fin.ext he))
          have hrlt : r.val < 3 := r.isLt
          omega
        change pos (t + 1) r = pos t r
        rcases hh with h₁ | h₂
        · rw [h₁, at₀ (t + 1), at₁ t]; rfl
        · have he : waSlot (t + 2) = waSlot ((t + 1) + 1) := rfl
          rw [h₂, at₂ t, he, at₁ (t + 1)]; rfl }
  intro hsolves
  apply not_gathers_of_forall (pos := run.pos) _ (hsolves.2 run)
  intro t hg
  rcases ha (orbit t) (horbit t) with h | h
  · apply h
    have he := hg (waSlot t) (waSlot (t + 1))
    change pos t (waSlot t) = pos t (waSlot (t + 1)) at he
    rwa [at₀, at₁] at he
  · apply h
    have he := hg (waSlot t) (waSlot (t + 2))
    change pos t (waSlot t) = pos t (waSlot (t + 2)) at he
    rwa [at₀, at₂] at he

private theorem wa_avoid_one {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (hp : waP R ≠ some R.a) (x q r : waWord d)
    (hxr : x ≠ r) (h : waNear x q) (hqr : waNear q r ∨ waTwo q r) :
    ∃ π, waDest u (x, q, r) π ≠ q ∧ waDest u (x, q, r) π ≠ r := by
  obtain ⟨i, rfl⟩ := wa_near_symm h
  rcases hqr with hn | ht
  · obtain ⟨j, rfl⟩ := hn
    have hij : i ≠ j := fun he => hxr (congrArg (flipR q) he)
    obtain ⟨π, hm⟩ := wa_end R q hij
    refine ⟨π, ?_, ?_⟩
    · rw [hm]
      exact wa_flip_ne q i
    · rw [hm]
      exact hxr
  · obtain ⟨j, k, hjk, rfl⟩ := ht
    by_cases hij : i = j
    · subst i
      obtain ⟨l, hlj, hlk, π, hm⟩ := wa_centre R (flipR q j) hjk
      rw [wa_flip_flip] at hm
      refine ⟨π, ?_, ?_⟩
      · rw [hm]
        intro he
        exact hlj (wa_flip_injective (flipR q j) (he.trans (wa_flip_flip q j).symm))
      · rw [hm]
        exact fun he => hlk (wa_flip_injective (flipR q j) he)
    · by_cases hik : i = k
      · subst i
        obtain ⟨l, hlk, hlj, π, hm⟩ := wa_centre R (flipR q k) hjk.symm
        rw [wa_flip_flip, ← wa_flip_comm q j k] at hm
        refine ⟨π, ?_, ?_⟩
        · rw [hm]
          intro he
          exact hlk (wa_flip_injective (flipR q k) (he.trans (wa_flip_flip q k).symm))
        · rw [hm, wa_flip_comm q j k]
          exact fun he => hlj (wa_flip_injective (flipR q k) he)
      · obtain ⟨π, ha, hm⟩ := wa_q_near R (flipR q j) hij hik hjk
        have he : flipR (flipR (flipR q j) i) j = flipR q i := by
          rw [wa_flip_comm (flipR q j) i j, wa_flip_flip]
        rw [he, wa_flip_flip] at hm
        have hfar : ¬ waNear (flipR q i) (flipR (flipR q j) k) := by
          have hn := wa_three_not_near (flipR q i) hij hik hjk
          rwa [wa_flip_flip] at hn
        refine ⟨π, ?_, ?_⟩
        · rw [hm]
          cases hP : waP R with
          | none => exact wa_flip_ne q i
          | some l =>
            intro hx
            have hflip : flipR (flipR q i) (π l) = flipR (flipR q i) i :=
              hx.trans (wa_flip_flip q i).symm
            have hl : l = R.a := π.injective ((wa_flip_injective _ hflip).trans ha.symm)
            exact hp (hP.trans (congrArg some hl))
        · intro hx
          rcases wa_stay_or_flip u (flipR q i, q, flipR (flipR q j) k) π with hv | hv
          · exact hxr (hv.symm.trans hx)
          · rw [hx] at hv
            exact hfar hv

private theorem wa_pair_choice {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (x q r s : waWord d) (hxq : x ≠ q) (hnear : ¬ waNear x q)
    (hocc : ∀ v, (x = v ∨ r = v ∨ s = v) ↔ (x = v ∨ q = v)) :
    ∃ π, let v := waDest u (x, r, s) π
      v ≠ q ∧ (waMid R → waTwo x q → v ≠ x) ∧
        ((waMid R → ¬ waTwo x q) → ¬ waNear v q) := by
  by_cases htwo : waTwo x q
  · obtain ⟨i, j, hij, rfl⟩ := htwo
    obtain ⟨π, ha, hb, hm⟩ := wa_pair R x r s hij hocc
    refine ⟨π, ?_, ?_, ?_⟩
    · intro h
      rcases wa_stay_or_flip u (x, r, s) π with hv | hv
      · exact hxq (hv.symm.trans h)
      · rw [h] at hv
        exact hnear hv
    · intro hmid _
      rw [hm]
      rcases hmid with h | h
      · rw [h]
        exact wa_flip_ne _ _
      · rw [h]
        exact wa_flip_ne _ _
    · intro hmid
      have hnmid : ¬ waMid R := fun h => hmid h ⟨i, j, hij, rfl⟩
      rw [hm]
      cases hD : waD R with
      | none => exact hnear
      | some l =>
        have hi : π l ≠ i := fun he =>
          hnmid (Or.inl (hD.trans (congrArg some (π.injective (he.trans ha.symm)))))
        have hj : π l ≠ j := fun he =>
          hnmid (Or.inr (hD.trans (congrArg some (π.injective (he.trans hb.symm)))))
        have hn := wa_three_not_near (flipR x (π l)) hi hj hij
        rwa [wa_flip_flip] at hn
  · refine ⟨1, ?_, fun _ h => (htwo h).elim, ?_⟩
    · intro h
      rcases wa_stay_or_flip u (x, r, s) 1 with hv | hv
      · exact hxq (hv.symm.trans h)
      · rw [h] at hv
        exact hnear hv
    · intro _ h
      rcases wa_stay_or_flip u (x, r, s) 1 with hv | hv
      · rw [hv] at h
        exact hnear h
      · obtain ⟨i, hi⟩ := hv
        obtain ⟨j, hj⟩ := h
        rw [hi] at hj
        by_cases he : i = j
        · subst j
          rw [wa_flip_flip] at hj
          exact hxq hj.symm
        · exact htwo ⟨i, j, he, hj⟩

def waGuard {d : ℕ} (mid : Prop) (s : waTriple d) : Prop :=
  (s.1 = s.2.1 → ¬ waNear s.2.1 s.2.2) ∧
  (s.1 = s.2.2 → ¬ waNear s.2.1 s.2.2) ∧
  (s.2.1 = s.2.2 → s.1 ≠ s.2.1 ∧ ¬ waNear s.1 s.2.1 ∧ (mid → ¬ waTwo s.1 s.2.1))

private theorem wa_guard_apart {d : ℕ} {mid : Prop} {s : waTriple d}
    (h : waGuard mid s) : waApart s := by
  by_cases hq : s.1 = s.2.1
  · exact Or.inr (fun hr => (h.2.2 (hq.symm.trans hr)).1 hq)
  · exact Or.inl hq

private theorem wa_guard_step_distinct {d : ℕ} {mid : Prop} {q r v : waWord d}
    (hqr : q ≠ r) (hl : v = q → ¬ waNear q r)
    (hr : v = r → ¬ waNear q r ∧ (mid → ¬ waTwo q r)) :
    waGuard mid (q, r, v) := by
  refine ⟨fun h => (hqr h).elim, ?_, ?_⟩
  · intro h hn
    change q = v at h
    change waNear r v at hn
    rw [← h] at hn
    exact hl h.symm (wa_near_symm hn)
  · intro h
    exact ⟨hqr, (hr h.symm).1, (hr h.symm).2⟩

private theorem wa_guard_next {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (hp : waP R ≠ some R.a) (s : waTriple d) (hs : waGuard (waMid R) s) :
    ∃ π, waGuard (waMid R) (waNext u s π) := by
  obtain ⟨x, q, r⟩ := s
  by_cases hqr : q = r
  · subst r
    obtain ⟨hxq, hn, ht⟩ := hs.2.2 rfl
    obtain ⟨π, hv, _, hnext⟩ := wa_pair_choice R x q q q hxq hn (by intro v; tauto)
    refine ⟨π, ?_⟩
    change waGuard (waMid R) (q, q, waDest u (x, q, q) π)
    exact ⟨fun _ hn' => hnext ht (wa_near_symm hn'), fun h => (hv h.symm).elim,
      fun h => (hv h.symm).elim⟩
  · by_cases hxq : x = q
    · subst x
      have hn := hs.1 rfl
      obtain ⟨π, hv, _, _⟩ := wa_pair_choice R q r q r hqr hn (by intro v; tauto)
      exact ⟨π, wa_guard_step_distinct hqr (fun _ => hn) (fun h => (hv h).elim)⟩
    · by_cases hxr : x = r
      · subst x
        have hn := hs.2.1 rfl
        obtain ⟨π, hv, hm, _⟩ := wa_pair_choice R r q q r (fun h => hqr h.symm)
          (fun h => hn (wa_near_symm h)) (by intro v; tauto)
        exact ⟨π, wa_guard_step_distinct hqr (fun h => (hv h).elim)
          (fun h => ⟨hn, fun hmid ht => hm hmid (wa_two_symm ht) h⟩)⟩
      · by_cases ht : (waNear x q ∨ waNear x r) ∧ (waNear q r ∨ waTwo q r)
        · obtain ⟨hn | hn, hd⟩ := ht
          · obtain ⟨π, hl, hr⟩ := wa_avoid_one R hp x q r hxr hn hd
            exact ⟨π, wa_guard_step_distinct hqr (fun h => (hl h).elim)
              (fun h => (hr h).elim)⟩
          · obtain ⟨π, hr, hl⟩ := wa_avoid_one R hp x r q hxq hn
              (hd.elim (fun h => Or.inl (wa_near_symm h)) (fun h => Or.inr (wa_two_symm h)))
            rw [← wa_swap_tail u x q r π] at hr hl
            exact ⟨π, wa_guard_step_distinct hqr (fun h => (hl h).elim)
              (fun h => (hr h).elim)⟩
        · refine ⟨1, wa_guard_step_distinct hqr ?_ ?_⟩
          · intro h hn
            rcases wa_stay_or_flip u (x, q, r) 1 with hv | hv
            · exact hxq (hv.symm.trans h)
            · rw [h] at hv
              exact ht ⟨Or.inl hv, Or.inl hn⟩
          · intro h
            rcases wa_stay_or_flip u (x, q, r) 1 with hv | hv
            · exact (hxr (hv.symm.trans h)).elim
            · rw [h] at hv
              exact ⟨fun hn => ht ⟨Or.inr hv, Or.inl hn⟩,
                fun _ htwo => ht ⟨Or.inr hv, Or.inr htwo⟩⟩

def waHome {d : ℕ} (s : waTriple d) : Prop :=
  s.1 = s.2.2 ∧ waTwo s.1 s.2.1

inductive waReturns {d : ℕ} (u : HRule) : waTriple d → Prop
  | home {s} : waHome s → waReturns u s
  | step {s} (π : Equiv.Perm (Fin d)) : waApart s → waReturns u (waNext u s π) → waReturns u s

private theorem wa_prepend {d : ℕ} {u : HRule} {x q r v : waWord d}
    (π : Equiv.Perm (Fin d)) (h : waDest u (x, q, r) π = v)
    (ha : waApart (x, q, r)) (ht : waReturns u (q, r, v)) :
    waReturns u (x, q, r) :=
  .step π ha (by simpa only [waNext, h] using ht)

private theorem wa_return_q {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (hp : waP R = some R.a) (o : waWord d) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    waReturns u (flipR o k, flipR o j, flipR (flipR o i) j) := by
  obtain ⟨π, hw⟩ := wa_q_far R o hij hik hjk
  have hz : flipR o j ≠ flipR (flipR o i) j := by
    rw [wa_flip_comm o i j]
    exact (wa_flip_ne _ _).symm
  apply wa_prepend π hw (wa_apart_tail hz)
  obtain ⟨σ, ha, hm⟩ := wa_q_near R (flipR o i) hij hik hjk
  rw [wa_flip_flip, hp] at hm
  have hm' : waDest u (flipR o j, flipR (flipR o i) j, flipR (flipR o k) i) σ =
      flipR (flipR o i) j := by
    rw [wa_flip_comm o k i, hm]
    simp only [waArrival, ha, wa_flip_comm o j i]
  apply wa_prepend σ hm' (Or.inl hz)
  exact .home ⟨rfl, by
    rw [wa_flip_comm o k i]
    exact wa_two_leaves (flipR o i) hjk⟩

private theorem wa_return_star {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (hp : waP R = some R.a) (o : waWord d) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    waReturns u (flipR o i, flipR o j, flipR o k) := by
  obtain ⟨π, hm⟩ := wa_leaf_third R o hij hik hjk
  exact wa_prepend π hm (Or.inl (fun h => hij (wa_flip_injective o h)))
    (wa_return_q R hp o hik hij hjk.symm)

private theorem wa_return_midpoint {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (hp : waP R = some R.a) (o : waWord d) {i j : Fin d} (hij : i ≠ j) :
    waReturns u (flipR (flipR o i) j, o, flipR o i) := by
  let m := flipR o i
  have ho : flipR m i = o := wa_flip_flip o i
  obtain ⟨π, hq⟩ := wa_end R m hij.symm
  rw [ho] at hq
  have hq' : waDest u (flipR m j, o, m) π = flipR m j :=
    (wa_swap_tail u _ _ _ π).trans hq
  apply wa_prepend π hq' (wa_apart_tail (wa_flip_ne o i).symm)
  obtain ⟨σ, hx⟩ := wa_end R m hij
  rw [ho] at hx
  apply wa_prepend σ hx (Or.inl (wa_flip_ne o i).symm)
  obtain ⟨k, hkj, hki, τ, hm⟩ := wa_centre R m hij.symm
  rw [ho] at hm
  apply wa_prepend τ hm (Or.inl (wa_flip_ne m j).symm)
  rw [← ho]
  exact wa_return_star R hp m hij.symm hkj.symm hki.symm

private theorem wa_home_next {d : ℕ} {u : HRule} (R : waRules (d := d) u)
    (hp : waP R = some R.a) (s : waTriple d) (hs : waHome s) :
    ∃ π, waReturns u (waNext u s π) := by
  obtain ⟨x, q, r⟩ := s
  obtain ⟨hr, ht⟩ := hs
  change x = r at hr
  subst r
  change waTwo x q at ht
  obtain ⟨i, j, hij, hq₀⟩ := ht
  subst q
  let q := flipR (flipR x i) j
  obtain ⟨π, ha, hb, hm⟩ := wa_pair R x q x hij (by intro v; change _ ↔ (x = v ∨ q = v); tauto)
  refine ⟨π, ?_⟩
  change waReturns u (q, x, waDest u (x, q, x) π)
  rw [hm]
  cases hD : waD R with
  | none =>
    change waReturns u (q, x, x)
    have htwo : waTwo x q := ⟨i, j, hij, rfl⟩
    have hq : x = flipR (flipR q j) i := by dsimp only [q]; rw [wa_flip_flip, wa_flip_flip]
    obtain ⟨σ, _, _, hσ⟩ := wa_pair R q x x hij.symm (by intro v; rw [← hq]; tauto)
    obtain ⟨τ, _, _, hτ⟩ := wa_pair R x x q hij (by intro v; change _ ↔ (x = v ∨ q = v); tauto)
    rw [hD] at hσ hτ
    exact wa_prepend σ hσ (Or.inl (wa_two_ne htwo).symm)
      (wa_prepend τ hτ (Or.inr (wa_two_ne htwo)) (.home ⟨rfl, htwo⟩))
  | some l =>
    change waReturns u (q, x, flipR x (π l))
    by_cases hl : l = R.a
    · rw [hl, ha]
      exact wa_return_midpoint R hp x hij
    · by_cases hl' : l = R.b
      · rw [hl', hb]
        have he : q = flipR (flipR x j) i := wa_flip_comm x i j
        rw [he]
        exact wa_return_midpoint R hp x hij.symm
      · have hi : π l ≠ i := fun he => hl (π.injective (he.trans ha.symm))
        have hj : π l ≠ j := fun he => hl' (π.injective (he.trans hb.symm))
        have hq : flipR (flipR (flipR x i) (π l)) i = flipR x (π l) := by
          rw [wa_flip_comm (flipR x i) (π l) i, wa_flip_flip]
        have h := wa_return_q R hp (flipR x i) hi hj hij
        rw [wa_flip_flip, hq] at h
        exact h

/-- Case of `path3_bad_starSide`: the robot at `w` moves along `a` (to `flipR (flipR y e) a`, Q1-shaped again). -/
theorem path3_bad_starSideWA (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = some a) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let R : waRules (d := d) u := ⟨y, a, b, e, j, hab, hea, heb, hj, hE, hC, hL, hW⟩
  let s : waTriple d := (y, flipR y a, flipR y b)
  have hya : y ≠ flipR y a := (wa_flip_ne y a).symm
  have hyb : y ≠ flipR y b := (wa_flip_ne y b).symm
  have hxy : flipR y a ≠ flipR y b := fun h => hab (wa_flip_injective y h)
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro r
    fin_cases r
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · by_cases hp : waP R = some R.a
    · have hc : waDest u s 1 = flipR y e := by
        have hm := wa_read u y y (1 : Equiv.Perm (Fin d)) y (flipR y a) (flipR y b)
          y (flipR y a) y (flipR y b) (wa_map_origin y y 1)
          (by
            intro v
            simp only [wa_map_flip, wa_map_origin]
            change (y = v ∨ flipR y a = v ∨ flipR y b = v) ↔
              (flipR y a = v ∨ y = v ∨ flipR y b = v)
            tauto) hC
        exact hm
      have hs : waReturns u s :=
        wa_prepend 1 hc (Or.inl hya) (wa_return_star R hp y hab hea.symm heb.symm)
      apply wa_run u hd (waReturns u) s hs
      · intro v h
        cases h with
        | home hh => exact Or.inl (wa_two_ne hh.2)
        | step _ ha _ => exact ha
      · intro v h
        cases h with
        | home hh => exact wa_home_next R hp v hh
        | step π _ ht => exact ⟨π, ht⟩
    · have hs : waGuard (waMid R) s :=
        ⟨fun h => (hya h).elim, fun h => (hyb h).elim, fun h => (hxy h).elim⟩
      exact wa_run u hd (waGuard (waMid R)) s hs (fun _ h => wa_guard_apart h)
        (wa_guard_next R hp)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWA

