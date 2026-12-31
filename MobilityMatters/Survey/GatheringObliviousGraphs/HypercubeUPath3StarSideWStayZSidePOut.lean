module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` stays in `Q1`; the robot at `z` moves along `b` or `e` (roles of `Q1` rotate) and the robot at `p` moves along `l ∉ {{a, b, e}}` (`d ≥ 4`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1518 (`path3_bad_starSideWStay`, `HypercubeUPath3StarSideWStay.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a leaf of the nice star `x, z, w = flipR y e` moves along `b` or `e` (`hL`),
which gives `Q1 = {p = flipR (flipR y a) b, z, w}` (`p, z` adjacent, `z, w` at distance 2, `p, w` at
distance 3); the robot at `w` in `Q1` stays (`hW`).  `hZ` (`hP`) is the rule's answer for the robot at
`z` (at `p`) in `Q1`, frame `1`: the robot at `z` moves along `b` or `e` (roles of `Q1` rotate) and the robot at `p` moves along `l ∉ {{a, b, e}}` (`d ≥ 4`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWStayZSidePOut` | STATED ONLY (stub) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZSidePOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word of length `d`, i.e. a vertex of the `d`-dimensional hypercube, written as a
Boolean coordinate function. -/
abbrev OutWord (d : ℕ) := Fin d → Bool

/-- Flipping the coordinate `i` of `p` twice, by `flipR`, returns `p`. -/
private theorem out_flip_twice {d : ℕ} (p : OutWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext n
  unfold flipR
  cases p n <;> cases (decide (n = i)) <;> rfl

/-- Flipping the coordinates `i` and `j` of `p` by `flipR` does not depend on the order
in which the two flips are applied. -/
private theorem out_flip_comm {d : ℕ} (p : OutWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext n
  unfold flipR
  cases p n <;> cases (decide (n = i)) <;> cases (decide (n = j)) <;> rfl

/-- Flipping the coordinate `i` of `p` by `flipR` always changes `p`: the value at `i`
itself is toggled. -/
private theorem out_flip_ne {d : ℕ} (p : OutWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hv := congrFun h i
  cases hp : p i <;> simp [flipR, hp, xor] at hv

/-- If flipping `p` at `i` and flipping `p` at `j` give the same word, then `i = j`.
The hypothesis `h` is the equality `flipR p i = flipR p j`. -/
private theorem out_flip_inj {d : ℕ} {p : OutWord d} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hn
  have hv := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hn, xor] at hv

/-- For the permutation `π`, the inverse image of `n` under `π` is `i` (that is,
`π.symm n = i`) exactly when `n` is the image of `i` under `π`. -/
private theorem out_perm_eq {d : ℕ} (π : Equiv.Perm (Fin d)) (n i : Fin d) :
    π.symm n = i ↔ n = π i := by
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using congrArg π h
  · rintro rfl
    exact π.symm_apply_apply i

/-- The destination `hdest p π (some i)` of a robot at `p` whose frame is `π` and which
answers the frame coordinate `i` is `p` with the coordinate `π i` flipped, by `flipR`. -/
private theorem out_dest_some {d : ℕ} (p : OutWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext n
  simp only [hdest, hframe, unitW, flipR, out_perm_eq]

/-- If the destination `hdest p π m` of a robot at `p` with frame `π` and answer `m`
equals `p` itself, then the answer was `none`: a `some i` answer would flip a coordinate
and move the robot. -/
private theorem out_dest_none_of_eq {d : ℕ} (p : OutWord d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) (h : hdest p π m = p) : m = none := by
  cases m with
  | none => rfl
  | some i => exact (out_flip_ne p (π i) ((out_dest_some p π i).symm.trans h)).elim

/-- The coordinatewise xor map sending `y` to `o` through the frame `π`: at each `n` it
takes `o n` xored with `y (π.symm n)` and `p (π.symm n)`. -/
def outMap {d : ℕ} (y o : OutWord d) (π : Equiv.Perm (Fin d)) (p : OutWord d) :
    OutWord d :=
  fun n => xor (o n) (xor (y (π.symm n)) (p (π.symm n)))

/-- For fixed `y`, `o` and `π`, the map `outMap y o π` is injective: equal images force
equal preimages. -/
private theorem out_map_inj {d : ℕ} (y o : OutWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (outMap y o π) := by
  intro p q h
  funext n
  have hv := congrFun h (π n)
  simp only [outMap, Equiv.symm_apply_apply] at hv
  clear h
  revert hv
  cases o (π n) <;> cases y n <;> cases p n <;> cases q n <;> decide

/-- The map `outMap y o π` sends its origin `y` to `o`. -/
private theorem out_map_origin {d : ℕ} (y o : OutWord d) (π : Equiv.Perm (Fin d)) :
    outMap y o π y = o := by
  funext n
  unfold outMap
  cases o n <;> cases y (π.symm n) <;> rfl

/-- The map `outMap y o π` carries a flip by `flipR` at `i` to a flip at `π i`: flipping
`p` at `i` and then mapping agrees with mapping `p` first and then flipping at `π i`. -/
private theorem out_map_flip {d : ℕ} (y o : OutWord d) (π : Equiv.Perm (Fin d))
    (p : OutWord d) (i : Fin d) :
    outMap y o π (flipR p i) = flipR (outMap y o π p) (π i) := by
  funext n
  simp only [outMap, flipR, out_perm_eq]
  cases o n <;> cases y (π.symm n) <;> cases p (π.symm n) <;>
    cases (decide (n = π i)) <;> rfl

/-- Framing commutes with `outMap`: framing the mapped word `outMap y o π p` under `π`
against `z` gives the same word as mapping the framing of `p` under the identity frame `1`
against `z`. -/
private theorem out_map_frame {d : ℕ} (y o p z : OutWord d) (π : Equiv.Perm (Fin d)) :
    hframe (outMap y o π p) π z = outMap y o π (hframe p 1 z) := by
  funext n
  change xor (xor (o n) (xor (y (π.symm n)) (p (π.symm n)))) (z (π.symm n)) =
    xor (o n) (xor (y (π.symm n)) (xor (p (π.symm n)) (z (π.symm n))))
  cases o n <;> cases y (π.symm n) <;> cases p (π.symm n) <;> cases z (π.symm n) <;> rfl

/-- Destinations commute with `outMap`: the destination from the mapped word
`outMap y o π p` under frame `π` with answer `m` is `outMap y o π` applied to the
destination from `p` under the identity frame `1` with the same answer `m`. -/
private theorem out_map_dest {d : ℕ} (y o p : OutWord d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) :
    hdest (outMap y o π p) π m = outMap y o π (hdest p 1 m) := by
  cases m with
  | none => rfl
  | some i => exact out_map_frame y o p (unitW i) π

/-- The count `hcount c p` is positive exactly when some entry of the configuration `c`
is equal to `p`. -/
private theorem out_count_pos {d k : ℕ} (c : Fin k → OutWord d) (p : OutWord d) :
    0 < hcount c p ↔ ∃ j, c j = p := by
  unfold hcount
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- Two `.none` views are equal when, for every test word `z`, occupancy of the framed
word `hframe p π z` by `c` is equivalent to occupancy of `hframe p' π' z` by `c'`.
The hypothesis `h` is that equivalence, for all `z`. -/
private theorem out_view_hits {d k k' : ℕ} (c : Fin k → OutWord d)
    (c' : Fin k' → OutWord d) (p p' : OutWord d) (π π' : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ j, c j = hframe p π z) ↔ (∃ j, c' j = hframe p' π' z)) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  change min (hcount c (hframe p π z)) 1 = min (hcount c' (hframe p' π' z)) 1
  have he := (out_count_pos c _).trans ((h z).trans (out_count_pos c' _).symm)
  by_cases hp : 0 < hcount c (hframe p π z)
  · have hp' := he.mp hp
    omega
  · have hp' := mt he.mpr hp
    omega

/-- Mapping a configuration and its robot by `outMap y o π` does not change the `.none`
view: the view of the mapped configuration at `outMap y o π p` under `π` equals the
view of the original configuration `c` at `p` under the identity frame `1`. -/
private theorem out_map_view {d k : ℕ} (y o p : OutWord d) (π : Equiv.Perm (Fin d))
    (c : Fin k → OutWord d) :
    hview .none (fun j => outMap y o π (c j)) (outMap y o π p) π = hview .none c p 1 := by
  apply out_view_hits
  intro z
  rw [out_map_frame]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, out_map_inj y o π hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, congrArg (outMap y o π) hj⟩

/-- A value `v` occurs among the two entries of the vector `![p, q]` indexed by
`Fin 2` exactly when `v = p` or `v = q`. -/
private theorem out_range_two {α : Type*} (p q v : α) :
    (∃ j : Fin 2, ![p, q] j = v) ↔ v = p ∨ v = q := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- A value `v` occurs among the three entries of the vector `![p, q, r]` indexed by
`Fin 3` exactly when `v = p`, `v = q`, or `v = r`. -/
private theorem out_range_three {α : Type*} (p q r v : α) :
    (∃ j : Fin 3, ![p, q, r] j = v) ↔ v = p ∨ v = q ∨ v = r := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr (Or.inl hj.symm)
    · exact Or.inr (Or.inr hj.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Applying `f` to the entries of `![p, q, r]` gives the vector `![f p, f q, f r]`:
a value `v` occurs among the mapped entries indexed by `Fin 3` exactly when
`v = f p`, `v = f q`, or `v = f r`. -/
private theorem out_range_map {α β : Type*} (f : α → β) (p q r : α) (v : β) :
    (∃ j : Fin 3, f (![p, q, r] j) = v) ↔ v = f p ∨ v = f q ∨ v = f r := by
  have h : (fun j : Fin 3 => f (![p, q, r] j)) = ![f p, f q, f r] := by
    funext j
    fin_cases j <;> rfl
  exact (exists_congr (fun j => by rw [← congrFun h j])).trans (out_range_three _ _ _ _)

/-- Given distinct coordinates `a` and `b` and distinct target coordinates `s` and `t`,
there is a permutation `π` of `Fin d` with `π a = s` and `π b = t`. -/
private theorem out_perm_two {d : ℕ} {a b s t : Fin d} (hab : a ≠ b) (hst : s ≠ t) :
    ∃ π : Equiv.Perm (Fin d), π a = s ∧ π b = t := by
  let f := Equiv.swap a s
  have ha : f a = s := Equiv.swap_apply_left a s
  have hb : s ≠ f b := fun h => hab (f.injective (ha.trans h))
  refine ⟨f.trans (Equiv.swap (f b) t), ?_, ?_⟩
  · change Equiv.swap (f b) t (f a) = s
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb hst]
  · exact Equiv.swap_apply_left (f b) t

/-- Given distinct coordinates `a`, `b` and `e` and distinct target coordinates `s`, `t`
and `v`, there is a permutation `π` of `Fin d` with `π a = s`, `π b = t` and `π e = v`. -/
private theorem out_perm_three {d : ℕ} {a b e s t v : Fin d}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (hst : s ≠ t) (hsv : s ≠ v) (htv : t ≠ v) :
    ∃ π : Equiv.Perm (Fin d), π a = s ∧ π b = t ∧ π e = v := by
  obtain ⟨f, ha, hb⟩ := out_perm_two hab hst
  have hs : s ≠ f e := fun h => hae (f.injective (ha.trans h))
  have ht : t ≠ f e := fun h => hbe (f.injective (hb.trans h))
  refine ⟨f.trans (Equiv.swap (f e) v), ?_, ?_, ?_⟩
  · change Equiv.swap (f e) v (f a) = s
    rw [ha, Equiv.swap_apply_of_ne_of_ne hs hsv]
  · change Equiv.swap (f e) v (f b) = t
    rw [hb, Equiv.swap_apply_of_ne_of_ne ht htv]
  · exact Equiv.swap_apply_left (f e) v

/-- The destination of a robot at `p` under the rule `u` with frame `π`, seeing the
`.none` view of the three-word configuration `![p, q, r]`: the rule's answer
`u.move d (hview .none ![p, q, r] p π)` is fed to `hdest p π`. -/
def outDest (u : HRule) {d : ℕ} (p q r : OutWord d) (π : Equiv.Perm (Fin d)) :
    OutWord d :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- Transport of a destination along `outMap y o π`. If `v` maps to `p` (`hv`), the
mapped configuration `outMap y o π ∘ c` occupies exactly `p`, `q` and `r` (`hc`), and
the rule `u` answers `m` to the `.none` view of `c` at `v` under the identity frame
`1` (`hm`), then the destination computed from the mapped triple `![p, q, r]` under
`π` is `outMap y o π` applied to the original destination `hdest v 1 m`. -/
private theorem out_transfer (u : HRule) {d : ℕ} {y o p q r : OutWord d}
    (π : Equiv.Perm (Fin d)) (c : Fin 3 → OutWord d) (v : OutWord d) (m : Option (Fin d))
    (hv : outMap y o π v = p)
    (hc : ∀ z, (∃ j, outMap y o π (c j) = z) ↔ z = p ∨ z = q ∨ z = r)
    (hm : u.move d (hview .none c v 1) = m) :
    outDest u p q r π = outMap y o π (hdest v 1 m) := by
  have he : hview .none ![p, q, r] p π =
      hview .none (fun j => outMap y o π (c j)) p π := by
    apply out_view_hits
    intro z
    exact (out_range_three _ _ _ _).trans (hc _).symm
  have hf := (out_map_view y o v π c)
  rw [hv] at hf
  unfold outDest
  rw [he, hf, hm, ← hv]
  exact out_map_dest y o v π m

/-- Swapping the last two entries of the triple `![p, q, r]` does not change the destination computed from `p`: the `.none` view of `![p, q, r]` and of `![p, r, q]` at `p` under `π` is the same, since both contain exactly `p`, `q` and `r`. -/
private theorem out_swap_tail (u : HRule) {d : ℕ} (p q r : OutWord d)
    (π : Equiv.Perm (Fin d)) : outDest u p q r π = outDest u p r q π := by
  have he : hview .none ![p, q, r] p π = hview .none ![p, r, q] p π := by
    apply out_view_hits
    intro z
    simp only [out_range_three]
    tauto
  unfold outDest
  rw [he]

/-- `q` is one flip from `p`: there is a coordinate `i` with `flipR p i = q`, so `p` and `q` differ in exactly that coordinate. -/
def outEdge {d : ℕ} (p q : OutWord d) : Prop := ∃ i, flipR p i = q

/-- `q` is reached from `p` by two successive flips: there are coordinates `i` and `j` with `flipR (flipR p i) j = q`, flipping `i` first and then `j`. -/
def outTwo {d : ℕ} (p q : OutWord d) : Prop := ∃ i j, flipR (flipR p i) j = q

/-- `outEdge` is symmetric: if `h : outEdge p q`, witnessed by flipping a coordinate `i`, then flipping the same coordinate of `q` returns `p`, so `outEdge q p`. -/
private theorem out_edge_symm {d : ℕ} {p q : OutWord d} (h : outEdge p q) : outEdge q p := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rw [← hi, out_flip_twice]⟩

/-- `outTwo` is symmetric: if `h : outTwo p q`, witnessed by flipping `i` and then `j`, then flipping `j` and then `i` returns `p`, so `outTwo q p`. -/
private theorem out_two_symm {d : ℕ} {p q : OutWord d} (h : outTwo p q) : outTwo q p := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, by rw [← hij, out_flip_twice, out_flip_twice]⟩

/-- A destination different from the start is one flip away. If `hv : outDest u p q r π = v` and `hp : p ≠ v`, then the rule's answer in `![p, q, r]` cannot be `none` (that would leave the robot at `p`); it is `some i`, so `v` is `p` with coordinate `π i` flipped, giving `outEdge p v`. -/
private theorem out_lands {d : ℕ} (u : HRule) (p q r : OutWord d) (π : Equiv.Perm (Fin d))
    (v : OutWord d) (hv : outDest u p q r π = v) (hp : p ≠ v) : outEdge p v := by
  unfold outDest at hv
  cases hm : u.move d (hview .none ![p, q, r] p π) with
  | none => exact (hp (by simpa only [hm, hdest] using hv)).elim
  | some i => exact ⟨π i, by simpa only [hm, out_dest_some] using hv⟩

/-- A suitable frame makes the centre's destination avoid both neighbours. With `hab : a ≠ b`, `hea : e ≠ a`, `heb : e ≠ b`, `hst : s ≠ t`, `hq : flipR p s = q` and `hr : flipR p t = r`, if the centre at `y` in `![flipR y a, y, flipR y b]` answers `some e` (`hC`), then some permutation `π` sends `a` to `s` and `b` to `t`, and the transported destination is `p` flipped at `π e`, which is neither `q` nor `r` because `e` differs from `a` and `b` and `π` is injective. -/
private theorem out_centre_avoids (u : HRule) {d : ℕ} (y p q r : OutWord d)
    {a b e s t : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hst : s ≠ t)
    (hq : flipR p s = q) (hr : flipR p t = r)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e) :
    ∃ π, outDest u p q r π ≠ q ∧ outDest u p q r π ≠ r := by
  obtain ⟨π, ha, hb⟩ := out_perm_two hab hst
  have hy : outMap y p π y = p := out_map_origin y p π
  have hx : outMap y p π (flipR y a) = q := by rw [out_map_flip, hy, ha, hq]
  have hz : outMap y p π (flipR y b) = r := by rw [out_map_flip, hy, hb, hr]
  have hm := out_transfer u (y := y) (o := p) (p := p) (q := q) (r := r)
    π ![flipR y a, y, flipR y b] y (some e) hy (by
      intro z
      simp only [out_range_map, hx, hy, hz]
      tauto) hC
  have hmove : outDest u p q r π = flipR p (π e) := by
    rw [hm, out_dest_some, out_map_flip, hy]
    rfl
  refine ⟨π, ?_, ?_⟩
  · intro h
    have heq : π e = s := out_flip_inj (hmove.symm.trans (h.trans hq.symm))
    exact hea (π.injective (heq.trans ha.symm))
  · intro h
    have heq : π e = t := out_flip_inj (hmove.symm.trans (h.trans hr.symm))
    exact heb (π.injective (heq.trans hb.symm))

/-- If a collision could leave a pair at distance one or two, the active robot has
a path or `Q1` view with a prescribed move that avoids both occupied destinations. -/
private theorem out_avoids (u : HRule) {d : ℕ} (y p q r : OutWord d)
    {a b e l : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hla : l ≠ a) (hlb : l ≠ b) (hle : l ≠ e)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e]
      (flipR (flipR y a) b) 1) = some l)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : outEdge p q) (hnear : outEdge q r ∨ outTwo q r) :
    ∃ π, outDest u p q r π ≠ q ∧ outDest u p q r π ≠ r := by
  classical
  obtain ⟨s, hs⟩ := hp
  rcases hnear with ⟨t, ht⟩ | ⟨t, v, htv'⟩
  · have hst : s ≠ t := by
      intro h
      subst t
      exact hpr (by simpa only [← hs, out_flip_twice] using ht)
    obtain ⟨π, ha, hb⟩ := out_perm_two hab hst
    have hy : outMap y q π y = q := out_map_origin y q π
    have hx : outMap y q π (flipR y a) = p := by
      rw [out_map_flip, hy, ha, ← hs, out_flip_twice]
    have hz : outMap y q π (flipR y b) = r := by rw [out_map_flip, hy, hb, ht]
    have hm := out_transfer u (y := y) (o := q) (p := p) (q := q) (r := r)
      π ![flipR y a, y, flipR y b] (flipR y a) none hx (by
        intro z
        simp only [out_range_map, hx, hy, hz]) hE
    have heq : outDest u p q r π = p := by
      simpa only [hdest, hx] using hm
    exact ⟨π, fun h => hpq (heq.symm.trans h), fun h => hpr (heq.symm.trans h)⟩
  · have htv : t ≠ v := by
      intro h
      subst v
      exact hqr (by simpa only [out_flip_twice] using htv')
    by_cases hst : s = t
    · subst t
      have hr : flipR p v = r := by simpa only [← hs, out_flip_twice] using htv'
      exact out_centre_avoids u y p q r hab hea heb htv hs hr hC
    by_cases hsv : s = v
    · subst v
      rw [out_flip_comm q t s, ← hs, out_flip_twice] at htv'
      exact out_centre_avoids u y p q r hab hea heb hst hs htv' hC
    obtain ⟨π, ha, hb, he⟩ :=
      out_perm_three hab (Ne.symm hea) (Ne.symm heb) hst hsv htv
    let o := flipR q t
    have hz : outMap y o π (flipR y b) = q := by
      rw [out_map_flip, out_map_origin, hb]
      exact out_flip_twice q t
    have hx : outMap y o π (flipR (flipR y a) b) = p := by
      rw [out_flip_comm y a b, out_map_flip, hz, ha, ← hs, out_flip_twice]
    have hw : outMap y o π (flipR y e) = r := by
      rw [out_map_flip, out_map_origin, he]
      exact htv'
    have hm := out_transfer u (y := y) (o := o) (p := p) (q := q) (r := r)
      π ![flipR (flipR y a) b, flipR y b, flipR y e]
      (flipR (flipR y a) b) (some l) hx (by
        intro z
        simp only [out_range_map, hx, hz, hw]) hP
    have hmove : outDest u p q r π =
        outMap y o π (flipR (flipR (flipR y a) b) l) := by
      rw [hm, out_dest_some]
      rfl
    refine ⟨π, ?_, ?_⟩
    · intro h
      have hv := congrFun (out_map_inj y o π (hmove.symm.trans (h.trans hz.symm))) l
      change flipR (flipR (flipR y a) b) l l = flipR y b l at hv
      cases hy : y l <;> simp [flipR, hla, hlb, hy, xor] at hv
    · intro h
      have hv := congrFun (out_map_inj y o π (hmove.symm.trans (h.trans hw.symm))) l
      change flipR (flipR (flipR y a) b) l l = flipR y e l at hv
      cases hy : y l <;> simp [flipR, hla, hlb, hle, hy, xor] at hv

/-- `p` and `q` are apart: they are distinct (`p ≠ q`) and not one flip apart (`¬ outEdge p q`). -/
def outApart {d : ℕ} (p q : OutWord d) : Prop := p ≠ q ∧ ¬ outEdge p q

/-- `outApart` is symmetric: if `h : outApart p q`, then `p ≠ q` reverses directly and `¬ outEdge p q` reverses by `out_edge_symm`, giving `outApart q p`. -/
private theorem out_apart_symm {d : ℕ} {p q : OutWord d} (h : outApart p q) : outApart q p :=
  ⟨Ne.symm h.1, fun he => h.2 (out_edge_symm he)⟩

/-- The robot at `p` stays in the pair `![p, q]`: under the identity frame `1`, the rule `u` answers `none` to the `.none` view of `![p, q]` at `p`. -/
def outPairStay (u : HRule) {d : ℕ} (p q : OutWord d) : Prop :=
  u.move d (hview .none ![p, q] p 1) = none

/-- A configuration occupying exactly `p` and `q` has the same `.none` view at `p` under the identity frame `1` as the two-entry vector `![p, q]`: the hypothesis `hc` says, for every `v`, that some entry of `c` equals `v` exactly when `v = p` or `v = q`. -/
private theorem out_pair_view {d k : ℕ} (c : Fin k → OutWord d) (p q : OutWord d)
    (hc : ∀ v, (∃ j, c j = v) ↔ v = p ∨ v = q) :
    hview .none c p 1 = hview .none ![p, q] p 1 := by
  apply out_view_hits
  intro z
  exact (hc _).trans (out_range_two _ _ _).symm

/-- Staying in a pair is symmetric: if `h : outPairStay u p q`, i.e. the robot at `p` answers `none` in `![p, q]`, then the robot at `q` answers `none` in `![q, p]`, so `outPairStay u q p`. -/
private theorem out_pair_stay_symm (u : HRule) {d : ℕ} (p q : OutWord d)
    (h : outPairStay u p q) : outPairStay u q p := by
  have hp : outMap p q 1 p = q := out_map_origin p q 1
  have hq : outMap p q 1 q = p := by
    funext n
    change xor (q n) (xor (p n) (q n)) = p n
    cases p n <;> cases q n <;> rfl
  have hc : (fun j : Fin 2 => outMap p q 1 (![p, q] j)) = ![q, p] := by
    funext j
    fin_cases j
    · exact hp
    · exact hq
  have hv := out_map_view p q p 1 ![p, q]
  rw [hc, hp] at hv
  unfold outPairStay at h ⊢
  rw [hv]
  exact h

/-- The positions are listed in order of their next activation. A singleton
opposite a tower at distance two may act next if its pair view prescribes staying. -/
inductive OutSafe (u : HRule) {d : ℕ} (p : OutWord d) :
    OutWord d → OutWord d → Prop
  | distinct {q r} : p ≠ q → p ≠ r → q ≠ r → OutSafe u p q r
  | firstPair {q} : outApart p q → OutSafe u p p q
  | outerPair {q} : outApart p q → OutSafe u p q p
  | lastPair {q} : outApart p q → (¬ outTwo p q ∨ outPairStay u p q) → OutSafe u p q q

private theorem out_not_all (u : HRule) {d : ℕ} {p q r : OutWord d}
    (h : OutSafe u p q r) : ¬ (p = q ∧ p = r) := by
  intro he
  cases h with
  | distinct hpq _ _ => exact hpq he.1
  | firstPair hpq => exact hpq.1 he.2
  | outerPair hpq => exact hpq.1 he.1
  | lastPair hpq _ => exact hpq.1 he.1

private theorem out_advance_distinct (u : HRule) {d : ℕ} (p q r : OutWord d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (avoid : ∀ q' r', p ≠ q' → p ≠ r' → q' ≠ r' →
      outEdge p q' → (outEdge q' r' ∨ outTwo q' r') →
      ∃ π, outDest u p q' r' π ≠ q' ∧ outDest u p q' r' π ≠ r') :
    ∃ π, OutSafe u q r (outDest u p q r π) := by
  classical
  by_cases hq : outEdge p q ∧ (outEdge q r ∨ outTwo q r)
  · obtain ⟨π, h₁, h₂⟩ := avoid q r hpq hpr hqr hq.1 hq.2
    exact ⟨π, .distinct hqr (Ne.symm h₁) (Ne.symm h₂)⟩
  by_cases hr : outEdge p r ∧ (outEdge r q ∨ outTwo r q)
  · obtain ⟨π, h₁, h₂⟩ := avoid r q hpr hpq (Ne.symm hqr) hr.1 hr.2
    refine ⟨π, ?_⟩
    rw [out_swap_tail u p q r π]
    exact .distinct hqr (Ne.symm h₂) (Ne.symm h₁)
  refine ⟨1, ?_⟩
  by_cases heq : outDest u p q r 1 = q
  · rw [heq]
    exact .outerPair ⟨hqr, fun he => hq ⟨out_lands u p q r 1 q heq hpq, Or.inl he⟩⟩
  by_cases her : outDest u p q r 1 = r
  · rw [her]
    have he := out_lands u p q r 1 r her hpr
    exact .lastPair ⟨hqr, fun h => hr ⟨he, Or.inl (out_edge_symm h)⟩⟩
      (Or.inl (fun h => hr ⟨he, Or.inr (out_two_symm h)⟩))
  exact .distinct hqr (Ne.symm heq) (Ne.symm her)

private theorem out_advance (u : HRule) {d : ℕ} (y : OutWord d)
    {a b e l : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hla : l ≠ a) (hlb : l ≠ b) (hle : l ≠ e)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e]
      (flipR (flipR y a) b) 1) = some l)
    (p q r : OutWord d) (h : OutSafe u p q r) :
    ∃ π, OutSafe u q r (outDest u p q r π) := by
  classical
  cases h with
  | @distinct q r hpq hpr hqr =>
    exact out_advance_distinct u p q r hpq hpr hqr
      (fun q' r' => out_avoids u y p q' r' hab hea heb hla hlb hle hE hC hP)
  | @firstPair r hpq =>
    refine ⟨1, ?_⟩
    by_cases hp : outDest u p p r 1 = p
    · rw [hp]
      exact .outerPair hpq
    · have hq : outDest u p p r 1 ≠ r :=
        fun he => hpq.2 (out_lands u p p r 1 r he hpq.1)
      exact .distinct hpq.1 (Ne.symm hp) (Ne.symm hq)
  | @outerPair q hpq =>
    refine ⟨1, ?_⟩
    by_cases hp : outDest u p q p 1 = p
    · have hm := out_dest_none_of_eq p 1 (u.move d (hview .none ![p, q, p] p 1)) hp
      have hv := out_pair_view ![p, q, p] p q (by
        intro v
        simp only [out_range_three]
        tauto)
      rw [hv] at hm
      rw [hp]
      exact .lastPair (out_apart_symm hpq) (Or.inr (out_pair_stay_symm u p q hm))
    · have hq : outDest u p q p 1 ≠ q :=
        fun he => hpq.2 (out_lands u p q p 1 q he hpq.1)
      exact .distinct (Ne.symm hpq.1) (Ne.symm hq) (Ne.symm hp)
  | @lastPair q hpq hpair =>
    refine ⟨1, ?_⟩
    by_cases hp : outDest u p q q 1 = p
    · rw [hp]
      exact .firstPair (out_apart_symm hpq)
    have hq : outDest u p q q 1 ≠ q :=
      fun he => hpq.2 (out_lands u p q q 1 q he hpq.1)
    refine .firstPair ⟨Ne.symm hq, ?_⟩
    intro he
    rcases hpair with hfar | hstay
    · obtain ⟨i, hi⟩ := out_lands u p q q 1 _ rfl (Ne.symm hp)
      obtain ⟨j, hj⟩ := out_edge_symm he
      exact hfar ⟨i, j, by simpa only [hi] using hj⟩
    · have hv := out_pair_view ![p, q, q] p q (by
        intro v
        simp only [out_range_three]
        tauto)
      unfold outPairStay at hstay
      exact hp (by simp only [outDest, hv, hstay, hdest])

def outAbs (t : ℕ) (j : Fin 3) : Fin 3 :=
  ⟨(j.val + t) % 3, Nat.mod_lt _ (by decide)⟩

def outRel (t : ℕ) (j : Fin 3) : Fin 3 :=
  ⟨(j.val + 2 * t) % 3, Nat.mod_lt _ (by decide)⟩

private theorem out_rel_abs (t : ℕ) (j : Fin 3) : outRel t (outAbs t j) = j := by
  apply Fin.ext
  have hj := j.isLt
  change ((j.val + t) % 3 + 2 * t) % 3 = j.val
  omega

private theorem out_abs_rel (t : ℕ) (j : Fin 3) : outAbs t (outRel t j) = j := by
  apply Fin.ext
  have hj := j.isLt
  change ((j.val + 2 * t) % 3 + t) % 3 = j.val
  omega

private theorem out_rotate (t : ℕ) (j : Fin 3) :
    outRel (t + 1) (outAbs t j) = ![(2 : Fin 3), 0, 1] j := by
  apply Fin.ext
  fin_cases j
  · change ((0 + t) % 3 + 2 * (t + 1)) % 3 = 2
    omega
  · change ((1 + t) % 3 + 2 * (t + 1)) % 3 = 0
    omega
  · change ((2 + t) % 3 + 2 * (t + 1)) % 3 = 1
    omega

open MobilityMatters.Schedule in
def outSchedule : RoundSchedule (Fin 3) :=
  fun t => {outAbs t 0}

private theorem out_schedule_ok :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order outSchedule := by
  dsimp only [Models.axes_hypercube_rr, Scheduler.allows]
  constructor
  · refine ⟨fun t => ⟨outAbs t 0, rfl⟩, ?_⟩
    intro j t
    refine ⟨(outRel t j).val + t, Nat.le_add_left _ _, ?_⟩
    change j = outAbs ((outRel t j).val + t) 0
    apply Fin.ext
    change j.val = (0 + ((outRel t j).val + t)) % 3
    rw [Nat.zero_add]
    exact congrArg Fin.val (out_abs_rel t j).symm
  · refine ⟨1, ?_⟩
    intro t j hj
    have he : outAbs t 0 = j := Fin.ext (by simpa [outAbs] using hj)
    change {outAbs t 0} = ({j} : Set (Fin 3))
    rw [he]

structure OutRound (u : HRule) (d : ℕ) where
  head : OutWord d
  middle : OutWord d
  tail : OutWord d
  safe : OutSafe u head middle tail

private theorem out_never (u : HRule) {d : ℕ} (hd : 1 ≤ d) (p q r : OutWord d)
    (startSafe : OutSafe u p q r)
    (advance : ∀ p q r : OutWord d, OutSafe u p q r →
      ∃ π, OutSafe u q r (outDest u p q r π)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![p, q, r]⟩ := by
  classical
  let frame : OutRound u d → Equiv.Perm (Fin d) :=
    fun s => Classical.choose (advance s.head s.middle s.tail s.safe)
  let next : OutRound u d → OutRound u d := fun s =>
    ⟨s.middle, s.tail, outDest u s.head s.middle s.tail (frame s),
      Classical.choose_spec (advance s.head s.middle s.tail s.safe)⟩
  let state : ℕ → OutRound u d := Nat.rec ⟨p, q, r, startSafe⟩ (fun _ s => next s)
  let ordered : ℕ → Fin 3 → OutWord d := fun t =>
    ![(state t).head, (state t).middle, (state t).tail]
  let pos : ℕ → Fin 3 → OutWord d := fun t j => ordered t (outRel t j)
  have hpos (t : ℕ) (j : Fin 3) : pos t (outAbs t j) = ordered t j := by
    change ordered t (outRel t (outAbs t j)) = ordered t j
    rw [out_rel_abs]
  have hmove (t : ℕ) :
      pos (t + 1) (outAbs t 0) =
        outDest u (state t).head (state t).middle (state t).tail (frame (state t)) := by
    change ordered (t + 1) (outRel (t + 1) (outAbs t 0)) = _
    rw [out_rotate]
    rfl
  have hidle (t : ℕ) (j : Fin 3) (hj : j ≠ 0) :
      pos (t + 1) (outAbs t j) = pos t (outAbs t j) := by
    change ordered (t + 1) (outRel (t + 1) (outAbs t j)) = ordered t (outRel t (outAbs t j))
    rw [out_rotate, out_rel_abs]
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · rfl
  have hview_t (t : ℕ) :
      hview .none (pos t) (state t).head (frame (state t)) =
        hview .none (ordered t) (state t).head (frame (state t)) := by
    apply out_view_hits
    intro z
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨outRel t j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨outAbs t j, (hpos t j).trans hj⟩
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, ![p, q, r]⟩ u := {
    pos := pos
    active := outSchedule
    frame := fun t _ => frame (state t)
    start := by
      funext j
      fin_cases j <;> rfl
    step_active := by
      intro t j hj
      have hj' : j = outAbs t 0 := hj
      subst j
      have hhead : pos t (outAbs t 0) = (state t).head := hpos t 0
      change pos (t + 1) (outAbs t 0) =
        hdest (pos t (outAbs t 0)) (frame (state t))
          (u.move d (hview .none (pos t) (pos t (outAbs t 0)) (frame (state t))))
      rw [hhead, hview_t]
      exact hmove t
    step_idle := by
      intro t j hj
      have hn : outRel t j ≠ 0 := by
        intro he
        apply hj
        change j = outAbs t 0
        rw [← he, out_abs_rel]
      simpa only [out_abs_rel] using hidle t (outRel t j) hn
    sched := out_schedule_ok
  }
  intro hs
  apply (not_gathers_of_forall (pos := run.pos) ?_) (hs.2 run)
  intro t hg
  change ∀ i j : Fin 3, pos t i = pos t j at hg
  have heq (i j : Fin 3) : ordered t i = ordered t j :=
    (hpos t i).symm.trans ((hg (outAbs t i) (outAbs t j)).trans (hpos t j))
  exact out_not_all u (state t).safe ⟨heq 0 1, heq 0 2⟩

/-- Case of `path3_bad_starSideWStay`: the robot at `z` moves along `b` or `e` (roles of `Q1` rotate) and the robot at `p` moves along `l ∉ {{a, b, e}}` (`d ≥ 4`). -/
theorem path3_bad_starSideWStayZSidePOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = none)
    (i : Fin d) (hi : i = b ∨ i = e) (hZ : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y b) 1) = some i)
    (l : Fin d) (hla : l ≠ a) (hlb : l ≠ b) (hle : l ≠ e)
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR (flipR y a) b) 1) = some l) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The invariant uses the path answers and the outward move at the adjacent end of Q1.
  refine ⟨3, by decide, ![flipR y a, y, flipR y b], ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro n
    fin_cases n
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · refine out_never u hd (flipR y a) y (flipR y b) ?_ ?_
    · exact .distinct (out_flip_ne y a) (fun h => hab (out_flip_inj h))
        (Ne.symm (out_flip_ne y b))
    · exact out_advance u y hab hea heb hla hlb hle hE hC hP

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZSidePOut

