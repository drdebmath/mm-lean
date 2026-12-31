module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupZmOccTwoHyp

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, dimension at least 4, the far robot moved along b or f, the end robot of Z moves toward the middle (along b or f)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2045
(`path3_bad_endOut_high_cOut_tOut_qStay_rSide`, `HypercubeUPath3EndOutHighCOutTFQStayRSide.lean`), split by the answers of the rule
at the views `Z` (robot at the end `flipR y b`, frame `1`, occupied `flipR (flipR (flipR y a) g) f`,
`flipR y b`, `flipR y f`) and `M` (robot at the middle `flipR y f`, same occupancy): here the end robot of Z moves toward the middle (along b or f).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the end robot of Z moves toward the middle (along b or f) | `path3_bad_endOut_high_cOut_tOut_qStay_rSide_zMid` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRSideZMid

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word of length `d`, i.e. a vertex of the `d`-dimensional hypercube `{0,1}^d`, written
as a Boolean coordinate function `Fin d → Bool`. -/
abbrev zmWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinate `i` of `p` twice returns `p`: `flipR` is an involution in its coordinate argument. -/
private theorem zm_cancel {d : ℕ} (p : zmWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = i)) = p l
  cases p l <;> cases (decide (l = i)) <;> rfl

/-- Flipping coordinates `i` and `j` of `p` in either order gives the same word: the two flips commute. -/
private theorem zm_commute {d : ℕ} (p : zmWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = j)) =
    xor (xor (p l) (decide (l = j))) (decide (l = i))
  cases p l <;> cases (decide (l = i)) <;> cases (decide (l = j)) <;> rfl

/-- Flipping coordinate `i` of `p` changes `p`: `flipR p i` differs from `p` (at coordinate `i`). -/
private theorem zm_flip_ne {d : ℕ} (p : zmWord d) (i : Fin d) :
    flipR p i ≠ p := by
  intro h
  have hh := congrFun h i
  cases hb : p i <;> simp [flipR, hb] at hh

/-- For fixed `p`, flipping is injective in the coordinate: `flipR p i = flipR p j` implies `i = j`. -/
private theorem zm_flip_injective {d : ℕ} (p : zmWord d) :
    Function.Injective (flipR p) := by
  intro i j h
  by_contra hij
  have hh := congrFun h i
  cases hb : p i <;> simp [flipR, hb, hij] at hh

/-- `zmNear p q` says `q` is obtained from `p` by flipping a single coordinate: `q = flipR p i` for some `i`. -/
def zmNear {d : ℕ} (p q : zmWord d) : Prop :=
  ∃ i, flipR p i = q

/-- `zmTwo p q` says `q` is obtained from `p` by flipping two distinct coordinates `i` and `j`: `q = flipR (flipR p i) j` with `i ≠ j`. -/
def zmTwo {d : ℕ} (p q : zmWord d) : Prop :=
  ∃ i j, i ≠ j ∧ flipR (flipR p i) j = q

/-- `zmNear` is symmetric: if `q` is one flip away from `p`, then `p` is one flip away from `q`, using the same coordinate. -/
private theorem zm_near_symm {d : ℕ} {p q : zmWord d} :
    zmNear p q → zmNear q p := by
  rintro ⟨i, rfl⟩
  exact ⟨i, zm_cancel p i⟩

/-- `zmTwo` is symmetric: if `q` is obtained from `p` by flipping two distinct coordinates, then `p` is obtained from `q` by flipping those same coordinates in the reverse order. -/
private theorem zm_two_symm {d : ℕ} {p q : zmWord d} :
    zmTwo p q → zmTwo q p := by
  rintro ⟨i, j, hij, rfl⟩
  exact ⟨j, i, hij.symm, by simp only [zm_cancel]⟩

/-- With `hij : i ≠ j`, flipping two distinct coordinates `i` and `j` of `p` does not return `p`: `flipR (flipR p i) j ≠ p`. -/
private theorem zm_two_ne {d : ℕ} (p : zmWord d) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p := by
  intro h
  have hh := congrFun h i
  cases hb : p i <;> simp [flipR, hb, hij] at hh

/-- With `hij : i ≠ j`, the word obtained from `p` by flipping two distinct coordinates `i` and `j` is not one flip away from `p`: it is not `zmNear` to `p`. -/
private theorem zm_two_not_near {d : ℕ} (p : zmWord d) {i j : Fin d} (hij : i ≠ j) :
    ¬ zmNear p (flipR (flipR p i) j) := by
  rintro ⟨k, hk⟩
  have hi : i = k := by
    by_contra hn
    have hh := congrFun hk i
    cases hb : p i <;> simp [flipR, hb, hn, hij] at hh
  have hj : j = k := by
    by_contra hn
    have hh := congrFun hk j
    cases hb : p j <;> simp [flipR, hb, hn, hij.symm] at hh
  exact hij (hi.trans hj.symm)

/-- With `hij : i ≠ j`, `hki : k ≠ i` and `hkj : k ≠ j`, the word `flipR p k` is not one flip away from `flipR (flipR p i) j`: the two differ in three distinct coordinates. -/
private theorem zm_out_not_near {d : ℕ} (p : zmWord d) {i j k : Fin d}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ zmNear (flipR (flipR p i) j) (flipR p k) := by
  intro h
  obtain ⟨l, hl⟩ := zm_near_symm h
  have hkl : k ≠ l := by
    rintro rfl
    rw [zm_cancel] at hl
    exact zm_two_ne p hij hl.symm
  have hh := congrFun hl k
  cases hb : p k <;> simp [flipR, hb, hkl, hki, hkj] at hh

/-- Two single flips through an intermediate word give two flips from `p` to `q`. Given `hn : p ≠ q`, `hps : zmNear p s` and `hsq : zmNear s q`, the conclusion `zmTwo p q` provides coordinates `i` and `j` with `i ≠ j` and `flipR (flipR p i) j = q`; the coordinates are distinct because a second flip at the same coordinate would return `p`, contradicting `hn`. -/
private theorem zm_near_near {d : ℕ} {p q s : zmWord d}
    (hn : p ≠ q) (hps : zmNear p s) (hsq : zmNear s q) : zmTwo p q := by
  obtain ⟨i, rfl⟩ := hps
  obtain ⟨j, hj⟩ := hsq
  refine ⟨i, j, ?_, hj⟩
  rintro rfl
  exact hn (by simpa only [zm_cancel] using hj)

/-- `zmPair c p q` says the three words of `c` occupy exactly the two words `p` and `q`: for every word `w`, some `j` has `c j = w` if and only if `p = w ∨ q = w`. No distinctness of `p` and `q` is assumed. -/
def zmPair {d : ℕ} (c : Fin 3 → zmWord d) (p q : zmWord d) : Prop :=
  ∀ w, (∃ j, c j = w) ↔ p = w ∨ q = w

/-- `zmTriple c p q r` says the three words of `c` occupy exactly the three words `p`, `q` and `r`: for every word `w`, some `j` has `c j = w` if and only if `p = w ∨ q = w ∨ r = w`. No distinctness of `p`, `q` and `r` is assumed. -/
def zmTriple {d : ℕ} (c : Fin 3 → zmWord d) (p q r : zmWord d) : Prop :=
  ∀ w, (∃ j, c j = w) ↔ p = w ∨ q = w ∨ r = w

/-- Occupancy of the two-entry vector `![p, q]`: some entry of `![p, q]` equals `w` if and only if `p = w ∨ q = w`. -/
private theorem zm_occ_two {α : Type*} (p q w : α) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → α) j = w) ↔ p = w ∨ q = w := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_occ_two p q w

/-- Occupancy of the three-entry vector `![p, q, r]`: some entry of `![p, q, r]` equals `w` if and only if `p = w ∨ q = w ∨ r = w`. -/
private theorem zm_occ_three {α : Type*} (p q r w : α) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → α) j = w) ↔ p = w ∨ q = w ∨ r = w := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_occ_three p q r w

/-- The `.none` view at `p` under frame `π`, at frame word `z`, is the occupancy indicator of the framed node `hframe p π z`: it is `1` if some `r` has `c r = hframe p π z`, and `0` otherwise. Multiplicity does not matter, since the `.none` view caps the count at `1`. -/
private theorem zm_view_none {d k : ℕ} (c : Fin k → zmWord d) (p : zmWord d)
    (π : Equiv.Perm (Fin d)) (z : zmWord d) :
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

/-- The change of origin and frame from `y` with the identity frame to `p` with frame `π`, defined coordinatewise: at coordinate `l`, `zmMap p y π w` is `xor (p l) (xor (y (π.symm l)) (w (π.symm l)))`. -/
def zmMap {d : ℕ} (p y : zmWord d) (π : Equiv.Perm (Fin d))
    (w : zmWord d) : zmWord d :=
  fun l => xor (p l) (xor (y (π.symm l)) (w (π.symm l)))

/-- Coordinate transport under `π`: `π.symm l = i` holds exactly when `l = π i`, so the two `decide` values are equal. No hypothesis on `π`, `l` or `i` is needed. -/
private theorem zm_coord {d : ℕ} (π : Equiv.Perm (Fin d)) (l i : Fin d) :
    decide (π.symm l = i) = decide (l = π i) := by
  have he : π.symm l = i ↔ l = π i := by
    constructor
    · intro h
      exact (π.apply_symm_apply l).symm.trans (congrArg π h)
    · intro h
      exact (congrArg π.symm h).trans (π.symm_apply_apply i)
  by_cases h : l = π i
  · have h' := he.mpr h
    simp [h', h]
  · have h' : π.symm l ≠ i := fun hi => h (he.mp hi)
    simp [h', h]

/-- The change of origin sends the old origin to the new one: `zmMap p y π y = p` for all `p`, `y` and `π`. -/
private theorem zm_map_origin {d : ℕ} (p y : zmWord d) (π : Equiv.Perm (Fin d)) :
    zmMap p y π y = p := by
  funext l
  change xor (p l) (xor (y (π.symm l)) (y (π.symm l))) = p l
  cases p l <;> cases y (π.symm l) <;> rfl

/-- Flipping commutes with the change of origin and frame, with the flipped coordinate transported by `π`: `zmMap p y π (flipR w i) = flipR (zmMap p y π w) (π i)`. -/
private theorem zm_map_flip {d : ℕ} (p y w : zmWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    zmMap p y π (flipR w i) = flipR (zmMap p y π w) (π i) := by
  have assoc (a b c x : Bool) : xor a (xor b (xor c x)) = xor (xor a (xor b c)) x := by
    cases a <;> cases b <;> cases c <;> cases x <;> rfl
  funext l
  simp only [zmMap, flipR, zm_coord π l i]
  exact assoc _ _ _ _

/-- The change of origin and frame carries frames to frames: the word `z` read from `y` in the identity frame, mapped by `zmMap p y π`, is the word `z` read from `p` in frame `π`, i.e. `zmMap p y π (hframe y 1 z) = hframe p π z`. -/
private theorem zm_map_frame {d : ℕ} (p y : zmWord d) (π : Equiv.Perm (Fin d))
    (z : zmWord d) :
    zmMap p y π (hframe y 1 z) = hframe p π z := by
  funext l
  change xor (p l) (xor (y (π.symm l)) (xor (y (π.symm l)) (z (π.symm l)))) =
    xor (p l) (z (π.symm l))
  cases p l <;> cases y (π.symm l) <;> cases z (π.symm l) <;> rfl

/-- For fixed `p`, `y` and `π`, the change of origin and frame is injective: distinct words `w` have distinct images under `zmMap p y π`. -/
private theorem zm_map_injective {d : ℕ} (p y : zmWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (zmMap p y π) := by
  have cancel (a b x z : Bool) (h : xor a (xor b x) = xor a (xor b z)) : x = z := by
    cases a <;> cases b <;> cases x <;> cases z <;> first | rfl | cases h
  intro v w h
  funext j
  have hh := congrFun h (π j)
  simp only [zmMap, Equiv.symm_apply_apply] at hh
  exact cancel _ _ _ _ hh

/-- If the occupancies of `c` and `c'` correspond under the change of origin and frame `zmMap p y π` — that is, `hc` says for every word `w`, some entry of `c` equals `w` if and only if some entry of `c'` maps to `w` under `zmMap p y π` — then the `.none` view of `c` at `p` under frame `π` equals the `.none` view of `c'` at `y` under the identity frame `1`. -/
private theorem zm_view_image {d k : ℕ} (c : Fin 3 → zmWord d) (c' : Fin k → zmWord d)
    (p y : zmWord d) (π : Equiv.Perm (Fin d))
    (hc : ∀ w, (∃ j, c j = w) ↔ ∃ j, zmMap p y π (c' j) = w) :
    hview .none c p π = hview .none c' y 1 := by
  classical
  funext z
  rw [zm_view_none, zm_view_none, ← zm_map_frame p y π z]
  have he : (∃ j, c j = zmMap p y π (hframe y 1 z)) ↔ ∃ j, c' j = hframe y 1 z := by
    rw [hc]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, zm_map_injective p y π hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, congrArg (zmMap p y π) hj⟩
  simp only [he]

/-- The two-occupancy case of `zm_view_image`: if `hc : zmPair c (zmMap p y π v) (zmMap p y π w)` says the entries of `c` occupy exactly the images of `v` and `w` under `zmMap p y π`, then the `.none` view of `c` at `p` under frame `π` equals the `.none` view of `![v, w]` at `y` under the identity frame `1`. -/
private theorem zm_view_pair {d : ℕ} (c : Fin 3 → zmWord d)
    (p y : zmWord d) (π : Equiv.Perm (Fin d)) (v w : zmWord d)
    (hc : zmPair c (zmMap p y π v) (zmMap p y π w)) :
    hview .none c p π = hview .none ![v, w] y 1 := by
  apply zm_view_image
  intro z
  have he : (fun j : Fin 2 => zmMap p y π ((![v, w] : Fin 2 → zmWord d) j)) =
      ![zmMap p y π v, zmMap p y π w] := by
    funext j
    fin_cases j <;> rfl
  change _ ↔ ∃ j, (fun l : Fin 2 => zmMap p y π ((![v, w] : Fin 2 → zmWord d) l)) j = z
  rw [he, zm_occ_two]
  exact hc z

/-- The three-occupancy case of `zm_view_image`: if `hc : zmTriple c (zmMap p y π v) (zmMap p y π w) (zmMap p y π x)` says the entries of `c` occupy exactly the images of `v`, `w` and `x` under `zmMap p y π`, then the `.none` view of `c` at `p` under frame `π` equals the `.none` view of `![v, w, x]` at `y` under the identity frame `1`. -/
private theorem zm_view_triple {d : ℕ} (c : Fin 3 → zmWord d)
    (p y : zmWord d) (π : Equiv.Perm (Fin d)) (v w x : zmWord d)
    (hc : zmTriple c (zmMap p y π v) (zmMap p y π w) (zmMap p y π x)) :
    hview .none c p π = hview .none ![v, w, x] y 1 := by
  apply zm_view_image
  intro z
  have he : (fun j : Fin 3 => zmMap p y π ((![v, w, x] : Fin 3 → zmWord d) j)) =
      ![zmMap p y π v, zmMap p y π w, zmMap p y π x] := by
    funext j
    fin_cases j <;> rfl
  change _ ↔ ∃ j, (fun l : Fin 3 => zmMap p y π ((![v, w, x] : Fin 3 → zmWord d) l)) j = z
  rw [he, zm_occ_three]
  exact hc z

/-- Postcomposing `π` with the transposition `Equiv.swap (π a) x` sends `a` to `x`: `(Equiv.swap (π a) x * π) a = x`, whatever `π`, `a` and `x` are. -/
private theorem zm_place {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a x : α) :
    (Equiv.swap (π a) x * π) a = x := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]

/-- With `hab : a ≠ b` and `hax : π a ≠ x`, postcomposing `π` with the transposition `Equiv.swap (π b) x` leaves `a` unchanged: `(Equiv.swap (π b) x * π) a = π a`. The transposition moves only `π b` and `x`, and `π a` is distinct from both. -/
private theorem zm_keep {α : Type*} [DecidableEq α] (π : Equiv.Perm α)
    {a b x : α} (hab : a ≠ b) (hax : π a ≠ x) :
    (Equiv.swap (π b) x * π) a = π a := by
  have hn : π a ≠ π b := fun h => hab (π.injective h)
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hn, hax]

/-- With `hab : a ≠ b` and `hij : i ≠ j`, some permutation `π` sends `a` to `i` and `b` to `j`. The distinctness hypotheses are needed because a permutation is injective. -/
private theorem zm_perm_two {α : Type*} [DecidableEq α] {a b i j : α}
    (hab : a ≠ b) (hij : i ≠ j) : ∃ π : Equiv.Perm α, π a = i ∧ π b = j := by
  let σ := Equiv.swap a i
  have ha : σ a = i := by simp [σ, Equiv.swap_apply_def]
  refine ⟨Equiv.swap (σ b) j * σ, ?_, zm_place σ b j⟩
  rw [zm_keep σ hab (by simpa only [ha] using hij), ha]

/-- With the source coordinates `a`, `b` and `f` pairwise distinct (`hab`, `haf`, `hbf`) and the target coordinates `i`, `j` and `k` pairwise distinct (`hij`, `hik`, `hjk`), some permutation `π` sends `a` to `i`, `b` to `j` and `f` to `k`. -/
private theorem zm_perm_three {α : Type*} [DecidableEq α] {a b f i j k : α}
    (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm α, π a = i ∧ π b = j ∧ π f = k := by
  obtain ⟨σ, ha, hb⟩ := zm_perm_two hab hij
  refine ⟨Equiv.swap (σ f) k * σ, ?_, ?_, zm_place σ f k⟩
  · rw [zm_keep σ haf (by simpa only [ha] using hik), ha]
  · rw [zm_keep σ hbf (by simpa only [hb] using hjk), hb]

/-- A `some i` move from `p` under frame `π` lands one flip away: `hdest p π (some i) = flipR p (π i)`, where `π i` is the coordinate seen in frame `π` as coordinate `i`. -/
private theorem zm_hdest {d : ℕ} (p : zmWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  change xor (p l) (decide (π.symm l = i)) = xor (p l) (decide (l = π i))
  rw [zm_coord π l i]

/-- The destination of the robot at `p` in the configuration `c` under the rule `u` and frame `π`: it is `hdest p π` applied to the answer `u.move d (hview .none c p π)` that `u` gives to the `.none` view of `c` at `p` under `π`. -/
def zmDest {d : ℕ} (u : HRule) (c : Fin 3 → zmWord d) (p : zmWord d)
    (π : Equiv.Perm (Fin d)) : zmWord d :=
  hdest p π (u.move d (hview .none c p π))

/-- The destination `zmDest u c p π` either stays at `p` or is one flip away from `p`: if the rule answers `none`, the robot stays; if it answers `some i`, the destination is `flipR p (π i)`, hence `zmNear p (zmDest u c p π)`. -/
private theorem zm_stay_or_near {d : ℕ} (u : HRule) (c : Fin 3 → zmWord d)
    (p : zmWord d) (π : Equiv.Perm (Fin d)) :
    zmDest u c p π = p ∨ zmNear p (zmDest u c p π) := by
  unfold zmDest
  cases u.move d (hview .none c p π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, (zm_hdest p π i).symm⟩

/-- One round-robin step in which the robot at index `0` moves: the new configuration is `![c 1, c 2, zmDest u c (c 0) π]`, so the entries at indices `1` and `2` shift to indices `0` and `1` unchanged, and the moved robot's destination `zmDest u c (c 0) π` takes index `2`. -/
def zmStep {d : ℕ} (u : HRule) (c : Fin 3 → zmWord d)
    (π : Equiv.Perm (Fin d)) : Fin 3 → zmWord d :=
  ![c 1, c 2, zmDest u c (c 0) π]

/-- The cyclic permutation of `Fin 3` sending `0` to `1`, `1` to `2` and `2` to `0`, written as `Equiv.swap 0 1 * Equiv.swap 1 2`. Powers of `zmRotate` record which index is active after each step. -/
def zmRotate : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private theorem zm_active (t : ℕ) :
    (zmRotate ^ t) 0 = ⟨t % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (zmRotate ^ (t + 1)) 0 = _
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    apply Fin.ext
    have hv (j : Fin 3) : (zmRotate j).val = (j.val + 1) % 3 := by
      fin_cases j <;> decide
    rw [hv]
    exact (Nat.add_mod t 1 3).symm

private theorem zm_view_reindex {d : ℕ} (c : Fin 3 → zmWord d) (p : zmWord d)
    (π : Equiv.Perm (Fin d)) (σ : Equiv.Perm (Fin 3)) :
    hview .none (fun j => c (σ j)) p π = hview .none c p π := by
  classical
  funext z
  rw [zm_view_none, zm_view_none]
  have he : (∃ j, c (σ j) = hframe p π z) ↔ ∃ j, c j = hframe p π z := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨σ j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨σ.symm j, by simpa only [Equiv.apply_symm_apply] using hj⟩
  simp only [he]

private theorem zm_never {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : Fin 3 → zmWord d)
    (P : (Fin 3 → zmWord d) → Prop) (hc : P c)
    (hstep : ∀ s, P s → ∃ π, P (zmStep u s π))
    (hne : ∀ s, P s → ¬ Gathered s) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  intro hsol
  let State := {s : Fin 3 → zmWord d // P s}
  let frame : State → Equiv.Perm (Fin d) := fun s => Classical.choose (hstep s.1 s.2)
  let next : State → State := fun s =>
    ⟨zmStep u s.1 (frame s), Classical.choose_spec (hstep s.1 s.2)⟩
  let seq : ℕ → State := fun t => Nat.rec ⟨c, hc⟩ (fun _ s => next s) t
  let pos : ℕ → Fin 3 → zmWord d := fun t j => (seq t).1 ((zmRotate ^ t).symm j)
  have hseq (t : ℕ) : (seq (t + 1)).1 = zmStep u (seq t).1 (frame (seq t)) := rfl
  have hpos (t : ℕ) (j : Fin 3) : pos t ((zmRotate ^ t) j) = (seq t).1 j := by
    simp [pos]
  have hpos' (t : ℕ) (j : Fin 3) :
      pos (t + 1) ((zmRotate ^ t) (zmRotate j)) = (seq (t + 1)).1 j := by
    simpa only [pow_succ, Equiv.Perm.mul_apply] using hpos (t + 1) j
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := fun t => {(zmRotate ^ t) 0}
      frame := fun t _ => frame (seq t)
      start := by
        funext j
        change c ((zmRotate ^ 0).symm j) = c j
        rw [pow_zero] <;> rfl
      step_active := by
        intro t j hj
        have hj' : j = (zmRotate ^ t) 0 := Set.mem_singleton_iff.mp hj
        subst j
        have hs := hpos' t 2
        rw [show zmRotate 2 = 0 by decide, hseq] at hs
        change pos (t + 1) ((zmRotate ^ t) 0) = zmDest u (seq t).1 ((seq t).1 0) (frame (seq t)) at hs
        have hv := zm_view_reindex (seq t).1 ((seq t).1 0) (frame (seq t)) ((zmRotate ^ t).symm)
        change hview .none (pos t) ((seq t).1 0) (frame (seq t)) =
          hview .none (seq t).1 ((seq t).1 0) (frame (seq t)) at hv
        change pos (t + 1) ((zmRotate ^ t) 0) = zmDest u (pos t) (pos t ((zmRotate ^ t) 0)) (frame (seq t))
        rw [hs, hpos] <;> simp only [zmDest, hv]
      step_idle := by
        intro t j hj
        have idle (l : Fin 3) (hl : l ≠ 0) :
            pos (t + 1) ((zmRotate ^ t) l) = pos t ((zmRotate ^ t) l) := by
          fin_cases l
          · exact (hl rfl).elim
          · have hs := hpos' t 0
            rw [show zmRotate 0 = 1 by decide, hseq] at hs
            exact hs.trans (hpos t 1).symm
          · have hs := hpos' t 1
            rw [show zmRotate 1 = 2 by decide, hseq] at hs
            exact hs.trans (hpos t 2).symm
        let l := (zmRotate ^ t).symm j
        have he : (zmRotate ^ t) l = j := Equiv.apply_symm_apply _ _
        have hl : l ≠ 0 := by
          intro h
          apply hj
          exact Set.mem_singleton_iff.mpr (by simpa only [h] using he.symm)
        simpa only [he] using idle l hl
      sched := by
        refine ⟨⟨fun t => ⟨(zmRotate ^ t) 0, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
        · refine ⟨t * 3 + a.val, by omega, ?_⟩
          change a ∈ ({(zmRotate ^ (t * 3 + a.val)) 0} : Set (Fin 3))
          rw [Set.mem_singleton_iff, zm_active]
          apply Fin.ext
          change a.val = (t * 3 + a.val) % 3
          have ha : a.val < 3 := a.isLt
          omega
        · change ({(zmRotate ^ t) 0} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
          have he : (zmRotate ^ t) 0 = j := by
            rw [zm_active]
            exact Fin.ext hj
          rw [he, Equiv.Perm.one_apply] }
  have hn (t : ℕ) : ¬ Gathered (pos t) := by
    intro hw
    apply hne (seq t).1 (seq t).2
    intro j k
    exact (hpos t j).symm.trans ((hw _ _).trans (hpos t k))
  exact not_gathers_of_forall hn (hsol.2 run)

structure zmControls (u : HRule) (d : ℕ) (close touch : Prop) where
  edge : ∀ (c : Fin 3 → zmWord d) (p : zmWord d) (i : Fin d),
    zmPair c p (flipR p i) →
    ∃ π : Equiv.Perm (Fin d), zmDest u c p π = flipR p i
  two : ∀ (c : Fin 3 → zmWord d) (p : zmWord d) (i j : Fin d),
    i ≠ j → zmPair c p (flipR (flipR p i) j) →
    ∃ π : Equiv.Perm (Fin d), (close → zmDest u c p π ≠ p) ∧
      (¬ close → ¬ zmNear (flipR (flipR p i) j) (zmDest u c p π))
  toward : close → ∀ (c : Fin 3 → zmWord d) (p : zmWord d) (i j : Fin d),
    i ≠ j → zmPair c p (flipR (flipR p i) j) →
    ∃ π : Equiv.Perm (Fin d), zmDest u c p π = flipR p i
  endpoint : ∀ (c : Fin 3 → zmWord d) (p : zmWord d) (i j : Fin d),
    i ≠ j → zmTriple c p (flipR p i) (flipR (flipR p i) j) →
    ∃ (π : Equiv.Perm (Fin d)) (k : Fin d), k ≠ i ∧ k ≠ j ∧ zmDest u c p π = flipR p k
  center : ∀ (c : Fin 3 → zmWord d) (p : zmWord d) (i j : Fin d),
    i ≠ j → zmTriple c p (flipR p i) (flipR p j) →
    ∃ π : Equiv.Perm (Fin d), zmDest u c p π ≠ flipR p i
  tail : ∀ (c : Fin 3 → zmWord d) (p : zmWord d) (i j k : Fin d),
    i ≠ j → i ≠ k → j ≠ k →
    zmTriple c p (flipR p i) (flipR (flipR (flipR p i) j) k) →
    ∃ π : Equiv.Perm (Fin d), (zmDest u c p π = flipR p i ↔ touch)

private theorem zm_avoid_merge {d : ℕ} {u : HRule} {close touch : Prop}
    (ctrl : zmControls u d close touch) (ht : close → ¬ touch) (p q r : zmWord d)
    (hqr : q ≠ r) (hpq : p = q → ¬ zmNear q r)
    (hazard : zmNear q r ∨ (close ∧ zmTwo q r)) :
    ∃ π, zmDest u ![p, q, r] p π ≠ r := by
  classical
  by_cases hp : p = r
  · subst r
    have hc : zmPair ![p, q, p] p q := by
      intro w
      rw [zm_occ_three]
      tauto
    rcases hazard with h | ⟨hclose, h⟩
    · obtain ⟨i, hi⟩ := zm_near_symm h
      obtain ⟨π, hπ⟩ := ctrl.edge ![p, q, p] p i (by simpa only [hi] using hc)
      exact ⟨π, fun he => hqr ((hπ.trans hi).symm.trans he)⟩
    · obtain ⟨i, j, hij, he⟩ := zm_two_symm h
      obtain ⟨π, hπ, _⟩ := ctrl.two ![p, q, p] p i j hij (by simpa only [he] using hc)
      exact ⟨π, hπ hclose⟩
  · by_cases hn : zmNear p r
    · obtain ⟨i, hi⟩ := hn
      have hpq' : p ≠ q := by
        intro he
        apply hpq he
        rw [← he]
        exact ⟨i, hi⟩
      rcases hazard with h | ⟨hclose, h⟩
      · obtain ⟨j, hj⟩ := zm_near_symm h
        have hij : i ≠ j := by
          intro he
          subst j
          exact hpq' (by simpa only [← hi, zm_cancel] using hj)
        have hc : zmTriple ![p, q, r] p (flipR p i) (flipR (flipR p i) j) := by
          intro w
          rw [zm_occ_three, hi, hj]
          tauto
        obtain ⟨π, k, hki, _, hπ⟩ := ctrl.endpoint ![p, q, r] p i j hij hc
        exact ⟨π, fun he => hki (zm_flip_injective p (hπ.symm.trans (he.trans hi.symm)))⟩
      · obtain ⟨j, k, hjk, he⟩ := zm_two_symm h
        have hcenter (l : Fin d) (hil : i ≠ l) (hl : flipR p l = q) :
            ∃ π, zmDest u ![p, q, r] p π ≠ r := by
          have hc : zmTriple ![p, q, r] p (flipR p i) (flipR p l) := by
            intro w
            rw [zm_occ_three, hi, hl]
            tauto
          simpa only [hi] using ctrl.center ![p, q, r] p i l hil hc
        by_cases hij : i = j
        · subst j
          apply hcenter k hjk
          simpa only [← hi, zm_cancel] using he
        · by_cases hik : i = k
          · subst k
            apply hcenter j hij
            rwa [zm_commute r j i, ← hi, zm_cancel] at he
          · have hc : zmTriple ![p, q, r] p (flipR p i)
                (flipR (flipR (flipR p i) j) k) := by
              intro w
              rw [zm_occ_three, hi, he]
              tauto
            obtain ⟨π, hπ⟩ := ctrl.tail ![p, q, r] p i j k hij hik hjk hc
            exact ⟨π, fun hs => ht hclose (hπ.mp (hs.trans hi.symm))⟩
    · refine ⟨1, fun hs => ?_⟩
      rcases zm_stay_or_near u ![p, q, r] p 1 with h | h
      · exact hp (h.symm.trans hs)
      · exact hn (by simpa only [hs] using h)

def zmSafe {d : ℕ} (close : Prop) (c : Fin 3 → zmWord d) : Prop :=
  (c 1 = c 2 → c 0 ≠ c 1 ∧ ¬ zmNear (c 0) (c 1) ∧ (close → ¬ zmTwo (c 0) (c 1))) ∧
  (c 0 = c 1 → ¬ zmNear (c 1) (c 2))

private theorem zm_safe_step {d : ℕ} {u : HRule} {close touch : Prop}
    (ctrl : zmControls u d close touch) (ht : close → ¬ touch)
    (p q r : zmWord d) (hc : zmSafe close ![p, q, r]) :
    ∃ π, zmSafe close (zmStep u ![p, q, r] π) := by
  classical
  change (q = r → p ≠ q ∧ ¬ zmNear p q ∧ (close → ¬ zmTwo p q)) ∧
    (p = q → ¬ zmNear q r) at hc
  by_cases hqr : q = r
  · subst r
    obtain ⟨hn, ha, hb⟩ := hc.1 rfl
    have keep (π : Equiv.Perm (Fin d))
        (h : ¬ zmNear q (zmDest u ![p, q, q] p π)) :
        zmSafe close (zmStep u ![p, q, q] π) := by
      change (q = zmDest u ![p, q, q] p π →
        q ≠ q ∧ ¬ zmNear q q ∧ (close → ¬ zmTwo q q)) ∧
        (q = q → ¬ zmNear q (zmDest u ![p, q, q] p π))
      refine ⟨fun hs => ?_, fun _ => h⟩
      exfalso
      rcases zm_stay_or_near u ![p, q, q] p π with he | he
      · exact hn (he.symm.trans hs.symm)
      · exact ha (by rw [hs]; exact he)
    by_cases htwo : zmTwo p q
    · obtain ⟨i, j, hij, he⟩ := htwo
      have hpair : zmPair ![p, q, q] p (flipR (flipR p i) j) := by
        intro w
        rw [zm_occ_three, he]
        tauto
      obtain ⟨π, _, hπ⟩ := ctrl.two ![p, q, q] p i j hij hpair
      exact ⟨π, keep π (by simpa only [he] using hπ (fun h => hb h ⟨i, j, hij, he⟩))⟩
    · refine ⟨1, keep 1 (fun h => ?_)⟩
      rcases zm_stay_or_near u ![p, q, q] p 1 with he | he
      · exact ha (zm_near_symm (by simpa only [he] using h))
      · exact htwo (zm_near_near hn he (zm_near_symm h))
  · change ∃ π : Equiv.Perm (Fin d),
      (r = zmDest u ![p, q, r] p π →
        q ≠ r ∧ ¬ zmNear q r ∧ (close → ¬ zmTwo q r)) ∧
      (q = r → ¬ zmNear r (zmDest u ![p, q, r] p π))
    by_cases hazard : zmNear q r ∨ (close ∧ zmTwo q r)
    · obtain ⟨π, hπ⟩ := zm_avoid_merge ctrl ht p q r hqr hc.2 hazard
      exact ⟨π, fun h => (hπ h.symm).elim, fun h => (hqr h).elim⟩
    · refine ⟨1, ⟨fun _ => ⟨hqr, ?_, ?_⟩, fun h => (hqr h).elim⟩⟩
      · exact fun h => hazard (.inl h)
      · exact fun h he => hazard (.inr ⟨h, he⟩)

inductive zmCycle {d : ℕ} : (Fin 3 → zmWord d) → Prop
  | path (p : zmWord d) (i j : Fin d) (hij : i ≠ j) :
      zmCycle ![flipR p i, flipR p j, p]
  | tail (p : zmWord d) (i j k : Fin d) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      zmCycle ![p, flipR p i, flipR (flipR (flipR p i) j) k]
  | pair (p : zmWord d) (i j : Fin d) (hij : i ≠ j) :
      zmCycle ![p, flipR (flipR p i) j, p]

private theorem zm_cycle_step {d : ℕ} {u : HRule} {close touch : Prop}
    (ctrl : zmControls u d close touch) (hclose : close) (htouch : touch)
    (c : Fin 3 → zmWord d) (hc : zmCycle c) : ∃ π, zmCycle (zmStep u c π) := by
  cases hc with
  | path p i j hij =>
    let x := flipR p i
    let z := flipR p j
    have hp : flipR x i = p := zm_cancel p i
    have hz : flipR z j = p := zm_cancel p j
    have hocc : zmTriple ![x, z, p] x (flipR x i) (flipR (flipR x i) j) := by
      intro w
      rw [zm_occ_three, hp]
      change (x = w ∨ z = w ∨ p = w) ↔ x = w ∨ p = w ∨ z = w
      tauto
    obtain ⟨π, k, hki, hkj, hm⟩ := ctrl.endpoint ![x, z, p] x i j hij hocc
    refine ⟨π, ?_⟩
    change zmCycle ![z, p, zmDest u ![x, z, p] x π]
    rw [hm]
    simpa only [hz] using (zmCycle.tail z j i k hij.symm hkj.symm hki.symm)
  | tail p i j k hij hik hjk =>
    let q := flipR p i
    let r := flipR (flipR (flipR p i) j) k
    have hocc : zmTriple ![p, q, r] p q r := zm_occ_three p q r
    obtain ⟨π, hm⟩ := ctrl.tail ![p, q, r] p i j k hij hik hjk hocc
    refine ⟨π, ?_⟩
    change zmCycle ![q, r, zmDest u ![p, q, r] p π]
    rw [hm.mpr htouch]
    exact zmCycle.pair q j k hjk
  | pair p i j hij =>
    let q := flipR (flipR p i) j
    have hocc : zmPair ![p, q, p] p q := by
      intro w
      rw [zm_occ_three]
      tauto
    obtain ⟨π, hm⟩ := ctrl.toward hclose ![p, q, p] p i j hij hocc
    refine ⟨π, ?_⟩
    change zmCycle ![q, p, zmDest u ![p, q, p] p π]
    rw [hm]
    simpa only [zm_cancel] using (zmCycle.path (flipR p i) j i hij.symm)

private theorem zm_distinct_not_gathered {d : ℕ} (p q r : zmWord d)
    (h : p ≠ q ∨ p ≠ r) : ¬ Gathered (![p, q, r] : Fin 3 → zmWord d) := by
  intro hw
  rcases h with h | h
  · exact h (hw 0 1)
  · exact h (hw 0 2)

private theorem zm_cycle_not_gathered {d : ℕ} (c : Fin 3 → zmWord d) (h : zmCycle c) :
    ¬ Gathered c := by
  cases h with
  | path p i j hij =>
    exact zm_distinct_not_gathered _ _ _ (.inr (zm_flip_ne p i))
  | tail p i j k hij hik hjk =>
    exact zm_distinct_not_gathered _ _ _ (.inl (zm_flip_ne p i).symm)
  | pair p i j hij =>
    exact zm_distinct_not_gathered _ _ _ (.inl (zm_two_ne p hij).symm)

private theorem zm_safe_not_gathered {d : ℕ} (close : Prop) (c : Fin 3 → zmWord d)
    (h : zmSafe close c) : ¬ Gathered c := by
  intro hw
  exact (h.1 (hw 1 2)).1 (hw 0 1)

/-- After the far robot moved along b or f: the end robot of Z moves toward the middle (along b or f). -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rSide_zMid (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = none)
    (h : Fin d) (hh : h = b ∨ h = f)
    (hR : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR (flipR y a) g) 1) = some h)
    (i : Fin d) (hi : i = b ∨ i = f)
    (hZ : u.move d (hview .none ![flipR (flipR (flipR y a) g) f, flipR y b, flipR y f] (flipR y b) 1) = some i) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  classical
  let D := u.move d (hview .none ![y, flipR (flipR y a) b] y 1)
  let S := u.move d (hview .none ![y, flipR y a, flipR (flipR (flipR y a) b) f] y 1)
  let close : Prop := D = some a ∨ D = some b
  let touch : Prop := S = some a
  have pairFrame (c : Fin 3 → zmWord d) (p : zmWord d) (j k : Fin d) (hjk : j ≠ k)
      (hc : zmPair c p (flipR (flipR p j) k)) :
      ∃ π : Equiv.Perm (Fin d), π a = j ∧ π b = k ∧
        u.move d (hview .none c p π) = D := by
    obtain ⟨π, ha, hb⟩ := zm_perm_two hab hjk
    refine ⟨π, ha, hb, congrArg (u.move d) (zm_view_pair c p y π y (flipR (flipR y a) b) ?_)⟩
    simpa only [zm_map_flip, zm_map_origin, ha, hb] using hc
  have ctrl : zmControls u d close touch := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c p j hc
      let π := Equiv.swap a j
      have ha : π a = j := by simp [π, Equiv.swap_apply_def]
      have hv : hview .none c p π = hview .none ![y, flipR y a] y 1 := by
        apply zm_view_pair
        simpa only [zm_map_flip, zm_map_origin, ha] using hc
      exact ⟨π, by rw [zmDest, hv, hA, zm_hdest, ha]⟩
    · intro c p j k hjk hc
      obtain ⟨π, ha, hb, hm⟩ := pairFrame c p j k hjk hc
      refine ⟨π, ?_⟩
      rw [zmDest, hm]
      constructor
      · intro hclose
        change D = some a ∨ D = some b at hclose
        rcases hclose with hD | hD
        · rw [hD, zm_hdest]
          exact zm_flip_ne _ _
        · rw [hD, zm_hdest]
          exact zm_flip_ne _ _
      · intro hn
        cases hD : D with
        | none =>
          exact fun he => zm_two_not_near p hjk (zm_near_symm he)
        | some l =>
          rw [zm_hdest]
          have hla : l ≠ a := fun he => hn (Or.inl (hD.trans (congrArg some he)))
          have hlb : l ≠ b := fun he => hn (Or.inr (hD.trans (congrArg some he)))
          apply zm_out_not_near p hjk
          · intro he
            exact hla (π.injective (he.trans ha.symm))
          · intro he
            exact hlb (π.injective (he.trans hb.symm))
    · intro hclose c p j k hjk hc
      change D = some a ∨ D = some b at hclose
      rcases hclose with hD | hD
      · obtain ⟨π, ha, _, hm⟩ := pairFrame c p j k hjk hc
        exact ⟨π, by rw [zmDest, hm, hD, zm_hdest, ha]⟩
      · have hc' : zmPair c p (flipR (flipR p k) j) := by
          rwa [zm_commute p k j]
        obtain ⟨π, _, hb, hm⟩ := pairFrame c p k j hjk.symm hc'
        exact ⟨π, by rw [zmDest, hm, hD, zm_hdest, hb]⟩
    · intro c p j k hjk hc
      obtain ⟨π, ha, hb⟩ := zm_perm_two hab hjk
      let x := flipR y a
      have hv : hview .none c p π = hview .none ![x, flipR x a, flipR (flipR x a) b] x 1 := by
        apply zm_view_triple
        simpa only [zm_map_flip, zm_map_origin, ha, hb] using hc
      have hm : zmDest u c p π = flipR p (π e) := by
        rw [zmDest, hv, show flipR x a = y from zm_cancel y a, hE, zm_hdest]
      refine ⟨π, π e, ?_, ?_, hm⟩
      · exact fun he => hea (π.injective (he.trans ha.symm))
      · exact fun he => heb (π.injective (he.trans hb.symm))
    · intro c p j k hjk hc
      obtain ⟨π, ha, hb⟩ := zm_perm_two hab hjk
      have hv : hview .none c p π = hview .none ![flipR y a, y, flipR y b] y 1 := by
        apply zm_view_triple
        simp only [zm_map_flip, zm_map_origin, ha, hb]
        intro w
        rw [hc w]
        tauto
      refine ⟨π, ?_⟩
      rw [zmDest, hv, hC, zm_hdest]
      exact fun he => hfa (π.injective ((zm_flip_injective p he).trans ha.symm))
    · intro c p j k l hjk hjl hkl hc
      obtain ⟨π, ha, hb, hf⟩ := zm_perm_three hab hfa.symm hfb.symm hjk hjl hkl
      have hv : hview .none c p π = hview .none ![y, flipR y a, flipR (flipR (flipR y a) b) f] y 1 := by
        apply zm_view_triple
        simpa only [zm_map_flip, zm_map_origin, ha, hb, hf] using hc
      have hm : u.move d (hview .none c p π) = S := congrArg (u.move d) hv
      refine ⟨π, ?_⟩
      change zmDest u c p π = flipR p j ↔ S = some a
      rw [zmDest, hm]
      cases S with
      | none => simp [hdest, (zm_flip_ne p j).symm]
      | some m =>
        rw [zm_hdest, Option.some.injEq]
        exact ⟨fun he => π.injective ((zm_flip_injective p he).trans ha.symm),
          fun he => by rw [he, ha]⟩
  let c : Fin 3 → zmWord d := ![flipR y a, flipR y b, y]
  refine ⟨3, by decide, c, ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · by_cases hl : close ∧ touch
    · exact zm_never hd u c zmCycle (zmCycle.path y a b hab)
        (zm_cycle_step ctrl hl.1 hl.2) zm_cycle_not_gathered
    · have ht : close → ¬ touch := fun hcl hto => hl ⟨hcl, hto⟩
      apply zm_never hd u c (zmSafe close)
      · exact ⟨fun h => (zm_flip_ne y b h).elim,
          fun h => (hab (zm_flip_injective y h)).elim⟩
      · intro s hs
        have he : s = ![s 0, s 1, s 2] := by
          funext j
          fin_cases j <;> rfl
        have hs' : zmSafe close ![s 0, s 1, s 2] := he ▸ hs
        obtain ⟨π, hπ⟩ := zm_safe_step ctrl ht (s 0) (s 1) (s 2) hs'
        refine ⟨π, ?_⟩
        rwa [he]
      · exact zm_safe_not_gathered close

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRSideZMid
